import R2LMaterialCursorBytes
import R2LMaterialCursorAddress

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable

/-- Exact checked cached decoder, preserving the native seed and hash carrier. -/
theorem consume_mask_cached {H : Type} (platform : I1.PlatformWord64)
    (self : SeedExpander H) (hw : self.word.val < 8) :
    consumeMaskBlock self = ok
      (core.num.U32.from_le_bytes (cachedBytes self.block self.word.val),
       {self with word := Usize.wrapping_add self.word 1#usize}) := by
  have decoded := congrArg (fun step => Aeneas.Std.bind step (fun a =>
    ok (core.num.U32.from_le_bytes a,
      {self with word := Usize.wrapping_add self.word 1#usize})))
    (cached_slice_decode platform self.block self.word hw)
  simpa only [consumeMaskBlock,bind_tc_eq,Std.bind_assoc,bind_ok] using decoded

theorem consume_source_cached {H : Type} (platform : I1.PlatformWord64)
    (self : Profile21SourceExpander H) (hw : self.word.val < 8) :
    consumeBlock self = ok
      (core.num.U32.from_le_bytes (cachedBytes self.block self.word.val),
       {self with word := Usize.wrapping_add self.word 1#usize}) := by
  have decoded := congrArg (fun step => Aeneas.Std.bind step (fun a =>
    ok (core.num.U32.from_le_bytes a,
      {self with word := Usize.wrapping_add self.word 1#usize})))
    (cached_slice_decode platform self.block self.word hw)
  simpa only [consumeBlock,bind_tc_eq,Std.bind_assoc,bind_ok] using decoded

/-- The U64 rollover is the model rollover even at the maximal counter. -/
theorem cursor_counter_wrap (counter : U64) :
    (core.num.U64.wrapping_add counter 1#u64).val = (counter.val+1) % 2^64 := by
  rw [core.num.U64.wrapping_add_val_eq]
  simp only [show (1#u64).val = 1 from rfl,UScalar.size, UScalar.size_def, UScalarTy.U64_numBits_eq]

theorem cursor_word_advance (word : Usize) (hw : word.val < 8) :
    (Usize.wrapping_add word 1#usize).val = word.val+1 := by
  exact advance_before_end word 8#usize (by change word.val < 8; exact hw)

/-- Native mask-word effect tree, with a raw result decoder and adaptive suffix. -/
def maskCursorWord {A : Type} (self : SeedExpander Hash)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if self.word = 8#usize then
    .ask (digestAddress (cursorExpandParts MASK_EXPAND_DOMAIN self.seed self.counter)) fun block =>
      nativeStep (consumeMaskBlock {self with
        counter := core.num.U64.wrapping_add self.counter 1#u64,
        block := sourceState block,word := 0#usize}) next
  else nativeStep (consumeMaskBlock self) next

def sourceCursorWord {A : Type} (self : Profile21SourceExpander Hash)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if self.word = 8#usize then
    nativeStep (zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed) fun seed =>
      .ask (digestAddress (cursorExpandParts PROFILE21_SOURCE_EXPAND_DOMAIN seed self.counter)) fun block =>
        nativeStep (consumeBlock {self with
          counter := core.num.U64.wrapping_add self.counter 1#u64,
          block := sourceState block,word := 0#usize}) next
  else nativeStep (consumeBlock self) next

/-- Whole native word call under the explicit ideal oracle, with no success
or valid-word assumption. Invalid offsets and every outer outcome are retained. -/
theorem mask_cursor_word_source {A : Type} (oracle : Hash) (self : SeedExpander Hash)
    (sameOracle : self.hash = oracle)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (SeedExpander.next_word oracleDigest self)
      (fun pair => (eval oracle (next pair)).2) =
        (eval oracle (maskCursorWord self next)).2 := by
  rw [mask_next_word]
  unfold maskCursorWord
  split
  · rw [mask_expander_block]
    simp only [oracleDigest,sameOracle,bind_ok,eval,cursorExpandParts,native_step_eval]
  · exact (native_step_eval _ _ _).symm

theorem source_cursor_word_source {A : Type} (oracle : Hash)
    (self : Profile21SourceExpander Hash) (sameOracle : self.hash = oracle)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (Profile21SourceExpander.next_word oracleDigest self)
      (fun pair => (eval oracle (next pair)).2) =
        (eval oracle (sourceCursorWord self next)).2 := by
  rw [next_word]
  unfold sourceCursorWord
  split
  · simp only [native_step_eval,bind_tc_eq,Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind (zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed))
    funext seed
    rw [expander_block]
    simp only [oracleDigest,sameOracle,bind_ok,eval,cursorExpandParts,native_step_eval]
  · exact (native_step_eval _ _ _).symm

/-- Valid cached reads have no oracle occurrence. -/
theorem mask_cursor_cached {A : Type} (platform : I1.PlatformWord64)
    (self : SeedExpander Hash) (hw : self.word.val < 8)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    maskCursorWord self next = next
      (core.num.U32.from_le_bytes (cachedBytes self.block self.word.val),
       {self with word := Usize.wrapping_add self.word 1#usize}) := by
  have hn : self.word ≠ 8#usize := by intro h; have hv := congrArg UScalar.val h; change self.word.val=8 at hv; omega
  rw [maskCursorWord,if_neg hn,consume_mask_cached platform self hw,native_step_ok]

/-- Every refresh contributes the exact model frame, then decodes its first
word. Duplicate queries are retained and the counter wrap is the native one. -/
theorem mask_cursor_refresh {A : Type} (platform : I1.PlatformWord64)
    (self : SeedExpander Hash) (seed : State) (seedEq : self.seed = sourceState seed)
    (hw : self.word = 8#usize)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    maskCursorWord self next =
      .ask (ExtraFrame.expand false seed self.counter.val).address fun block => next
        (core.num.U32.from_le_bytes (cachedBytes (sourceState block) 0),
         {self with counter := core.num.U64.wrapping_add self.counter 1#u64, block := sourceState block,word := 1#usize}) := by
  rw [maskCursorWord,if_pos hw,seedEq,cursor_mask_address]
  congr 1
  funext block
  rw [consume_mask_cached platform _ (by change (0#usize).val < 8; decide),native_step_ok]
  have one : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [cursor_word_advance _ (by decide)]
    rfl
  dsimp only
  rw [one]
  simp only [show (0#usize).val=0 from rfl]

/-- Source refresh keeps its actual zeroizing dereference before the ask.
The explicit successful readback selects the model-frame branch only. -/
theorem source_cursor_refresh {A : Type} (platform : I1.PlatformWord64)
    (self : Profile21SourceExpander Hash) (seed : State)
    (readback : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed = ok (sourceState seed))
    (hw : self.word = 8#usize)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    sourceCursorWord self next =
      .ask (ExtraFrame.expand true seed self.counter.val).address fun block => next
        (core.num.U32.from_le_bytes (cachedBytes (sourceState block) 0),
         {self with counter := core.num.U64.wrapping_add self.counter 1#u64, block := sourceState block,word := 1#usize}) := by
  rw [sourceCursorWord,if_pos hw,readback,native_step_ok,cursor_source_address]
  congr 1
  funext block
  rw [consume_source_cached platform _ (by change (0#usize).val < 8; decide),native_step_ok]
  have one : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [cursor_word_advance _ (by decide)]
    rfl
  dsimp only
  rw [one]
  simp only [show (0#usize).val=0 from rfl]

theorem source_cursor_cached {A : Type} (platform : I1.PlatformWord64)
    (self : Profile21SourceExpander Hash) (hw : self.word.val < 8)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    sourceCursorWord self next = next
      (core.num.U32.from_le_bytes (cachedBytes self.block self.word.val),
       {self with word := Usize.wrapping_add self.word 1#usize}) := by
  have hn : self.word ≠ 8#usize := by intro h; have hv := congrArg UScalar.val h; change self.word.val=8 at hv; omega
  rw [sourceCursorWord,if_neg hn,consume_source_cached platform self hw,native_step_ok]

#print axioms consume_mask_cached
#print axioms consume_source_cached
#print axioms cursor_counter_wrap
#print axioms cursor_word_advance
#print axioms mask_cursor_word_source
#print axioms source_cursor_word_source
#print axioms mask_cursor_cached
#print axioms mask_cursor_refresh
#print axioms source_cursor_refresh
#print axioms source_cursor_cached
end PTOP.R2L.Material
end
