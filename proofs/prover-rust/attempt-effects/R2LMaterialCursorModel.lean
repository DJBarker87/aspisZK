import R2LMaterialCursorWord
import CausalStreams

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

/-- Source carrier equality, not an assumed word/stream result equation. -/
def MaskCursorAt (hash : Hash) (seed : State) (self : SeedExpander Hash) (s : Cursor) : Prop :=
  self.hash=hash ∧ self.seed=sourceState seed ∧ self.counter.val=s.counter ∧
    self.block=sourceState s.block ∧ self.word.val=s.word ∧ s.word≤8

theorem mask_at_cached (hash : Hash) (seed : State) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt hash seed self s) (hw : s.word < 8) :
    MaskCursorAt hash seed {self with word := Usize.wrapping_add self.word 1#usize}
      {s with word := s.word+1} := by
  rcases atCursor with ⟨hh,hs,hc,hb,hwv,hbound⟩
  refine ⟨hh,hs,hc,hb,?_,?_⟩
  · change (Usize.wrapping_add self.word 1#usize).val = s.word+1
    rw [cursor_word_advance self.word (by omega),hwv]
  · change s.word+1≤8
    omega

theorem mask_at_refresh (hash : Hash) (seed : State) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt hash seed self s) (block : State) :
    MaskCursorAt hash seed
      {self with counter := core.num.U64.wrapping_add self.counter 1#u64,block := sourceState block,word := 1#usize}
      ⟨(s.counter+1)%2^64,block,1⟩ := by
  rcases atCursor with ⟨hh,hs,hc,hb,hwv,hbound⟩
  refine ⟨hh,hs,?_,rfl,?_,by change 1≤8; decide⟩
  · rw [cursor_counter_wrap,hc]
  · change (1#usize).val=1; rfl

/-- Continuation-parametric equality of the native and model WORD Programs.
The native successor carrier is matched, and every oracle occurrence is exact.
The suffix premise is the induction interface, not a top-level interpretation. -/
theorem mask_word_model {A : Type} (platform : I1.PlatformWord64)
    (hash : Hash) (seed : State) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt hash seed self s)
    (nativeNext : U32 × SeedExpander Hash → Program Bytes State (Result A))
    (modelNext : Nat → Cursor → Program Bytes State (Result A))
    (suffix : ∀ (word : U32) (st : SeedExpander Hash) (t : Cursor),
      MaskCursorAt hash seed st t → nativeNext (word,st) = modelNext ((word &&& 2147483647#u32).val) t) :
    maskCursorWord self nativeNext =
      bind (PVSim.Causal.nextCode false seed s) (fun z => modelNext z.1 z.2.1) := by
  have at0 := atCursor
  rcases atCursor with ⟨hh,hs,hc,hb,hwv,hbound⟩
  by_cases refresh : s.word=8
  · have hw : self.word=8#usize := UScalar.eq_of_val_eq (by rw [hwv,refresh]; rfl)
    rw [mask_cursor_refresh platform self seed hs hw]
    simp only [PVSim.Causal.nextCode,refresh,ite_true,PVSim.Causal.askAll,AspisV8R19.OracleProgramOps.bind,
      PVSim.Causal.answerAt,List.getElem?_cons_zero,Option.getD_some]
    rw [hc]
    congr 1
    funext block
    rw [suffix _ _ _ (mask_at_refresh hash seed self s at0 block),cached_candidate block 0 (by omega)]
  · have hw : self.word.val < 8 := by omega
    rw [mask_cursor_cached platform self hw]
    simp only [PVSim.Causal.nextCode,if_neg refresh,AspisV8R19.OracleProgramOps.bind]
    rw [suffix _ _ _ (mask_at_cached hash seed self s at0 (by omega))]
    rw [hb,hwv,cached_candidate s.block s.word (by omega)]

/-- Source carrier equality, not an assumed word/stream result equation. -/
def SourceCursorAt (hash : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor) : Prop :=
  self.hash=hash ∧ zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed = ok (sourceState seed) ∧ self.counter.val=s.counter ∧
    self.block=sourceState s.block ∧ self.word.val=s.word ∧ s.word≤8

theorem source_at_cached (hash : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt hash seed self s) (hw : s.word < 8) :
    SourceCursorAt hash seed {self with word := Usize.wrapping_add self.word 1#usize}
      {s with word := s.word+1} := by
  rcases atCursor with ⟨hh,hs,hc,hb,hwv,hbound⟩
  refine ⟨hh,hs,hc,hb,?_,?_⟩
  · change (Usize.wrapping_add self.word 1#usize).val = s.word+1
    rw [cursor_word_advance self.word (by omega),hwv]
  · change s.word+1≤8
    omega

theorem source_at_refresh (hash : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt hash seed self s) (block : State) :
    SourceCursorAt hash seed
      {self with counter := core.num.U64.wrapping_add self.counter 1#u64,block := sourceState block,word := 1#usize}
      ⟨(s.counter+1)%2^64,block,1⟩ := by
  rcases atCursor with ⟨hh,hs,hc,hb,hwv,hbound⟩
  refine ⟨hh,hs,?_,rfl,?_,by change 1≤8; decide⟩
  · rw [cursor_counter_wrap,hc]
  · change (1#usize).val=1; rfl

/-- Continuation-parametric equality of the native and model WORD Programs.
The native successor carrier is matched, and every oracle occurrence is exact.
The suffix premise is the induction interface, not a top-level interpretation. -/
theorem source_word_model {A : Type} (platform : I1.PlatformWord64)
    (hash : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt hash seed self s)
    (nativeNext : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A))
    (modelNext : Nat → Cursor → Program Bytes State (Result A))
    (suffix : ∀ (word : U32) (st : Profile21SourceExpander Hash) (t : Cursor),
      SourceCursorAt hash seed st t → nativeNext (word,st) = modelNext ((word &&& 2147483647#u32).val) t) :
    sourceCursorWord self nativeNext =
      bind (PVSim.Causal.nextCode true seed s) (fun z => modelNext z.1 z.2.1) := by
  have at0 := atCursor
  rcases atCursor with ⟨hh,hs,hc,hb,hwv,hbound⟩
  by_cases refresh : s.word=8
  · have hw : self.word=8#usize := UScalar.eq_of_val_eq (by rw [hwv,refresh]; rfl)
    rw [source_cursor_refresh platform self seed hs hw]
    simp only [PVSim.Causal.nextCode,refresh,ite_true,PVSim.Causal.askAll,AspisV8R19.OracleProgramOps.bind,
      PVSim.Causal.answerAt,List.getElem?_cons_zero,Option.getD_some]
    rw [hc]
    congr 1
    funext block
    rw [suffix _ _ _ (source_at_refresh hash seed self s at0 block),cached_candidate block 0 (by omega)]
  · have hw : self.word.val < 8 := by omega
    rw [source_cursor_cached platform self hw]
    simp only [PVSim.Causal.nextCode,if_neg refresh,AspisV8R19.OracleProgramOps.bind]
    rw [suffix _ _ _ (source_at_cached hash seed self s at0 (by omega))]
    rw [hb,hwv,cached_candidate s.block s.word (by omega)]

#print axioms mask_at_cached
#print axioms mask_at_refresh
#print axioms mask_word_model
#print axioms source_at_cached
#print axioms source_at_refresh
#print axioms source_word_model
end PTOP.R2L.Material
end
