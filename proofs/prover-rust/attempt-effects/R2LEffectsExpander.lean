import R2LEffectsMaskSeed
import R2LMaterialMaskWord
import R2LMaterialWord

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local instance] Classical.propDecidable

/-- The ordered domain/seed/counter slices. Counter encoding is the emitted
U64 little-endian operation; wrapping belongs to the subsequent state update. -/
def expanderParts (domain : Slice U8) (seed : Array U8 32#usize) (counter : U64) :
    Slice (Slice U8) := Array.to_slice (Array.make 3#usize
      [domain,Array.to_slice seed,Array.to_slice (core.num.U64.to_le_bytes counter)])

/-- Exactly one refresh read at word eight, otherwise a cached decode. The
pure decoder retains invalid-offset failures and the arbitrary suffix. -/
def maskWordProgram {A : Type} (self : SeedExpander Hash)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if self.word = 8#usize then
    .ask (digestAddress (expanderParts MASK_EXPAND_DOMAIN self.seed self.counter)) fun answer =>
      resultProgram (Material.consumeMaskBlock {self with
        counter := core.num.U64.wrapping_add self.counter 1#u64,
        block := sourceState answer, word := 0#usize}) next
  else resultProgram (Material.consumeMaskBlock self) next

/-- A single shared oracle is the stored digest state; no OS claim is made. -/
theorem mask_word_source_program {A : Type} (oracle : Hash) (self : SeedExpander Hash)
    (sameOracle : self.hash = oracle)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (SeedExpander.next_word oracleDigest self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (maskWordProgram self next)).2 := by
  rw [Material.mask_next_word]
  unfold maskWordProgram
  split
  · rw [Material.mask_expander_block]
    simp only [oracleDigest,sameOracle,bind_ok,eval,expanderParts,result_program_eval]
  · exact (result_program_eval _ _ _).symm

/-- The zeroizing dereference precedes the source-expander read. Its failure
or divergence stops here, without inventing a digest or losing earlier reads. -/
def sourceWordProgram {A : Type} (self : Profile21SourceExpander Hash)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if self.word = 8#usize then
    resultProgram (zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed) fun seed =>
      .ask (digestAddress (expanderParts PROFILE21_SOURCE_EXPAND_DOMAIN seed self.counter)) fun answer =>
        resultProgram (Material.consumeBlock {self with
          counter := core.num.U64.wrapping_add self.counter 1#u64,
          block := sourceState answer, word := 0#usize}) next
  else resultProgram (Material.consumeBlock self) next

theorem source_word_source_program {A : Type} (oracle : Hash)
    (self : Profile21SourceExpander Hash) (sameOracle : self.hash = oracle)
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind (Profile21SourceExpander.next_word oracleDigest self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (sourceWordProgram self next)).2 := by
  rw [Material.next_word]
  unfold sourceWordProgram
  split
  · simp only [result_program_eval,bind_tc_eq,Std.bind_assoc]
    apply effect_bind_congr
    intro seed
    rw [Material.expander_block]
    simp only [oracleDigest,sameOracle,bind_ok,eval,expanderParts,result_program_eval]
  · exact (result_program_eval _ _ _).symm

/-- Refresh contributes one occurrence even if the decoder or suffix fails. -/
theorem mask_word_refresh_trace {A : Type} (oracle : Hash) (self : SeedExpander Hash)
    (refresh : self.word = 8#usize)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    let address := digestAddress (expanderParts MASK_EXPAND_DOMAIN self.seed self.counter)
    let suffix := resultProgram (Material.consumeMaskBlock {self with
      counter := core.num.U64.wrapping_add self.counter 1#u64,
      block := sourceState (oracle address), word := 0#usize}) next
    eval oracle (maskWordProgram self next) =
      ((address,oracle address)::(eval oracle suffix).1,(eval oracle suffix).2) := by
  simp only [maskWordProgram,if_pos refresh,eval]

/-- Cached words make no expander query; any queries in next remain. -/
theorem mask_word_cached_program {A : Type} (self : SeedExpander Hash)
    (cached : self.word ≠ 8#usize)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    maskWordProgram self next = resultProgram (Material.consumeMaskBlock self) next := by
  exact if_neg cached

#print axioms mask_word_source_program
#print axioms source_word_source_program
#print axioms mask_word_refresh_trace
#print axioms mask_word_cached_program
end PTOP.R2L
end
