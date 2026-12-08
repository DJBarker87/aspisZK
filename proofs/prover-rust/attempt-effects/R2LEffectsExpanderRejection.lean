import R2LEffectsExpanderState
import R2LMaterialMaskRejectionLoop
import R2LMaterialRejectionLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-- Reify every candidate, including rejects, in the emitted finite loop. -/
def rejectMaskProgram {A : Type} : Nat → SeedExpander Hash →
    ((core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0, self, next => next (.Err .MaskSampleExhausted,self)
  | n+1, self, next => maskWordProgram self fun pair =>
      let candidate := pair.1 &&& 2147483647#u32
      if candidate < aspis_core.field.P then next (.Ok candidate,pair.2)
      else rejectMaskProgram n pair.2 next

def rejectSourceProgram {A : Type} : Nat → Profile21SourceExpander Hash →
    ((core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A)
  | 0, self, next => next (.Err .MaskSampleExhausted,self)
  | n+1, self, next => sourceWordProgram self fun pair =>
      let candidate := pair.1 &&& 2147483647#u32
      if candidate < aspis_core.field.P then next (.Ok candidate,pair.2)
      else rejectSourceProgram n pair.2 next

/-- All finite rejection outcomes, with the same shared oracle across every
iteration. The stored-hash invariant is derived from the emitted word step. -/
theorem mask_rejection_source_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : SeedExpander Hash), self.hash = oracle →
    ∀ next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A),
    Aeneas.Std.bind (Material.rejectMaskM31 oracleDigest n self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (rejectMaskProgram n self next)).2 := by
  induction n with
  | zero => intros; simp only [Material.rejectMaskM31,rejectMaskProgram,bind_ok]
  | succ n ih =>
    intro self sameOracle next
    simp only [Material.rejectMaskM31,rejectMaskProgram,bind_tc_eq,Std.bind_assoc]
    rw [← mask_word_source_program oracle self sameOracle]
    apply effect_bind_returned_congr
    rintro ⟨word,st⟩ returned
    have hashEq : st.hash = oracle := (mask_next_word_hash oracleDigest self _ returned).trans sameOracle
    by_cases accepts : word &&& 2147483647#u32 < aspis_core.field.P
    · simp only [uncurry_apply_pair,accepts,ite_true,bind_ok]
    · simpa only [uncurry_apply_pair,accepts,ite_false] using ih st hashEq next

theorem source_rejection_source_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : Profile21SourceExpander Hash), self.hash = oracle →
    ∀ next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × Profile21SourceExpander Hash →
      Program Bytes State (Result A),
    Aeneas.Std.bind (Material.rejectM31 oracleDigest n self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (rejectSourceProgram n self next)).2 := by
  induction n with
  | zero => intros; simp only [Material.rejectM31,rejectSourceProgram,bind_ok]
  | succ n ih =>
    intro self sameOracle next
    simp only [Material.rejectM31,rejectSourceProgram,bind_tc_eq,Std.bind_assoc]
    rw [← source_word_source_program oracle self sameOracle]
    apply effect_bind_returned_congr
    rintro ⟨word,st⟩ returned
    have hashEq : st.hash = oracle := (source_next_word_hash oracleDigest self _ returned).trans sameOracle
    by_cases accepts : word &&& 2147483647#u32 < aspis_core.field.P
    · simp only [uncurry_apply_pair,accepts,ite_true,bind_ok]
    · simpa only [uncurry_apply_pair,accepts,ite_false] using ih st hashEq next

/-- Sixteen candidates is the actual source budget, not a success premise. -/
theorem mask_m31_source_program {A : Type} (oracle : Hash) (self : SeedExpander Hash)
    (sameOracle : self.hash = oracle)
    (next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (SeedExpander.m31 oracleDigest self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (rejectMaskProgram 16 self next)).2 := by
  rw [Material.mask_m31]
  exact mask_rejection_source_program oracle 16 self sameOracle next

theorem source_m31_source_program {A : Type} (oracle : Hash) (self : Profile21SourceExpander Hash)
    (sameOracle : self.hash = oracle)
    (next : (core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (Profile21SourceExpander.m31 oracleDigest self)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (rejectSourceProgram 16 self next)).2 := by
  rw [Material.m31]
  exact source_rejection_source_program oracle 16 self sameOracle next

#print axioms mask_rejection_source_program
#print axioms source_rejection_source_program
#print axioms mask_m31_source_program
#print axioms source_m31_source_program
end PTOP.R2L
end
