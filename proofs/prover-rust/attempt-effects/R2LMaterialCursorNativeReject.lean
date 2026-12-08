import R2LMaterialCursorReject
import R2LMaterialRejectionLoop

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

/-- Relate continuations only at actual native returns; all other outcomes stay. -/
theorem cursor_bind_returned {A B : Type} (step : Result A) (f g : A → Result B)
    (same : ∀ value, step=ok value → f value=g value) :
    Aeneas.Std.bind step f = Aeneas.Std.bind step g := by
  rcases native_result_cases step with ⟨value,h⟩ | ⟨error,h⟩ | h
  · rw [h,bind_ok,bind_ok]; exact same value h
  · simp [h]
  · simp [h]

theorem mask_consume_hash {H : Type} (self : SeedExpander H)
    (out : U32 × SeedExpander H) (returned : consumeMaskBlock self = ok out) :
    out.2.hash=self.hash := by
  unfold consumeMaskBlock at returned
  obtain ⟨slice,hs,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨result,hr,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨array,ha,returned⟩ := I1.bind_returns _ _ _ returned
  cases Result.ok_injective returned
  rfl

theorem mask_next_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (out : U32 × SeedExpander H)
    (returned : SeedExpander.next_word dg self = ok out) : out.2.hash=self.hash := by
  rw [mask_next_word] at returned
  split at returned
  · obtain ⟨block,hb,returned⟩ := I1.bind_returns _ _ _ returned
    exact mask_consume_hash {self with counter := core.num.U64.wrapping_add self.counter 1#u64,block := block,word := 0#usize} out returned
  · exact mask_consume_hash self out returned

/-- Exact emitted finite rejection call, including every native outer failure.
This normalization does not assume valid cursor, seed readback or exhaustion avoidance. -/
theorem mask_rejection_native_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : SeedExpander Hash), self.hash=oracle →
    ∀ next : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A),
    Aeneas.Std.bind (rejectMaskM31 oracleDigest n self)
      (fun pair => (eval oracle (next pair)).2) =
      (eval oracle (maskCursorReject n self next)).2 := by
  induction n with
  | zero => intros; simp only [rejectMaskM31,maskCursorReject,bind_ok]
  | succ n ih =>
    intro self sameOracle next
    simp only [rejectMaskM31,maskCursorReject,bind_tc_eq,Std.bind_assoc]
    rw [← mask_cursor_word_source oracle self sameOracle]
    apply cursor_bind_returned
    rintro ⟨word,st⟩ returned
    have hashEq : st.hash=oracle := (mask_next_hash oracleDigest self _ returned).trans sameOracle
    by_cases accepts : word &&& 2147483647#u32 < aspis_core.field.P
    · simp only [uncurry_apply_pair,accepts,ite_true,bind_ok]
    · simpa only [uncurry_apply_pair,accepts,ite_false] using ih st hashEq next

theorem mask_m31_native_program {A : Type} (oracle : Hash) (self : SeedExpander Hash)
    (sameOracle : self.hash=oracle)
    (next : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × SeedExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (SeedExpander.m31 oracleDigest self)
      (fun pair => (eval oracle (next pair)).2) =
      (eval oracle (maskCursorReject 16 self next)).2 := by
  rw [mask_m31]
  exact mask_rejection_native_program oracle 16 self sameOracle next

theorem source_consume_hash {H : Type} (self : Profile21SourceExpander H)
    (out : U32 × Profile21SourceExpander H) (returned : consumeBlock self = ok out) :
    out.2.hash=self.hash := by
  unfold consumeBlock at returned
  obtain ⟨slice,hs,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨result,hr,returned⟩ := I1.bind_returns _ _ _ returned
  obtain ⟨array,ha,returned⟩ := I1.bind_returns _ _ _ returned
  cases Result.ok_injective returned
  rfl

theorem source_next_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) (out : U32 × Profile21SourceExpander H)
    (returned : Profile21SourceExpander.next_word dg self = ok out) : out.2.hash=self.hash := by
  rw [next_word] at returned
  split at returned
  · obtain ⟨seed,hs,returned⟩ := I1.bind_returns _ _ _ returned
    obtain ⟨block,hb,returned⟩ := I1.bind_returns _ _ _ returned
    exact source_consume_hash {self with counter := core.num.U64.wrapping_add self.counter 1#u64,block := block,word := 0#usize} out returned
  · exact source_consume_hash self out returned

/-- Exact emitted finite rejection call, including every native outer failure.
This normalization does not assume valid cursor, seed readback or exhaustion avoidance. -/
theorem source_rejection_native_program {A : Type} (oracle : Hash) (n : Nat) :
    ∀ (self : Profile21SourceExpander Hash), self.hash=oracle →
    ∀ next : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A),
    Aeneas.Std.bind (rejectM31 oracleDigest n self)
      (fun pair => (eval oracle (next pair)).2) =
      (eval oracle (sourceCursorReject n self next)).2 := by
  induction n with
  | zero => intros; simp only [rejectM31,sourceCursorReject,bind_ok]
  | succ n ih =>
    intro self sameOracle next
    simp only [rejectM31,sourceCursorReject,bind_tc_eq,Std.bind_assoc]
    rw [← source_cursor_word_source oracle self sameOracle]
    apply cursor_bind_returned
    rintro ⟨word,st⟩ returned
    have hashEq : st.hash=oracle := (source_next_hash oracleDigest self _ returned).trans sameOracle
    by_cases accepts : word &&& 2147483647#u32 < aspis_core.field.P
    · simp only [uncurry_apply_pair,accepts,ite_true,bind_ok]
    · simpa only [uncurry_apply_pair,accepts,ite_false] using ih st hashEq next

theorem source_m31_native_program {A : Type} (oracle : Hash) (self : Profile21SourceExpander Hash)
    (sameOracle : self.hash=oracle)
    (next : core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError × Profile21SourceExpander Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (Profile21SourceExpander.m31 oracleDigest self)
      (fun pair => (eval oracle (next pair)).2) =
      (eval oracle (sourceCursorReject 16 self next)).2 := by
  rw [m31]
  exact source_rejection_native_program oracle 16 self sameOracle next

#print axioms cursor_bind_returned
#print axioms mask_consume_hash
#print axioms mask_next_hash
#print axioms mask_rejection_native_program
#print axioms mask_m31_native_program
#print axioms source_consume_hash
#print axioms source_next_hash
#print axioms source_rejection_native_program
#print axioms source_m31_native_program
end PTOP.R2L.Material
end
