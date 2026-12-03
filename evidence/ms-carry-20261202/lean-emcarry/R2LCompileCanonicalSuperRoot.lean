import R2LCompileCanonicalMembership

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Full emitted super_root step: both flags and every node index, including
out-of-range counters, return the symbolic canonicality decision. -/
theorem witness_super_root_step_spec (platform : I1.PlatformWord64)
    (a : Array (Array aspis_core.field.M31 8#usize) 3#usize)
    (valid : Bool) (node : Usize) :
    forest_witness_canonical_loop1.body a valid node = digestsStep a valid node := by
  unfold forest_witness_canonical_loop1.body digestsStep
  simp only [lift, bind_ok, I3.slice_array_length, show (3#usize).val = 3 from rfl]
  by_cases hk : node.val < 3
  · have hs : node < 3#usize := hk
    simp only [hs, hk, ↓reduceIte]
    cases valid
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]
    · simp only [↓reduceIte, bind_ok, Bool.true_and]
      rw [I2.idx_ok29 a node hk]
      simp only [bind_ok, digest_spec platform]
  · have hs : ¬ node < 3#usize := hk
    simp only [hs, hk, ↓reduceIte]

theorem witness_super_root_loop_spec (platform : I1.PlatformWord64)
    (a : Array (Array aspis_core.field.M31 8#usize) 3#usize)
    (valid : Bool) (node : Usize) :
    forest_witness_canonical_loop1 a valid node =
      ok (decide (valid = true ∧ DigestsTail a node.val)) := by
  unfold forest_witness_canonical_loop1
  exact digests_loop_spec platform (by decide) a _
    (witness_super_root_step_spec platform a) valid node

#print axioms witness_super_root_step_spec
#print axioms witness_super_root_loop_spec
end PTOP.R2L.Compile
end
