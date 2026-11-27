import SourceEvaluationDense
import Mathlib.Algebra.BigOperators.Fin

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def physicalRawIndex (word64 : PlatformWord64) (r : Fin 1024) : Usize :=
  Usize.ofNatCore (PVSim.Guard.inverseRow r.val) (by
    have h := inverseRow_bound r.val
    scalar_tac)

@[simp] theorem physicalRawIndex_val (word64 : PlatformWord64) (r : Fin 1024) :
    (physicalRawIndex word64 r).val = PVSim.Guard.inverseRow r.val := by
  simp [physicalRawIndex]

/-- Raw evaluation on constructor-generated factors, rather than an incoming
raw-weight or desired equality hypothesis. -/
theorem constructor_raw_semantic {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (alpha : Array K 10#usize) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (points : Array (Array K 10#usize) 3#usize) (w : weights.Weights)
    (kind j : Usize) (hk : 1 ≤ kind.val ∧ kind.val ≤ 3) (hj : j.val < 1024)
    (hpoints : aspis_core.state_only_prefix.r0.statement_points alpha = ok points)
    (hp : ∀ k i, k < 3 → i < 10 → ValueCanonical points.val[k]!.val[i]!)
    (hnew : weights.Weights.new transport.Variant.S2 alpha z = ok (core.result.Result.Ok w))
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ out, weights.Weights.raw w kind j = ok out ∧ ValueCanonical out ∧
      D out = binaryEvaluationWeight 10 (nativeBinaryFactor D points.val[kind.val-1]!) (rowPerm j.val) := by
  obtain ⟨hvar,_,hf⟩ := new_semantic_factor_law word64 D mulRef alpha z points w hpoints hp hnew
  let k : Fin 3 := ⟨kind.val-1,by omega⟩
  obtain ⟨out,he,hcan,hD⟩ := semantic_factor_product word64 D mulRef points w.factors k j hj (hf k) hOne
  refine ⟨out,?_,hcan,hD⟩
  rw [raw_semantic_dispatch word64 w kind j hk hvar]
  exact he

/-- V1: each of the three actual semantic point evaluations is the physical-row
contraction with the same returning S2 constructor's native raw weights. -/
theorem value_V1_semantic_claim {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (alpha : Array K 10#usize) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (w : weights.Weights) (kind : Usize) (hk : 1 ≤ kind.val ∧ kind.val ≤ 3)
    (column : Slice K) (hsize : Slice.len column = 1024#usize)
    (hAlpha : ValuePointCanonical alpha)
    (hColumn : ∀ i, i < column.length → ValueCanonical column.val[i]!)
    (hnew : weights.Weights.new transport.Variant.S2 alpha z = ok (core.result.Result.Ok w))
    (hZero : D aspis_core.field.QM31.ZERO = 0)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ (points : Array (Array K 10#usize) 3#usize) (claim : K) (raw : Fin 1024 → K),
      r1_wire.statement_points alpha = ok points ∧
      aspis_statement.constraints_v4.multilinear_evaluate_qm31 column points.val[kind.val-1]! = ok (some claim) ∧
      ValueCanonical claim ∧
      (∀ r, weights.Weights.raw w kind (physicalRawIndex word64 r) = ok (raw r) ∧ ValueCanonical (raw r)) ∧
      D claim = ∑ r : Fin 1024, D column.val[r.val]! * D (raw r) := by
  classical
  obtain ⟨points,hpoints,hpc⟩ := statement_points_canonical word64 D addRef mulRef alpha hAlpha
  have hRaw : ∀ r : Fin 1024, ∃ out,
      weights.Weights.raw w kind (physicalRawIndex word64 r) = ok out ∧ ValueCanonical out ∧
      D out = binaryEvaluationWeight 10 (nativeBinaryFactor D points.val[kind.val-1]!) r.val := by
    intro r
    obtain ⟨out,he,hcan,hD⟩ := constructor_raw_semantic word64 D mulRef alpha z points w kind
      (physicalRawIndex word64 r) hk (by simp only [physicalRawIndex_val]; exact inverseRow_bound r.val)
      hpoints hpc hnew hOne
    refine ⟨out,he,hcan,?_⟩
    simpa only [physicalRawIndex_val,rowPerm_inverse r.val r.isLt] using hD
  let raw : Fin 1024 → K := fun r => Classical.choose (hRaw r)
  have hrawD (r : Fin 1024) : D (raw r) =
      binaryEvaluationWeight 10 (nativeBinaryFactor D points.val[kind.val-1]!) r.val :=
    (Classical.choose_spec (hRaw r)).2.2
  obtain ⟨claim,he,hcan,hD⟩ := multilinear_evaluate_dense word64 D addRef mulRef column
    points.val[kind.val-1]! hsize hColumn (by intro i hi; exact hpc (kind.val-1) i (by omega) hi) hZero hOne
  refine ⟨points,claim,raw,by simpa only [r1_wire.statement_points] using hpoints,he,hcan,?_,?_⟩
  · intro r
    exact ⟨(Classical.choose_spec (hRaw r)).1,(Classical.choose_spec (hRaw r)).2.1⟩
  · rw [Finset.sum_range] at hD
    rw [hD]
    apply Finset.sum_congr rfl
    intro r _
    rw [hrawD r]

#print value_V1_semantic_claim
#print axioms physicalRawIndex
#print axioms physicalRawIndex_val
#print axioms constructor_raw_semantic
#print axioms value_V1_semantic_claim
end PVSim.SourceGuard
