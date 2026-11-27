import AspisFirstBaseIndex
import AspisReduceRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstRawQuartet (x : Array U64 4#usize) : QM31Exact :=
  ⟨⟨((x.val[0]'(by simp)).val : M31Exact),((x.val[1]'(by simp)).val : M31Exact)⟩,
    ⟨((x.val[2]'(by simp)).val : M31Exact),((x.val[3]'(by simp)).val : M31Exact)⟩⟩

/-- Actual full-width k_of; all raw representatives are covered. -/
theorem first_k_of_refines (x : Array U64 4#usize) :
    ∃ q, aspis_r1_cost_probe.verifier.candidate.one_tx.k_of x = Result.ok q ∧
      CanonQM31 q ∧ absQM31 q = firstRawQuartet x := by
  obtain ⟨a,ha,ca,ea⟩ := m31_reduce_u64_refines (x.val[0]'(by simp))
  obtain ⟨b,hb,cb,eb⟩ := m31_reduce_u64_refines (x.val[1]'(by simp))
  obtain ⟨c,hc,cc,ec⟩ := m31_reduce_u64_refines (x.val[2]'(by simp))
  obtain ⟨d,hd,cd,ed⟩ := m31_reduce_u64_refines (x.val[3]'(by simp))
  refine ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,?_,⟨⟨ca,cb⟩,⟨cc,cd⟩⟩,?_⟩
  · have ar (i : Usize) (hi : i.val < 4) : Array.index_usize x i =
        Result.ok (x.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
    simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.k_of,
      ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),ar 3#usize (by decide),
      UScalar.ofNatCore_val_eq,ha,hb,hc,hd,bind_ok]
  · apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp only [absQM31,absCM31,firstRawQuartet,ea,eb,ec,ed]

noncomputable def firstBaseValue (acc : Array U64 416#usize) (a : Fin 26) (b : Fin 4) : QM31Exact :=
  ⟨⟨((firstBaseAt acc a b 0).val : M31Exact),((firstBaseAt acc a b 1).val : M31Exact)⟩,
    ⟨((firstBaseAt acc a b 2).val : M31Exact),((firstBaseAt acc a b 3).val : M31Exact)⟩⟩

#print axioms first_k_of_refines
end AspisRefine
