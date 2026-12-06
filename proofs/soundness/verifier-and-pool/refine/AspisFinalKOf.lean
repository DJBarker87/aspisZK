import AspisReduceRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- k_of reduces all four full-width limbs. The preceding arithmetic must
separately establish that its wrapping expressions had their integer values. -/
theorem final_k_of_refines (a b c d : U64) :
    ∃ z, aspis_r1_cost_probe.verifier.candidate.one_tx.k_of
        (Array.make 4#usize [a,b,c,d]) = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z =
        (⟨⟨(a.val : M31Exact),(b.val : M31Exact)⟩,
          ⟨(c.val : M31Exact),(d.val : M31Exact)⟩⟩ : QM31Exact) := by
  obtain ⟨a',ha,ca,ea⟩ := m31_reduce_u64_refines a
  obtain ⟨b',hb,cb,eb⟩ := m31_reduce_u64_refines b
  obtain ⟨c',hc,cc,ec⟩ := m31_reduce_u64_refines c
  obtain ⟨d',hd,cd,ed⟩ := m31_reduce_u64_refines d
  refine ⟨⟨⟨a',b'⟩,⟨c',d'⟩⟩,?_,⟨⟨ca,cb⟩,⟨cc,cd⟩⟩,?_⟩
  · simp [aspis_r1_cost_probe.verifier.candidate.one_tx.k_of,Array.index_usize,ha,hb,hc,hd]
  · ext <;> simp [absQM31,absCM31,ea,eb,ec,ed]

#print axioms final_k_of_refines
end AspisRefine
