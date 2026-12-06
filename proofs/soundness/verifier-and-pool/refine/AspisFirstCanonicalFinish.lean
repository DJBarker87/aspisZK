import AspisFirstCanonicalReduce

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Canonical four-limb data, with no hidden execution conclusion. -/
def FirstCanonQ (q : aspis_r1_cost_probe.fast_pairing.canonical.Q) : Prop :=
  ∀ k : Fin 4, CanonM31 (q.val[k.val]'(by simp))

def firstQSource (q : aspis_r1_cost_probe.fast_pairing.canonical.Q) : aspis_core.field.QM31 :=
  ⟨⟨q.val[0]'(by simp),q.val[1]'(by simp)⟩,
    ⟨q.val[2]'(by simp),q.val[3]'(by simp)⟩⟩

noncomputable def firstDotValue (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot) : QM31Exact :=
  ⟨⟨((d.sums.val[0]'(by simp)).val : M31Exact),((d.sums.val[1]'(by simp)).val : M31Exact)⟩,
    ⟨((d.sums.val[2]'(by simp)).val : M31Exact),((d.sums.val[3]'(by simp)).val : M31Exact)⟩⟩

/-- Complete private dot finish, on its whole u64-state domain. -/
theorem first_canonical_finish (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot) :
    ∃ q, aspis_r1_cost_probe.fast_pairing.canonical.Dot.finish d = Result.ok q ∧
      FirstCanonQ q ∧ absQM31 (firstQSource q) = firstDotValue d := by
  obtain ⟨a,ha,ca,ea⟩ := first_canonical_reduce (d.sums.val[0]'(by simp))
  obtain ⟨b,hb,cb,eb⟩ := first_canonical_reduce (d.sums.val[1]'(by simp))
  obtain ⟨c,hc,cc,ec⟩ := first_canonical_reduce (d.sums.val[2]'(by simp))
  obtain ⟨e,he,ce,ee⟩ := first_canonical_reduce (d.sums.val[3]'(by simp))
  let q := Array.make 4#usize [a,b,c,e]
  refine ⟨q,?_,?_,?_⟩
  · have ar (i : Usize) (hi : i.val < 4) : Array.index_usize d.sums i =
        Result.ok (d.sums.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
    simp only [aspis_r1_cost_probe.fast_pairing.canonical.Dot.finish,
      ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),ar 3#usize (by decide),
      UScalar.ofNatCore_val_eq,ha,hb,hc,he,bind_ok,q]
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k
    · simpa [q] using ca
    · simpa [q] using cb
    · simpa [q] using cc
    · simpa [q] using ce
  · apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp only [absQM31,absCM31,firstQSource,firstDotValue,q,Array.make_val,
        List.getElem_cons_zero,List.getElem_cons_succ,ea,eb,ec,ee]

/-- value and finish are the same pinned computation, for all states. -/
theorem first_canonical_value_eq_finish (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot) :
    aspis_r1_cost_probe.fast_pairing.canonical.Dot.value d =
      aspis_r1_cost_probe.fast_pairing.canonical.Dot.finish d := by
  unfold aspis_r1_cost_probe.fast_pairing.canonical.Dot.value
    aspis_r1_cost_probe.fast_pairing.canonical.Dot.finish
  rfl

/-- Reconstruct the actual QM31 from every private four-limb carrier. -/
theorem first_qm31_of (q : aspis_r1_cost_probe.fast_pairing.canonical.Q) :
    aspis_r1_cost_probe.fast_pairing.qm31_of q = Result.ok (firstQSource q) := by
  have ar (i : Usize) (hi : i.val < 4) : Array.index_usize q i =
      Result.ok (q.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
  simp only [aspis_r1_cost_probe.fast_pairing.qm31_of,
    aspis_r1_cost_probe.fast_pairing.canonical.Q.limbs,
    ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),ar 3#usize (by decide),
    UScalar.ofNatCore_val_eq,bind_ok,firstQSource]

#print axioms first_canonical_finish
#print axioms first_canonical_value_eq_finish
#print axioms first_qm31_of
end AspisRefine
