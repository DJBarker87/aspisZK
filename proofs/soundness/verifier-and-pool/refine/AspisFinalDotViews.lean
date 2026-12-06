import AspisFinalDotPush
import AspisFinalDotReduce
import AspisWideLimbsRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

theorem final_dot_checked (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    checked_q x = Result.ok (.Ok (finalQ x)) := by
  have hlt (a : aspis_core.field.M31) (ha : CanonM31 a) : a.val < canonical.P.val := by
    rw [final_dot_prime,emitted_P_val]
    exact ha
  simp [checked_q,limbs_of,canonical.Q.from_limbs,finalQ,Array.index_usize,
    hlt _ hx.1.1,hlt _ hx.1.2,hlt _ hx.2.1,hlt _ hx.2.2]

theorem final_dot_from_wide (x : aspis_core.field.wide_exact.WideExact) :
    canonical.Q.from_wide x = Result.ok (Array.make 2#usize [finalQ x.c0,finalQ x.c1]) := by
  simp [canonical.Q.from_wide,wide_to_limbs_exact,finalQ,Array.index_usize]

theorem final_dot_qm31_of (x : aspis_core.field.QM31) : qm31_of (finalQ x) = Result.ok x := by
  simp [qm31_of,canonical.Q.limbs,finalQ,Array.index_usize]

/-- Finish is total for arbitrary u64 sums; only accumulation needs a cap. -/
theorem final_dot_finish (d : canonical.Dot) :
    ∃ x, canonical.Dot.finish d = Result.ok (finalQ x) ∧
      CanonQM31 x ∧ absQM31 x = finalAbsDot d := by
  obtain ⟨a,ha,ca,ea⟩ := final_dot_reduce (d.sums.val[0]'(by simp))
  obtain ⟨b,hb,cb,eb⟩ := final_dot_reduce (d.sums.val[1]'(by simp))
  obtain ⟨c,hc,cc,ec⟩ := final_dot_reduce (d.sums.val[2]'(by simp))
  obtain ⟨e,he,ce,ee⟩ := final_dot_reduce (d.sums.val[3]'(by simp))
  refine ⟨⟨⟨a,b⟩,⟨c,e⟩⟩,?_,⟨⟨ca,cb⟩,⟨cc,ce⟩⟩,?_⟩
  · simp [canonical.Dot.finish,Array.index_usize,ha,hb,hc,he,finalQ]
  · ext <;> simp [absQM31,absCM31,finalAbsDot,ea,eb,ec,ee]

theorem final_dot_new :
    ∃ d, canonical.Dot.new = Result.ok d ∧ finalDotBound d 0 ∧ finalAbsDot d = 0 := by
  refine ⟨⟨Array.repeat 4#usize 0#u64⟩,rfl,?_,?_⟩
  · intro k
    simp only [Array.repeat_val,List.getElem_replicate]
    change (0:Nat) ≤ 0
    omega
  · ext <;> simp [finalAbsDot,Array.repeat_val]

#print axioms final_dot_checked
#print axioms final_dot_from_wide
#print axioms final_dot_qm31_of
#print axioms final_dot_finish
#print axioms final_dot_new
end AspisRefine
