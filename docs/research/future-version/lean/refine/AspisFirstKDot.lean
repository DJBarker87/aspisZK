import AspisFirstCanonicalPush

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstKBound (d : aspis_r1_cost_probe.fast_pairing.KbyKDot) : Prop :=
  FirstDotBound d.dot d.count.val
noncomputable def firstKValue (d : aspis_r1_cost_probe.fast_pairing.KbyKDot) : QM31Exact := firstDotValue d.dot

theorem first_k_new :
    ∃ d, aspis_r1_cost_probe.fast_pairing.KbyKDot.new = Result.ok d ∧
      d.count.val = 0 ∧ FirstKBound d ∧ firstKValue d = 0 := by
  obtain ⟨dot,hd,hb,hv⟩ := first_canonical_new
  refine ⟨⟨dot,0#usize⟩,?_,by simp only [UScalar.ofNatCore_val_eq],?_,hv⟩
  · simp only [aspis_r1_cost_probe.fast_pairing.KbyKDot.new,hd,bind_ok]
  · simpa only [FirstKBound,UScalar.ofNatCore_val_eq] using hb

/-- Canonical operand domain and internal count/sum bounds. The source's
iterator/count increment and all raw-product accumulation are nonwrapping. -/
theorem first_k_push (d : aspis_r1_cost_probe.fast_pairing.KbyKDot)
    (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y)
    (hn : d.count.val < 4096) (hb : FirstKBound d) :
    ∃ out, aspis_r1_cost_probe.fast_pairing.KbyKDot.push d x y = Result.ok (.Ok (),out) ∧
      out.count.val = d.count.val+1 ∧ FirstKBound out ∧
      firstKValue out = firstKValue d+absQM31 x*absQM31 y := by
  obtain ⟨dot,hd,hbd,hv⟩ := first_canonical_push d.dot x y hx hy d.count.val hn hb
  have hg : ¬d.count ≥ aspis_r1_cost_probe.fast_pairing.MAX_TERMS := by
    unfold aspis_r1_cost_probe.fast_pairing.MAX_TERMS
    change ¬(4096#usize).val ≤ d.count.val
    simpa only [UScalar.ofNatCore_val_eq] using (Nat.not_le_of_lt hn)
  have en : (Usize.wrapping_add d.count 1#usize).val = d.count.val+1 := by
    exact geometry_guard_increment_no_wrap d.count 4096#usize (by simpa only [UScalar.ofNatCore_val_eq] using hn)
  refine ⟨⟨dot,Usize.wrapping_add d.count 1#usize⟩,?_,en,?_,hv⟩
  · simp only [aspis_r1_cost_probe.fast_pairing.KbyKDot.push,hg,ite_false,
      first_checked_q x hx,first_checked_q y hy,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,hd,bind_lift]
  · change FirstDotBound dot (Usize.wrapping_add d.count 1#usize).val
    rw [en]
    exact hbd

/-- The explicit MAX_TERMS complement is clean rejection with unchanged state. -/
theorem first_k_full (d : aspis_r1_cost_probe.fast_pairing.KbyKDot)
    (x y : aspis_core.field.QM31) (hn : 4096 ≤ d.count.val) :
    aspis_r1_cost_probe.fast_pairing.KbyKDot.push d x y = Result.ok (.Err (),d) := by
  have hg : d.count ≥ aspis_r1_cost_probe.fast_pairing.MAX_TERMS := by
    unfold aspis_r1_cost_probe.fast_pairing.MAX_TERMS
    change (4096#usize).val ≤ d.count.val
    simpa only [UScalar.ofNatCore_val_eq] using hn
  simp only [aspis_r1_cost_probe.fast_pairing.KbyKDot.push,hg,ite_true]

/-- Finish is total, canonical, and reads exactly the accumulated residues. -/
theorem first_k_finish (d : aspis_r1_cost_probe.fast_pairing.KbyKDot) :
    ∃ x, aspis_r1_cost_probe.fast_pairing.KbyKDot.finish d = Result.ok x ∧
      CanonQM31 x ∧ absQM31 x = firstKValue d := by
  obtain ⟨q,hq,cq,eq⟩ := first_canonical_finish d.dot
  refine ⟨firstQSource q,?_,?_,eq⟩
  · simp only [aspis_r1_cost_probe.fast_pairing.KbyKDot.finish,hq,bind_ok,first_qm31_of]
  · exact ⟨⟨cq ⟨0,by decide⟩,cq ⟨1,by decide⟩⟩,⟨cq ⟨2,by decide⟩,cq ⟨3,by decide⟩⟩⟩

theorem first_k_value_eq_finish (d : aspis_r1_cost_probe.fast_pairing.KbyKDot) :
    aspis_r1_cost_probe.fast_pairing.KbyKDot.value d = aspis_r1_cost_probe.fast_pairing.KbyKDot.finish d := by
  unfold aspis_r1_cost_probe.fast_pairing.KbyKDot.value aspis_r1_cost_probe.fast_pairing.KbyKDot.finish
  rw [first_canonical_value_eq_finish]

#print axioms first_k_new
#print axioms first_k_push
#print axioms first_k_full
#print axioms first_k_finish
#print axioms first_k_value_eq_finish
end AspisRefine
