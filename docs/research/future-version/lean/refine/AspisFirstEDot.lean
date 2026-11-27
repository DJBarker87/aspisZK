import AspisFirstWideQ

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstEBound (d : aspis_r1_cost_probe.fast_pairing.EbyKDot) : Prop :=
  FirstDotBound d.c0 d.count.val ∧ FirstDotBound d.c1 d.count.val
noncomputable def firstEValue (d : aspis_r1_cost_probe.fast_pairing.EbyKDot) : AspisWideTower.WideExact :=
  ⟨firstDotValue d.c0,firstDotValue d.c1⟩

theorem first_e_new :
    ∃ d, aspis_r1_cost_probe.fast_pairing.EbyKDot.new = Result.ok d ∧
      d.count.val = 0 ∧ FirstEBound d ∧ firstEValue d = 0 := by
  obtain ⟨dot,hd,hb,hv⟩ := first_canonical_new
  refine ⟨⟨dot,dot,0#usize⟩,?_,by simp only [UScalar.ofNatCore_val_eq],?_,?_⟩
  · simp only [aspis_r1_cost_probe.fast_pairing.EbyKDot.new,hd,bind_ok]
  · simpa only [FirstEBound,UScalar.ofNatCore_val_eq] using And.intro hb hb
  · apply QuadraticAlgebra.ext <;> simpa [firstEValue] using hv

/-- The emitted two-coordinate dot push, including its count no-wrap proof. -/
theorem first_e_push (d : aspis_r1_cost_probe.fast_pairing.EbyKDot)
    (x : aspis_core.field.wide_exact.WideExact) (y : aspis_core.field.QM31)
    (hx : CanonE x) (hy : CanonQM31 y) (hn : d.count.val < 4096) (hb : FirstEBound d) :
    ∃ out, aspis_r1_cost_probe.fast_pairing.EbyKDot.push d x y = Result.ok (.Ok (),out) ∧
      out.count.val = d.count.val+1 ∧ FirstEBound out ∧
      firstEValue out = firstEValue d+absE x*algebraMap QM31Exact AspisWideTower.WideExact (absQM31 y) := by
  obtain ⟨a,ha,hba,ea⟩ := first_canonical_push d.c0 x.c0 y hx.1 hy d.count.val hn hb.1
  obtain ⟨b,hbb,hbnd,eb⟩ := first_canonical_push d.c1 x.c1 y hx.2 hy d.count.val hn hb.2
  have hg : ¬d.count ≥ aspis_r1_cost_probe.fast_pairing.MAX_TERMS := by
    unfold aspis_r1_cost_probe.fast_pairing.MAX_TERMS
    change ¬(4096#usize).val ≤ d.count.val
    simpa only [UScalar.ofNatCore_val_eq] using (Nat.not_le_of_lt hn)
  have en : (Usize.wrapping_add d.count 1#usize).val = d.count.val+1 :=
    geometry_guard_increment_no_wrap d.count 4096#usize (by simpa only [UScalar.ofNatCore_val_eq] using hn)
  refine ⟨⟨a,b,Usize.wrapping_add d.count 1#usize⟩,?_,en,?_,?_⟩
  · simp [aspis_r1_cost_probe.fast_pairing.EbyKDot.push,hg,first_q_from_wide,
      first_checked_q y hy,Array.index_usize,ha,hbb,bind_lift,core.result.Result.Insts.CoreOpsTry.branch]
  · change FirstDotBound a (Usize.wrapping_add d.count 1#usize).val ∧
      FirstDotBound b (Usize.wrapping_add d.count 1#usize).val
    rw [en]
    exact ⟨hba,hbnd⟩
  · apply QuadraticAlgebra.ext <;> simp [firstEValue,absE,ea,eb]

theorem first_e_full (d : aspis_r1_cost_probe.fast_pairing.EbyKDot)
    (x : aspis_core.field.wide_exact.WideExact) (y : aspis_core.field.QM31)
    (hn : 4096 ≤ d.count.val) :
    aspis_r1_cost_probe.fast_pairing.EbyKDot.push d x y = Result.ok (.Err (),d) := by
  have hg : d.count ≥ aspis_r1_cost_probe.fast_pairing.MAX_TERMS := by
    unfold aspis_r1_cost_probe.fast_pairing.MAX_TERMS
    change (4096#usize).val ≤ d.count.val
    simpa only [UScalar.ofNatCore_val_eq] using hn
  simp only [aspis_r1_cost_probe.fast_pairing.EbyKDot.push,hg,ite_true]

/-- The emitted wide finish on every raw state, independently of count bounds. -/
theorem first_e_finish (d : aspis_r1_cost_probe.fast_pairing.EbyKDot) :
    ∃ x, aspis_r1_cost_probe.fast_pairing.EbyKDot.finish d = Result.ok x ∧
      CanonE x ∧ absE x = firstEValue d := by
  obtain ⟨a,ha,ca,ea⟩ := first_canonical_finish d.c0
  obtain ⟨b,hb,cb,eb⟩ := first_canonical_finish d.c1
  obtain ⟨x,hx,cx,ex⟩ := first_wide_from_q a b ca cb
  refine ⟨x,?_,cx,?_⟩
  · have ar (q : aspis_r1_cost_probe.fast_pairing.canonical.Q) (i : Usize) (hi : i.val < 4) :
        Array.index_usize q i = Result.ok (q.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
    simp only [aspis_r1_cost_probe.fast_pairing.EbyKDot.finish,ha,hb,
      aspis_r1_cost_probe.fast_pairing.canonical.Q.limbs,bind_ok,
      ar a 0#usize (by decide),ar a 1#usize (by decide),ar a 2#usize (by decide),ar a 3#usize (by decide),
      ar b 0#usize (by decide),ar b 1#usize (by decide),ar b 2#usize (by decide),ar b 3#usize (by decide),
      UScalar.ofNatCore_val_eq,hx,core.option.Option.unwrap,Result.ofOption]
  · rw [ea,eb] at ex
    exact ex

theorem first_e_value_eq_finish (d : aspis_r1_cost_probe.fast_pairing.EbyKDot) :
    aspis_r1_cost_probe.fast_pairing.EbyKDot.value d = aspis_r1_cost_probe.fast_pairing.EbyKDot.finish d := by
  simp only [aspis_r1_cost_probe.fast_pairing.EbyKDot.value,
    aspis_r1_cost_probe.fast_pairing.EbyKDot.finish,first_canonical_value_eq_finish]

#print axioms first_e_new
#print axioms first_e_push
#print axioms first_e_full
#print axioms first_e_finish
#print axioms first_e_value_eq_finish
end AspisRefine
