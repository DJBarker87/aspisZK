import I3PathModel
import I3ArrayIndexPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem path_step_polynomial (platform : I1.PlatformWord64)
    (selector bit : aspis_core.field.QM31) (z succ : SixteenQ)
    (csel : CanonQM31 selector) (cbit : CanonQM31 bit)
    (cz : ∀ q ∈ z.val, CanonQM31 q) (cs : ∀ q ∈ succ.val, CanonQM31 q)
    (s b : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector=s.eval x) (eb : absQM31 bit=b.eval x)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 z[j]!)
    (et : ∀ j, j < 16 → (ps j).eval x=absQM31 succ[j]!)
    (it it1 : core.ops.range.Range Usize) (lane : Usize) (hl : lane.val < 8)
    (before out : Array aspis_core.field.QM31 17#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (ep : ∀ j, j < 17 → (pathPrefixPolynomial s b p ps lane.val j).eval x=absQM31 before[j]!)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize it=ok (some lane,it1))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body selector z succ bit it before=
      ok (.cont (it1,out))) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 17 →
      (pathPrefixPolynomial s b p ps (lane.val+1) j).eval x=absQM31 out[j]! := by
  have e1 : (Usize.wrapping_add 1#usize lane).val=1+lane.val := by
    simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform 1#usize lane (by simp; omega)
  have e8 : (Usize.wrapping_add 8#usize lane).val=8+lane.val := by
    simpa only [show (8#usize).val=8 from rfl] using I2.wrap_add_small platform 8#usize lane (by simp; omega)
  have e9 : Usize.wrapping_add 1#usize 8#usize=9#usize := by
    apply UScalar.eq_of_val_eq
    simpa using I2.wrap_add_small platform 1#usize 8#usize (by simp)
  have e9l : (Usize.wrapping_add 9#usize lane).val=9+lane.val := by
    simpa only [show (9#usize).val=9 from rfl] using I2.wrap_add_small platform 9#usize lane (by simp; omega)
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body at success
  simp only [hn,aspis_statement.poseidon2.RATE,aspis_statement.poseidon2.DIGEST_ELEMS,lift,bind_ok,e9] at success
  obtain ⟨current,hcurrent,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨empty,hempty,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨leftWeight,hleftWeight,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨left,hleft,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨leftDiff,hleftDiff,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨leftValue,hleftValue,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hmiddle,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨rightWeight,hrightWeight,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨right,hright,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨rightDiff,hrightDiff,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨rightValue,hrightValue,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨last,hlast,success⟩ := I1.bind_returns _ _ _ success
  have hout : last=out := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok_injective success))
  obtain ⟨ccur,ecur⟩ := array_index_polynomial z cz p x ez _ (by rw [e1]; change 1+lane.val < 16; omega) current hcurrent
  rw [e1] at ecur
  obtain ⟨cempty,eempty⟩ := qm31_sub_polynomial aspis_core.field.QM31.ONE bit empty qm31_one_canon cbit 1 b x
    (by simp [absQM31_one]) eb hempty
  obtain ⟨clw,elw⟩ := qm31_mul_polynomial selector empty leftWeight csel cempty s (1-b) x es eempty hleftWeight
  obtain ⟨cl,el⟩ := array_index_polynomial succ cs ps x et lane (by change lane.val < 16; omega) left hleft
  obtain ⟨cld,eld⟩ := qm31_sub_polynomial left current leftDiff cl ccur (ps lane.val) (p (1+lane.val)) x el ecur hleftDiff
  obtain ⟨clv,elv⟩ := qm31_mul_polynomial leftWeight leftDiff leftValue clw cld (s*(1-b)) (ps lane.val-p (1+lane.val)) x elw eld hleftValue
  obtain ⟨cm,em⟩ := array_update_polynomial before middle _ (by rw [e1]; change 1+lane.val < 17; omega) leftValue cb clv
    (pathPrefixPolynomial s b p ps lane.val) (pathLeftPolynomial s b p ps lane.val) x ep elv.symm hmiddle
  obtain ⟨crw,erw⟩ := qm31_mul_polynomial selector bit rightWeight csel cbit s b x es eb hrightWeight
  obtain ⟨cr,er⟩ := array_index_polynomial succ cs ps x et _ (by rw [e8]; change 8+lane.val < 16; omega) right hright
  rw [e8] at er
  obtain ⟨crd,erd⟩ := qm31_sub_polynomial right current rightDiff cr ccur (ps (8+lane.val)) (p (1+lane.val)) x er ecur hrightDiff
  obtain ⟨crv,erv⟩ := qm31_mul_polynomial rightWeight rightDiff rightValue crw crd (s*b) (ps (8+lane.val)-p (1+lane.val)) x erw erd hrightValue
  obtain ⟨co,eo⟩ := array_update_polynomial middle last _ (by rw [e9l]; change 9+lane.val < 17; omega) rightValue cm crv
    (updatePolynomial (pathPrefixPolynomial s b p ps lane.val) (Usize.wrapping_add 1#usize lane).val (pathLeftPolynomial s b p ps lane.val))
    (pathRightPolynomial s b p ps lane.val) x em erv.symm hlast
  rw [e1,e9l] at eo
  rw [←hout]
  exact ⟨co,fun j hj => by rw [pathPrefixPolynomial_succ]; exact eo j hj⟩

#print axioms path_step_polynomial
end I3
