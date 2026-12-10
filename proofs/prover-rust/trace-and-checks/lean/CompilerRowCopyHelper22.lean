import CompilerRowCopyAlgebra22
import I3CopyReadback
import I3Scalar
import ClientQM31InverseRefine
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The emitted `weight != 0` test on a canonical weight decides the model test. -/
theorem m31_ne_zero_decide (m : aspis_core.field.M31) (hm : CanonM31 m) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m aspis_core.field.M31.ZERO
      =ok (decide (absM31 m≠0)) := by
  have hz : absM31 m=0 ↔ m=0#u32 := by
    constructor
    · intro he
      have heq : m=aspis_core.field.M31.ZERO :=
        absM31_injective_on m aspis_core.field.M31.ZERO hm m31_zero_canon
          (by simpa only [absM31_zero] using he)
      simpa only [aspis_core.field.M31.ZERO] using heq
    · intro he
      subst m
      simp [absM31]
  have h0 : absM31 (0#u32)=0 := by simp [absM31]
  by_cases h : m=0#u32
  · have h' : absM31 m=0 := hz.mpr h
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,aspis_core.field.M31.ZERO,h,h',h0,lift,bind_tc_eq,bind_ok]
  · have h' : absM31 m≠0 := fun e => h (hz.mp e)
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,aspis_core.field.M31.ZERO,h,h',h0,lift,bind_tc_eq,bind_ok]

/-- One emitted total helper term: unconditionally canonical and equal to `(chi - v)⁻¹ * w`
(where `0⁻¹ = 0` in `QM31Exact`, matching `try_inv = none => QM31.ZERO`). -/
theorem copy_logup_helper_term_readback
    (chi endpoint : aspis_core.field.QM31) (weight : aspis_core.field.M31)
    (hc : CanonQM31 chi) (he : CanonQM31 endpoint) (hw : CanonM31 weight)
    (out : aspis_core.field.QM31)
    (success : aspis_statement.logup.copy_logup_helper_term_total chi endpoint weight=ok out) :
    CanonQM31 out ∧
    absQM31 out=(absQM31 chi-absQM31 endpoint)⁻¹*baseToQ (absM31 weight) := by
  unfold aspis_statement.logup.copy_logup_helper_term_total at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cq,eq⟩ := returned_total (qm31_sub_refines chi endpoint hc he) hq
  obtain ⟨o,ho,success⟩ := I1.bind_returns _ _ _ success
  by_cases hz : absQM31 q=0
  · rw [qm31_try_inv_abs_zero_none q cq hz] at ho
    have := Result.ok_injective ho
    subst this
    simp only at success
    have hout : aspis_core.field.QM31.ZERO = out := Result.ok_injective success
    subst hout
    refine ⟨qm31_zero_canon,?_⟩
    have hz' : absQM31 chi - absQM31 endpoint = 0 := by rw [← eq]; exact hz
    rw [absQM31_zero,hz',inv_zero,zero_mul]
  · obtain ⟨z,hz1,cz,ez⟩ := qm31_try_inv_refines q cq hz
    have := Result.ok_injective (hz1.symm.trans ho)
    subst this
    simp only at success
    obtain ⟨cm,em⟩ := returned_total (qm31_scalar z weight cz hw) success
    exact ⟨cm,by rw [em,ez,eq]⟩

/-- One slot step of the emitted total row function, with the continuation abstracted.
The emitted `copy_logup_helper_row_total` is this combinator applied four times. -/
def hStep (op : aspis_core.field.QM31 → aspis_core.field.QM31 → Result aspis_core.field.QM31)
    (weights : Array aspis_core.field.M31 2#usize) (values : Array aspis_core.field.QM31 2#usize)
    (j : Usize) (chi acc : aspis_core.field.QM31)
    (k : aspis_core.field.QM31 → Result aspis_core.field.QM31) :
    Result aspis_core.field.QM31 := do
  let m ← Array.index_usize weights j
  let b ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m
      aspis_core.field.M31.ZERO
  let v ←
    if b then
      do
      let q ← Array.index_usize values j
      let q1 ← aspis_statement.logup.copy_logup_helper_term_total chi q m
      op acc q1
    else ok acc
  k v

/-- Final slot step of `copy_logup_helper_row_total` (no continuation bind). -/
def hStepLast (op : aspis_core.field.QM31 → aspis_core.field.QM31 → Result aspis_core.field.QM31)
    (weights : Array aspis_core.field.M31 2#usize) (values : Array aspis_core.field.QM31 2#usize)
    (j : Usize) (chi acc : aspis_core.field.QM31) :
    Result aspis_core.field.QM31 := do
  let m ← Array.index_usize weights j
  let b ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m
      aspis_core.field.M31.ZERO
  if b then
    let q ← Array.index_usize values j
    let q1 ← aspis_statement.logup.copy_logup_helper_term_total chi q m
    op acc q1
  else ok acc

theorem copy_logup_helper_row_eq (row : aspis_statement.logup.CopyLogUpRow)
    (chi : aspis_core.field.QM31) :
    aspis_statement.logup.copy_logup_helper_row_total row chi=
      hStep aspis_core.field.QM31.add row.producer_weights row.producer_values 0#usize chi
        aspis_core.field.QM31.ZERO (fun a =>
      hStep aspis_core.field.QM31.add row.producer_weights row.producer_values 1#usize chi a (fun a =>
      hStep aspis_core.field.QM31.sub row.consumer_weights row.consumer_values 0#usize chi a (fun a =>
      hStepLast aspis_core.field.QM31.sub row.consumer_weights row.consumer_values 1#usize chi a))) := by
  rfl

theorem baseToQ_ne_zero_iff (w : M31Exact) : baseToQ w≠0 ↔ w≠0 := by
  constructor
  · intro h hw; apply h; rw [hw]; exact map_zero _
  · intro h hq; apply h; exact baseToQ.injective (by rw [hq]; exact (map_zero baseToQ).symm)

theorem hStep_spec
    (op : aspis_core.field.QM31 → aspis_core.field.QM31 → Result aspis_core.field.QM31) (σ : QM31Exact)
    (hop : ∀ x y, CanonQM31 x → CanonQM31 y → ∃ z, op x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+σ*absQM31 y)
    (weights : Array aspis_core.field.M31 2#usize) (values : Array aspis_core.field.QM31 2#usize)
    (j : Usize) (chi acc : aspis_core.field.QM31)
    (k : aspis_core.field.QM31 → Result aspis_core.field.QM31)
    (out : aspis_core.field.QM31)
    (hw : ∀ y ∈ weights.val, CanonM31 y) (hv : ∀ y ∈ values.val, CanonQM31 y)
    (hc : CanonQM31 chi) (ha : CanonQM31 acc)
    (success : hStep op weights values j chi acc k=ok out) :
    ∃ acc', CanonQM31 acc' ∧
      absQM31 acc'=absQM31 acc+σ*copyHelperTerm (absQM31 chi) (absQM31 values[j.val]!)
        (baseToQ (absM31 weights[j.val]!)) ∧
      k acc'=ok out := by
  unfold hStep at success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  have em := I2.index_read weights j m hm
  have cm := I1.array_index_preserves CanonM31 weights hw j m hm
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  have hb' := m31_ne_zero_decide m cm
  have hbb : b=decide (absM31 m≠0) := Result.ok_injective (hb.symm.trans hb')
  subst hbb
  by_cases hz : absM31 m=0
  · simp only [hz,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok] at success
    refine ⟨acc,ha,?_,success⟩
    rw [← em,hz]
    simp [copyHelperTerm]
  · simp only [hz,ne_eq,not_false_eq_true,decide_true,↓reduceIte] at success
    obtain ⟨v,hv_step,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨q,hq,hv_step⟩ := I1.bind_returns _ _ _ hv_step
    have eq := I2.index_read values j q hq
    have cq := I1.array_index_preserves CanonQM31 values hv j q hq
    obtain ⟨t,ht,hv_step⟩ := I1.bind_returns _ _ _ hv_step
    obtain ⟨ct,et⟩ := copy_logup_helper_term_readback chi q m hc cq cm t ht
    obtain ⟨cv',ev'⟩ := returned_total (hop acc t ha ct) hv_step
    refine ⟨v,cv',?_,success⟩
    rw [ev',et,← em,← eq]
    have hq0 : baseToQ (absM31 m)≠0 := (baseToQ_ne_zero_iff _).mpr hz
    simp only [copyHelperTerm,hq0,↓reduceIte]
    ring

theorem hStepLast_spec
    (op : aspis_core.field.QM31 → aspis_core.field.QM31 → Result aspis_core.field.QM31) (σ : QM31Exact)
    (hop : ∀ x y, CanonQM31 x → CanonQM31 y → ∃ z, op x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+σ*absQM31 y)
    (weights : Array aspis_core.field.M31 2#usize) (values : Array aspis_core.field.QM31 2#usize)
    (j : Usize) (chi acc out : aspis_core.field.QM31)
    (hw : ∀ y ∈ weights.val, CanonM31 y) (hv : ∀ y ∈ values.val, CanonQM31 y)
    (hc : CanonQM31 chi) (ha : CanonQM31 acc)
    (success : hStepLast op weights values j chi acc=ok out) :
    CanonQM31 out ∧
      absQM31 out=absQM31 acc+σ*copyHelperTerm (absQM31 chi) (absQM31 values[j.val]!)
        (baseToQ (absM31 weights[j.val]!)) := by
  unfold hStepLast at success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  have em := I2.index_read weights j m hm
  have cm := I1.array_index_preserves CanonM31 weights hw j m hm
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  have hb' := m31_ne_zero_decide m cm
  have hbb : b=decide (absM31 m≠0) := Result.ok_injective (hb.symm.trans hb')
  subst hbb
  by_cases hz : absM31 m=0
  · simp only [hz,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte] at success
    have hout : acc = out := Result.ok_injective success
    subst hout
    refine ⟨ha,?_⟩
    rw [← em,hz]
    simp [copyHelperTerm]
  · simp only [hz,ne_eq,not_false_eq_true,decide_true,↓reduceIte] at success
    obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
    have eq := I2.index_read values j q hq
    have cq := I1.array_index_preserves CanonQM31 values hv j q hq
    obtain ⟨t,ht,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨ct,et⟩ := copy_logup_helper_term_readback chi q m hc cq cm t ht
    obtain ⟨cv',ev'⟩ := returned_total (hop acc t ha ct) success
    refine ⟨cv',?_⟩
    rw [ev',et,← em,← eq]
    have hq0 : baseToQ (absM31 m)≠0 := (baseToQ_ne_zero_iff _).mpr hz
    simp only [copyHelperTerm,hq0,↓reduceIte]
    ring

theorem qm31_add_op (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.add x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+(1 : QM31Exact)*absQM31 y := by
  obtain ⟨z,hz,cz,ez⟩ := qm31_add_refines x y hx hy
  exact ⟨z,hz,cz,by rw [ez,one_mul]⟩

theorem qm31_sub_op (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.sub x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+(-1 : QM31Exact)*absQM31 y := by
  obtain ⟨z,hz,cz,ez⟩ := qm31_sub_refines x y hx hy
  exact ⟨z,hz,cz,by rw [ez]; ring⟩

/-- One emitted total helper row: canonical and equal to `copyHelperRow` of the row's four slots
(with `0⁻¹ = 0` at poles). -/
theorem copy_logup_helper_row_readback (row : aspis_statement.logup.CopyLogUpRow)
    (chi out : aspis_core.field.QM31)
    (hpv : ∀ y ∈ row.producer_values.val, CanonQM31 y) (hcv : ∀ y ∈ row.consumer_values.val, CanonQM31 y)
    (hpw : ∀ y ∈ row.producer_weights.val, CanonM31 y) (hcw : ∀ y ∈ row.consumer_weights.val, CanonM31 y)
    (hc : CanonQM31 chi)
    (success : aspis_statement.logup.copy_logup_helper_row_total row chi=ok out) :
    CanonQM31 out ∧
    absQM31 out=copyHelperRow (absQM31 chi) (absQM31 row.producer_values[0]!) (absQM31 row.producer_values[1]!)
      (absQM31 row.consumer_values[0]!) (absQM31 row.consumer_values[1]!)
      (baseToQ (absM31 row.producer_weights[0]!)) (baseToQ (absM31 row.producer_weights[1]!))
      (baseToQ (absM31 row.consumer_weights[0]!)) (baseToQ (absM31 row.consumer_weights[1]!)) := by
  rw [copy_logup_helper_row_eq] at success
  obtain ⟨a1,c1,e1,s1⟩ := hStep_spec _ 1 qm31_add_op _ _ _ _ _ _ _ hpw hpv hc qm31_zero_canon success
  obtain ⟨a2,c2,e2,s2⟩ := hStep_spec _ 1 qm31_add_op _ _ _ _ _ _ _ hpw hpv hc c1 s1
  obtain ⟨a3,c3,e3,s3⟩ := hStep_spec _ (-1) qm31_sub_op _ _ _ _ _ _ _ hcw hcv hc c2 s2
  obtain ⟨c4,e4⟩ := hStepLast_spec _ (-1) qm31_sub_op _ _ _ _ _ _ hcw hcv hc c3 s3
  refine ⟨c4,?_⟩
  rw [e4,e3,e2,e1,absQM31_zero]
  simp only [copyHelperRow,show (0#usize).val=0 from rfl,show (1#usize).val=1 from rfl]
  ring

/-- Row constraint of the muted copy lane holds unconditionally for a built total helper row. -/
theorem copy_row_residual_zero (row : aspis_statement.logup.CopyLogUpRow)
    (chi out : aspis_core.field.QM31)
    (hpv : ∀ y ∈ row.producer_values.val, CanonQM31 y) (hcv : ∀ y ∈ row.consumer_values.val, CanonQM31 y)
    (hpw : ∀ y ∈ row.producer_weights.val, CanonM31 y) (hcw : ∀ y ∈ row.consumer_weights.val, CanonM31 y)
    (hc : CanonQM31 chi)
    (success : aspis_statement.logup.copy_logup_helper_row_total row chi=ok out) :
    copyResidualFormula (absQM31 chi) (absQM31 out) (absQM31 row.producer_values[0]!) (absQM31 row.producer_values[1]!)
      (absQM31 row.consumer_values[0]!) (absQM31 row.consumer_values[1]!)
      (baseToQ (absM31 row.producer_weights[0]!)) (baseToQ (absM31 row.producer_weights[1]!))
      (baseToQ (absM31 row.consumer_weights[0]!)) (baseToQ (absM31 row.consumer_weights[1]!))=0 := by
  obtain ⟨_,e⟩ := copy_logup_helper_row_readback row chi out hpv hcv hpw hcw hc success
  rw [e]
  exact copyResidualFormula_zero_of_helperRow_total _ _ _ _ _ _ _ _ _

#print axioms copy_logup_helper_row_readback
#print axioms copy_row_residual_zero
#print axioms baseToQ_ne_zero_iff
#print axioms hStep_spec
#print axioms m31_ne_zero_decide
#print axioms copy_logup_helper_term_readback
#print axioms copy_logup_helper_row_eq
end I3
