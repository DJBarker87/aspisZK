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

/-- One emitted helper term, when it returns `Ok`: the denominator is nonzero and the term is
`w / (chi - v)`. -/
theorem copy_logup_helper_term_readback
    (chi endpoint : aspis_core.field.QM31) (weight : aspis_core.field.M31) (row : Usize)
    (side : aspis_statement.logup.LogUpSide)
    (hc : CanonQM31 chi) (he : CanonQM31 endpoint) (hw : CanonM31 weight)
    (out : aspis_core.field.QM31)
    (success : aspis_statement.logup.copy_logup_helper_term chi endpoint weight row side=ok (.Ok out)) :
    CanonQM31 out ∧ absQM31 chi-absQM31 endpoint≠0 ∧
    absQM31 out=(absQM31 chi-absQM31 endpoint)⁻¹*baseToQ (absM31 weight) := by
  unfold aspis_statement.logup.copy_logup_helper_term at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨cq,eq⟩ := returned_total (qm31_sub_refines chi endpoint hc he) hq
  obtain ⟨o,ho,success⟩ := I1.bind_returns _ _ _ success
  by_cases hz : absQM31 q=0
  · rw [qm31_try_inv_abs_zero_none q cq hz] at ho
    have := Result.ok_injective ho
    subst this
    simp at success
  · obtain ⟨z,hz1,cz,ez⟩ := qm31_try_inv_refines q cq hz
    have := Result.ok_injective (hz1.symm.trans ho)
    subst this
    simp only at success
    obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨cm,em⟩ := returned_total (qm31_scalar z weight cz hw) hm
    have hout : m=out := by
      have := Result.ok_injective success
      cases this
      rfl
    subst hout
    refine ⟨cm,?_,?_⟩
    · rw [← eq]; exact hz
    · rw [em,ez,eq]


/-- One slot step of the emitted row function, with the continuation abstracted.  The emitted
`copy_logup_helper_row` is this combinator applied four times (see `copy_logup_helper_row_eq`). -/
def hStep (op : aspis_core.field.QM31 → aspis_core.field.QM31 → Result aspis_core.field.QM31)
    (weights : Array aspis_core.field.M31 2#usize) (values : Array aspis_core.field.QM31 2#usize)
    (j : Usize) (chi : aspis_core.field.QM31) (i : Usize) (side : aspis_statement.logup.LogUpSide)
    (acc : aspis_core.field.QM31)
    (k : aspis_core.field.QM31 → Result (core.result.Result aspis_core.field.QM31 aspis_statement.logup.LogUpError)) :
    Result (core.result.Result aspis_core.field.QM31 aspis_statement.logup.LogUpError) := do
  let m ← Array.index_usize weights j
  let b ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m
      aspis_core.field.M31.ZERO
  if b then
    let q ← Array.index_usize values j
    let r ← aspis_statement.logup.copy_logup_helper_term chi q m i side
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← op acc val
      k v
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) residual
  else k acc

theorem copy_logup_helper_row_eq (row : aspis_statement.logup.CopyLogUpRow) (i : Usize)
    (chi : aspis_core.field.QM31) :
    aspis_statement.logup.copy_logup_helper_row row i chi=
      hStep aspis_core.field.QM31.add row.producer_weights row.producer_values 0#usize chi i
        aspis_statement.logup.LogUpSide.Producer aspis_core.field.QM31.ZERO (fun a =>
      hStep aspis_core.field.QM31.add row.producer_weights row.producer_values 1#usize chi i
        aspis_statement.logup.LogUpSide.Producer a (fun a =>
      hStep aspis_core.field.QM31.sub row.consumer_weights row.consumer_values 0#usize chi i
        aspis_statement.logup.LogUpSide.Consumer a (fun a =>
      hStep aspis_core.field.QM31.sub row.consumer_weights row.consumer_values 1#usize chi i
        aspis_statement.logup.LogUpSide.Consumer a (fun a =>
        ok (core.result.Result.Ok a))))) := by
  rfl


theorem baseToQ_ne_zero_iff (w : M31Exact) : baseToQ w≠0 ↔ w≠0 := by
  constructor
  · intro h hw; apply h; rw [hw]; exact map_zero _
  · intro h hq; apply h; exact baseToQ.injective (by rw [hq]; exact (map_zero baseToQ).symm)

theorem hStep_spec
    (op : aspis_core.field.QM31 → aspis_core.field.QM31 → Result aspis_core.field.QM31) (σ : QM31Exact)
    (hop : ∀ x y, CanonQM31 x → CanonQM31 y → ∃ z, op x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+σ*absQM31 y)
    (weights : Array aspis_core.field.M31 2#usize) (values : Array aspis_core.field.QM31 2#usize)
    (j : Usize) (chi : aspis_core.field.QM31) (i : Usize) (side : aspis_statement.logup.LogUpSide)
    (acc : aspis_core.field.QM31)
    (k : aspis_core.field.QM31 → Result (core.result.Result aspis_core.field.QM31 aspis_statement.logup.LogUpError))
    (out : aspis_core.field.QM31)
    (hw : ∀ y ∈ weights.val, CanonM31 y) (hv : ∀ y ∈ values.val, CanonQM31 y)
    (hc : CanonQM31 chi) (ha : CanonQM31 acc)
    (success : hStep op weights values j chi i side acc k=ok (.Ok out)) :
    ∃ acc', CanonQM31 acc' ∧
      absQM31 acc'=absQM31 acc+σ*copyHelperTerm (absQM31 chi) (absQM31 values[j.val]!)
        (baseToQ (absM31 weights[j.val]!)) ∧
      (absM31 weights[j.val]!≠0 → absQM31 chi-absQM31 values[j.val]!≠0) ∧
      k acc'=ok (.Ok out) := by
  unfold hStep at success
  obtain ⟨m,hm,success⟩ := I1.bind_returns _ _ _ success
  have em := I2.index_read weights j m hm
  have cm := I1.array_index_preserves CanonM31 weights hw j m hm
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  have hb' := m31_ne_zero_decide m cm
  have hbb : b=decide (absM31 m≠0) := Result.ok_injective (hb.symm.trans hb')
  subst hbb
  by_cases hz : absM31 m=0
  · simp only [hz,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte] at success
    refine ⟨acc,ha,?_,?_,success⟩
    · rw [← em,hz]
      simp [copyHelperTerm]
    · intro hne
      rw [← em] at hne
      exact absurd hz hne
  · simp only [hz,ne_eq,not_false_eq_true,decide_true,↓reduceIte] at success
    obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
    have eq := I2.index_read values j q hq
    have cq := I1.array_index_preserves CanonQM31 values hv j q hq
    obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨cf,hcf,success⟩ := I1.bind_returns _ _ _ success
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
    | Ok t =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      subst hcf
      simp only at success
      obtain ⟨v,hv',success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨ct,hne,et⟩ := copy_logup_helper_term_readback chi q m i side hc cq cm t hr
      obtain ⟨cv',ev'⟩ := returned_total (hop acc t ha ct) hv'
      refine ⟨v,cv',?_,?_,success⟩
      · rw [ev',et,← em,← eq]
        have hq0 : baseToQ (absM31 m)≠0 := (baseToQ_ne_zero_iff _).mpr hz
        simp only [copyHelperTerm,hq0,↓reduceIte]
        ring
      · intro _
        rw [← eq]; exact hne


theorem qm31_add_op (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.add x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+(1 : QM31Exact)*absQM31 y := by
  obtain ⟨z,hz,cz,ez⟩ := qm31_add_refines x y hx hy
  exact ⟨z,hz,cz,by rw [ez,one_mul]⟩

theorem qm31_sub_op (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.sub x y=ok z ∧ CanonQM31 z ∧ absQM31 z=absQM31 x+(-1 : QM31Exact)*absQM31 y := by
  obtain ⟨z,hz,cz,ez⟩ := qm31_sub_refines x y hx hy
  exact ⟨z,hz,cz,by rw [ez]; ring⟩

/-- One emitted helper row that returns `Ok`: the helper is the model helper of the row's four
slots, every nonzero-weight slot has a nonzero denominator. -/
theorem copy_logup_helper_row_readback (row : aspis_statement.logup.CopyLogUpRow) (i : Usize)
    (chi out : aspis_core.field.QM31)
    (hpv : ∀ y ∈ row.producer_values.val, CanonQM31 y) (hcv : ∀ y ∈ row.consumer_values.val, CanonQM31 y)
    (hpw : ∀ y ∈ row.producer_weights.val, CanonM31 y) (hcw : ∀ y ∈ row.consumer_weights.val, CanonM31 y)
    (hc : CanonQM31 chi)
    (success : aspis_statement.logup.copy_logup_helper_row row i chi=ok (.Ok out)) :
    CanonQM31 out ∧
    (absM31 row.producer_weights[0]!≠0 → absQM31 chi-absQM31 row.producer_values[0]!≠0) ∧
    (absM31 row.producer_weights[1]!≠0 → absQM31 chi-absQM31 row.producer_values[1]!≠0) ∧
    (absM31 row.consumer_weights[0]!≠0 → absQM31 chi-absQM31 row.consumer_values[0]!≠0) ∧
    (absM31 row.consumer_weights[1]!≠0 → absQM31 chi-absQM31 row.consumer_values[1]!≠0) ∧
    absQM31 out=copyHelperRow (absQM31 chi) (absQM31 row.producer_values[0]!) (absQM31 row.producer_values[1]!)
      (absQM31 row.consumer_values[0]!) (absQM31 row.consumer_values[1]!)
      (baseToQ (absM31 row.producer_weights[0]!)) (baseToQ (absM31 row.producer_weights[1]!))
      (baseToQ (absM31 row.consumer_weights[0]!)) (baseToQ (absM31 row.consumer_weights[1]!)) := by
  rw [copy_logup_helper_row_eq] at success
  obtain ⟨a1,c1,e1,d1,s1⟩ := hStep_spec _ 1 qm31_add_op _ _ _ _ _ _ _ _ _ hpw hpv hc qm31_zero_canon success
  obtain ⟨a2,c2,e2,d2,s2⟩ := hStep_spec _ 1 qm31_add_op _ _ _ _ _ _ _ _ _ hpw hpv hc c1 s1
  obtain ⟨a3,c3,e3,d3,s3⟩ := hStep_spec _ (-1) qm31_sub_op _ _ _ _ _ _ _ _ _ hcw hcv hc c2 s2
  obtain ⟨a4,c4,e4,d4,s4⟩ := hStep_spec _ (-1) qm31_sub_op _ _ _ _ _ _ _ _ _ hcw hcv hc c3 s3
  have hout : a4=out := Result.ok_injective (by simpa using s4)
  subst hout
  refine ⟨c4,d1,d2,d3,d4,?_⟩
  rw [e4,e3,e2,e1,absQM31_zero]
  simp only [copyHelperRow,show (0#usize).val=0 from rfl,show (1#usize).val=1 from rfl]
  ring

/-- Row constraint of the copy lane holds for a successfully built helper row. -/
theorem copy_row_residual_zero (row : aspis_statement.logup.CopyLogUpRow) (i : Usize)
    (chi out : aspis_core.field.QM31)
    (hpv : ∀ y ∈ row.producer_values.val, CanonQM31 y) (hcv : ∀ y ∈ row.consumer_values.val, CanonQM31 y)
    (hpw : ∀ y ∈ row.producer_weights.val, CanonM31 y) (hcw : ∀ y ∈ row.consumer_weights.val, CanonM31 y)
    (hc : CanonQM31 chi)
    (success : aspis_statement.logup.copy_logup_helper_row row i chi=ok (.Ok out)) :
    copyResidualFormula (absQM31 chi) (absQM31 out) (absQM31 row.producer_values[0]!) (absQM31 row.producer_values[1]!)
      (absQM31 row.consumer_values[0]!) (absQM31 row.consumer_values[1]!)
      (baseToQ (absM31 row.producer_weights[0]!)) (baseToQ (absM31 row.producer_weights[1]!))
      (baseToQ (absM31 row.consumer_weights[0]!)) (baseToQ (absM31 row.consumer_weights[1]!))=0 := by
  obtain ⟨_,d0,d1,d2,d3,e⟩ := copy_logup_helper_row_readback row i chi out hpv hcv hpw hcw hc success
  rw [e]
  exact copyResidualFormula_zero_of_helperRow _ _ _ _ _ _ _ _ _
    (fun h => d0 ((baseToQ_ne_zero_iff _).mp h |> fun h' => h') |> fun x => x)
    (fun h => d1 ((baseToQ_ne_zero_iff _).mp h)) (fun h => d2 ((baseToQ_ne_zero_iff _).mp h))
    (fun h => d3 ((baseToQ_ne_zero_iff _).mp h))

#print axioms copy_logup_helper_row_readback
#print axioms copy_row_residual_zero
#print axioms baseToQ_ne_zero_iff
#print axioms hStep_spec
#print axioms m31_ne_zero_decide
#print axioms copy_logup_helper_term_readback
#print axioms copy_logup_helper_row_eq
end I3
