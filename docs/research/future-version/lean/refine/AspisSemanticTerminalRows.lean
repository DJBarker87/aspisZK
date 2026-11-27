import AspisSemanticCompositionRows
import AspisSemanticEqualityValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] compositionModelValue R0P.SemSource.eqValue

/-- Accepted terminal_parts consumer, including the equality weight and both
h1 mask terms. All arithmetic success and canonicality are proved here. -/
theorem terminal_parts_rows_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic) (claims : Array aspis_core.field.QM31 84#usize)
    (point : Array aspis_core.field.QM31 10#usize) (lambda chi theta : aspis_core.field.QM31)
    (cc : ∀ j, CanonQM31 (arrayAt claims j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (ct : CanonQM31 theta) (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (zc : Array aspis_core.field.QM31 10#usize) (mu : aspis_core.field.QM31)
    (czc : ∀ j, CanonQM31 (arrayAt zc j)) (cmu : CanonQM31 mu)
    (out : aspis_core.field.QM31) (c1 : Array aspis_core.field.QM31 16#usize)
    (mask : Array aspis_core.field.QM31 10#usize) (g : aspis_core.field.QM31)
    (h : terminal_parts p claims point lambda chi theta zc mu=.ok (.Ok (out,c1,mask,g))) :
    ∃ o s,
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s ∧
      c1=o.z ∧ (∀ j, CanonQM31 (arrayAt o.z j)) ∧
      (∀ j, CanonQM31 (arrayAt o.succ_z j)) ∧ (∀ j, CanonQM31 (arrayAt o.xor12_z j)) ∧
      (∀ j, arrayAt o.z j=arrayAt claims ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt o.succ_z j=arrayAt claims ⟨28+j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt o.xor12_z j=arrayAt claims ⟨56+j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt mask j=arrayAt claims ⟨16+j.val,by have := j.isLt; scalar_tac⟩) ∧
      g=arrayAt claims ⟨27,by scalar_tac⟩ ∧ CanonQM31 out ∧
      absQM31 out=
        R0P.SemSource.eqValue (fun j => absQM31 (arrayAt zc j)) (fun j => absQM31 (arrayAt point j)) *
          compositionModelValue p o s (absQM31 lambda) (absQM31 chi) (absQM31 theta)
            (absQM31 (arrayAt claims ⟨26,by scalar_tac⟩)) +
        absQM31 mu * absQM31 (arrayAt claims ⟨26,by scalar_tac⟩) +
        absQM31 mu * absQM31 mu *
          ((1-R0P.copyActiveLiteral (absSelectors s))*absQM31 (arrayAt claims ⟨26,by scalar_tac⟩)) := by
  unfold terminal_parts at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  | Ok result =>
    rcases result with ⟨comp,a,m,gv,h1,active⟩
    obtain ⟨o,s,hs,ea,ca1,ca2,ca3,eo,eu,ev,em,eg,eh1,ccomp,ch1,cactive,eactive,ecomp⟩ :=
      composition_parts_rows_refines ContractMap ContractClone p claims point lambda chi theta cc cp ct ca cw
        SemBFact_public_digest_packed SemBFact_evaluate_with_selectors comp a m gv h1 active hr
    obtain ⟨eq,heq,ceq,eeq⟩ := equality_value_refines zc point czc cp
    obtain ⟨q1,h1q,c1q,e1q⟩ := qm31_mul_refines eq comp ceq ccomp
    obtain ⟨q2,h2q,c2q,e2q⟩ := qm31_mul_refines mu h1 cmu ch1
    obtain ⟨q3,h3q,c3q,e3q⟩ := qm31_add_refines q1 q2 c1q c2q
    obtain ⟨q4,h4q,c4q,e4q⟩ := qm31_mul_refines mu mu cmu cmu
    obtain ⟨q5,h5q,c5q,e5q⟩ := qm31_sub_refines aspis_core.field.QM31.ONE active qm31_one_canon cactive
    obtain ⟨q6,h6q,c6q,e6q⟩ := qm31_mul_refines q5 h1 c5q ch1
    obtain ⟨q7,h7q,c7q,e7q⟩ := qm31_mul_refines q4 q6 c4q c6q
    obtain ⟨original,ho,co,eo1⟩ := qm31_add_refines q3 q7 c3q c7q
    simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,uncurry,
      heq,h1q,h2q,h3q,h4q,h5q,h6q,h7q,ho] at h
    have e : (original,a,m,gv)=(out,c1,mask,g) := core.result.Result.Ok.inj (Result.ok_injective h)
    cases e
    refine ⟨o,s,hs,ea,ca1,ca2,ca3,eo,eu,ev,em,eg,co,?_⟩
    rw [eo1,e3q,e7q,e1q,e2q,e4q,e6q,e5q,eeq,ecomp,eactive,eh1,absQM31_one]

#print axioms terminal_parts_rows_refines
end AspisRefine.Semantic
