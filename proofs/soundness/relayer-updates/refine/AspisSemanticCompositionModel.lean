import AspisSemanticCompositionColumns
import AspisSemanticCompositionHorner
import AspisSemanticPoseidonSelector
import AspisSamplerCanonical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.SemSource.selAt R0P.g2High R0P.g2Low
  R0P.copyEvaluateWithSelectors R0P.poseidonScalarResidual R0P.SemSource.scalarLaneAt

/-- The two copy calls in their unchanged source order. -/
noncomputable def compositionCopySource (p : SemanticPublic)
    (a : Array aspis_core.field.QM31 16#usize) (h1 lambda chi : aspis_core.field.QM31)
    (s : Selectors) := do
  let v ← copy_variant p.variant
  aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors a h1 s lambda chi
    p.transition.live_snapshot.next_pair_index v

/-- Local tensor expression for the source's 29 ordered Horner coefficients.
The scalar and Poseidon expressions here are the existing model definitions. -/
def compositionModelValue (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : Selectors) (lambda chi theta h1 : QM31Exact) : QM31Exact :=
  let sel := R0P.copySelectorRow (absSelectors s)
  let pose := List.ofFn (fun g : Fin 4 =>
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k : Fin 4 => R0P.poseidonScalarResidual (semanticOpenings o)
        (highSum s 0 57) (fun j => absQM31 (arrayAt s.low j)) ⟨4*g.val+k.val,by omega⟩))
  let semantic := List.ofFn (fun g : Fin 24 =>
    R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k : Fin 4 => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o) sel (4*g.val+k.val)))
  (pose++semantic).foldr (fun x acc => theta*acc+x)
    (R0P.copyEvaluateWithSelectors (semanticOpenings o).z h1 (absSelectors s) lambda chi
      p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1

/-- Relayer v2 (stage 7): an accepted `composition_parts` has passed its own check
`fee_amount < VALUE_LIMIT = 2^30`. -/
theorem composition_parts_fee_bound (p : SemanticPublic)
    (claims : Array aspis_core.field.QM31 84#usize) (point : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta : aspis_core.field.QM31)
    (x : aspis_core.field.QM31 × (Array aspis_core.field.QM31 16#usize) ×
      (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31 × aspis_core.field.QM31 ×
      aspis_core.field.QM31)
    (h : composition_parts p claims point lambda chi theta=.ok (.Ok x)) :
    p.fee_amount.val < 2 ^ 30 := by
  have hv30 : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  unfold composition_parts at h
  obtain ⟨invalid,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases invalid with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false,hv30,bind_ok] at h
    by_contra hlt
    have hge : p.fee_amount ≥ 1073741824#u32 := by
      rw [show (2:Nat) ^ 30 = 1073741824 from rfl] at hlt
      change p.fee_amount.val ≥ 1073741824
      omega
    rw [if_pos hge] at h
    simp at h

/-- Accepted native composition consumer. Kernel facts concern precisely the
separately owned digest and copy evaluations; no composition identity is a premise. -/
theorem composition_parts_model_refines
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
    (out : aspis_core.field.QM31) (c1 : Array aspis_core.field.QM31 16#usize)
    (mask : Array aspis_core.field.QM31 10#usize) (g h1 active : aspis_core.field.QM31)
    (h : composition_parts p claims point lambda chi theta=.ok (.Ok (out,c1,mask,g,h1,active))) :
    ∃ o s,
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s ∧
      c1=o.z ∧ (∀ j, CanonQM31 (arrayAt o.z j)) ∧
      (∀ j, CanonQM31 (arrayAt o.succ_z j)) ∧ (∀ j, CanonQM31 (arrayAt o.xor12_z j)) ∧
      (∀ j, arrayAt o.z j=arrayAt claims ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
      (∀ j, arrayAt mask j=arrayAt claims ⟨16+j.val,by have := j.isLt; scalar_tac⟩) ∧
      g=arrayAt claims ⟨27,by scalar_tac⟩ ∧ h1=arrayAt claims ⟨26,by scalar_tac⟩ ∧
      CanonQM31 out ∧ CanonQM31 h1 ∧ CanonQM31 active ∧
      absQM31 active=R0P.copyActiveLiteral (absSelectors s) ∧
      absQM31 out=compositionModelValue p o s (absQM31 lambda) (absQM31 chi) (absQM31 theta) (absQM31 h1) := by
  have hfee := composition_parts_fee_bound p claims point lambda chi theta _ h
  obtain ⟨a,ha,ea⟩ := composition_openings0_read claims
  obtain ⟨b,hb,eb⟩ := composition_openings1_read claims
  obtain ⟨c,hc,ec⟩ := composition_openings2_read claims
  obtain ⟨m,hm,em⟩ := composition_mask_read claims
  have cca : ∀ j, CanonQM31 (arrayAt a j) := by intro j; rw [ea]; exact cc _
  have ccb : ∀ j, CanonQM31 (arrayAt b j) := by intro j; rw [eb]; exact cc _
  have ccc : ∀ j, CanonQM31 (arrayAt c j) := by intro j; rw [ec]; exact cc _
  let o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings := ⟨a,b,c⟩
  obtain ⟨s,hs,ch,cl,_,hr⟩ := point_selectors_model point cp
  obtain ⟨ps,hps,cps,cpl,eps,epl⟩ := poseidon_selectors_refines ContractClone s ch cl
  obtain ⟨po,hpo,cpo,epo⟩ := state_projected_poseidon_oracle_refines ContractMap o ps cca ccb ccc cpl cps
  obtain ⟨se,hse,cse,ese⟩ := semantic_packed_model_refines ContractMap ContractClone p o s point cp hs
    cca ccb ccc ca cw hfee (SemBFact_public_digest_packed o s cca ccb ccc ch cl)
  let h1v := arrayAt claims ⟨26,by scalar_tac⟩
  obtain ⟨copy,hcopy,ccopy,cactive,ecopy,eactive⟩ := SemBFact_evaluate_with_selectors a h1v s cca (cc _) ch cl
  obtain ⟨value,hvalue,cvalue,evalue⟩ := composition_horner_refines theta copy.residual se po ct ccopy cse cpo
  obtain ⟨prep,hprep,hvalue⟩ := Relation.bind_ok_inv _ _ _ hvalue
  obtain ⟨mid,hmid,hvalue⟩ := Relation.bind_ok_inv _ _ _ hvalue
  let v := match p.variant with
    | .PrivateTransfer => aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer
    | .Withdrawal => aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal
  have hv : copy_variant p.variant=.ok v := by cases hpv : p.variant <;> simp only [copy_variant,v,hpv]
  simp only [compositionCopySource,hv,bind_tc_eq,bind_ok] at hcopy
  have lse : Slice.len (Array.to_slice se)=24#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len,Array.to_slice,Slice.from_val,se.property]
    scalar_tac
  have lpo : Slice.len (Array.to_slice po)=4#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len,Array.to_slice,Slice.from_val,po.property]
    scalar_tac
  dsimp only [o] at hpo hse
  dsimp only [h1v] at hcopy
  unfold composition_parts at h
  obtain ⟨invalid,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases invalid with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    have hv30 : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
      unfold aspis_statement.spend.VALUE_LIMIT; rfl
    have hge : ¬ p.fee_amount ≥ 1073741824#u32 := by
      have hlt := hfee
      rw [show (2:Nat) ^ 30 = 1073741824 from rfl] at hlt
      change ¬ p.fee_amount.val ≥ 1073741824
      omega
    simp only [hv30,bind_ok,if_neg hge] at h
    obtain ⟨vfee,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    rcases vfee with ufee | efee
    swap
    · simp at h
    try dsimp only at h
    obtain ⟨valid,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases valid with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
    | Ok unit =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,uncurry,
        ha,hb,hc,hm,hs,hps,hpo,hse,selected_h1_column,selected_g_column,
        selected_claim_refines claims 0#usize 26#usize (by scalar_tac) (by scalar_tac),
        selected_claim_refines claims 0#usize 27#usize (by scalar_tac) (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,
        show (26#usize).val=26 from by scalar_tac,show (27#usize).val=27 from by scalar_tac,
        Nat.mul_zero,Nat.zero_add,hv,hcopy,hprep,lse,lpo,hmid,hvalue] at h
      have he : (value,a,m,arrayAt claims ⟨27,by scalar_tac⟩,h1v,copy.active)=(out,c1,mask,g,h1,active) :=
        core.result.Result.Ok.inj (Result.ok_injective h)
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨ev,ea1,em1,eg1,eh,ecp⟩
      subst out c1 mask g h1 active
      refine ⟨o,s,hs,rfl,cca,ccb,ccc,?_,em,rfl,rfl,cvalue,cc _,cactive,eactive,?_⟩
      · intro j
        simpa only [o,Nat.mul_zero,Nat.zero_add] using ea j
      · rw [evalue,List.map_append,← array_value_list po,← array_value_list se]
        have epose : (fun j => absQM31 (arrayAt po j)) =
            (fun g : Fin 4 => R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
              (fun k : Fin 4 => R0P.poseidonScalarResidual (semanticOpenings o)
                (highSum s 0 57) (fun j => absQM31 (arrayAt s.low j)) ⟨4*g.val+k.val,by omega⟩)) := by
          funext j
          rw [epo,eps,epl]
          rfl
        have esem : (fun j => absQM31 (arrayAt se j)) =
            (fun g : Fin 24 => R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
              (fun k => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o)
                (R0P.copySelectorRow (absSelectors s)) (4*g.val+k.val))) := by
          funext j
          rw [ese,hr]
        rw [epose,esem,ecopy]
        rfl

#print axioms composition_parts_fee_bound
#print axioms composition_parts_model_refines
end AspisRefine.Semantic
