import AspisHonestTerminalW7
import AspisRelayerFeeValidation

/-! Totality of the emitted terminal arithmetic conditional on the four public checks.
These checks are not consequences of field canonicity or of a model-public name.
The public/source identification remains an independent obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.TerminalW10
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic

/-- The exact four guards at the head of composition_parts. -/
structure PublicChecks (p : SemanticPublic) : Prop where
  amount : invalid_withdrawal_amount p.withdrawal_amount = .ok false
  feeBound : p.fee_amount.val < 2 ^ 30
  fee : aspis_statement.pool_v1.payment_relation.validate_fee p.fee_amount p.fee_payout_token_account = .ok (.Ok ())
  transition : validate_transition p = .ok (.Ok ())

theorem composition_total
    (p : SemanticPublic) (pc : TerminalW7.PubCanon p) (checks : PublicChecks p)
    (claims : Array aspis_core.field.QM31 84#usize) (point : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta : aspis_core.field.QM31)
    (cc : ∀ j, CanonQM31 (arrayAt claims j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (clam : CanonQM31 lambda) (cchi : CanonQM31 chi) (ct : CanonQM31 theta) :
    ∃ out a m g h1 active,
      composition_parts p claims point lambda chi theta = .ok (.Ok (out,a,m,g,h1,active)) ∧
      CanonQM31 out ∧ CanonQM31 h1 ∧ CanonQM31 active := by
  have ca := pc.2.2.2.2.2.2.2.1
  have cw := pc.2.2.2.2.2.2.2.2
  have hfee := checks.feeBound
  obtain ⟨a,ha,ea⟩ := composition_openings0_read claims
  obtain ⟨b,hb,eb⟩ := composition_openings1_read claims
  obtain ⟨c,hc,ec⟩ := composition_openings2_read claims
  obtain ⟨m,hm,em⟩ := composition_mask_read claims
  have cca : ∀ j, CanonQM31 (arrayAt a j) := by intro j; rw [ea]; exact cc _
  have ccb : ∀ j, CanonQM31 (arrayAt b j) := by intro j; rw [eb]; exact cc _
  have ccc : ∀ j, CanonQM31 (arrayAt c j) := by intro j; rw [ec]; exact cc _
  let o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings := ⟨a,b,c⟩
  obtain ⟨s,hs,ch,cl,_,hr⟩ := point_selectors_model point cp
  obtain ⟨ps,hps,cps,cpl,eps,epl⟩ := poseidon_selectors_refines s ch cl
  obtain ⟨po,hpo,cpo,epo⟩ := state_projected_poseidon_oracle_refines o ps cca ccb ccc cpl cps
  obtain ⟨se,hse,cse,ese⟩ := semantic_packed_model_refines p o s point cp hs
    cca ccb ccc ca cw hfee (Semantic.SemBFact_public_digest_packed p o s ch cl cca pc.1 pc.2.1 pc.2.2.1 pc.2.2.2.1 pc.2.2.2.2.1 pc.2.2.2.2.2.1 pc.2.2.2.2.2.2.1)
  let h1v := arrayAt claims ⟨26,by scalar_tac⟩
  obtain ⟨copy,hcopy,ccopy,cactive,ecopy,eactive⟩ := Semantic.SemBFact_evaluate_with_selectors p lambda chi clam cchi a h1v s cca (cc _) ch cl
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
  have hv30 : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT
    rfl
  have hge : ¬ p.fee_amount ≥ 1073741824#u32 := by
    change ¬ p.fee_amount.val ≥ 1073741824
    change p.fee_amount.val < 1073741824 at hfee
    omega
  refine ⟨value,a,m,arrayAt claims ⟨27,by scalar_tac⟩,h1v,copy.active,?_,cvalue,cc _,cactive⟩
  simp only [composition_parts, checks.amount, Bool.false_eq_true, ite_false, hv30, bind_ok,
    if_neg hge, checks.fee, checks.transition,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,uncurry,
    ha,hb,hc,hm,hs,hps,hpo,hse,selected_h1_column,selected_g_column,
    selected_claim_refines claims 0#usize 26#usize (by scalar_tac) (by scalar_tac),
    selected_claim_refines claims 0#usize 27#usize (by scalar_tac) (by scalar_tac),
    show (0#usize).val=0 from by scalar_tac,
    show (26#usize).val=26 from by scalar_tac,show (27#usize).val=27 from by scalar_tac,
    Nat.mul_zero,Nat.zero_add,hv,hcopy,hprep,lse,lpo,hmid,hvalue]
  rfl

theorem terminal_parts_total
    (p : SemanticPublic) (pc : TerminalW7.PubCanon p) (checks : PublicChecks p)
    (claims : Array aspis_core.field.QM31 84#usize) (point : Array aspis_core.field.QM31 10#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ j, CanonQM31 (arrayAt claims j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (clam : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ct : CanonQM31 c.theta)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j)) (cmu : CanonQM31 c.mu) :
    ∃ out a m g, terminal_parts p claims point c.lambda c.chi c.theta c.zc c.mu =
      .ok (.Ok (out,a,m,g)) ∧ CanonQM31 out := by
  obtain ⟨comp,a,m,gv,h1,active,hr,ccomp,ch1,cactive⟩ :=
    composition_total p pc checks claims point c.lambda c.chi c.theta
      cc cp clam cchi ct
  obtain ⟨eq,heq,ceq,eeq⟩ := equality_value_refines c.zc point czc cp
  obtain ⟨q1,h1q,c1q,e1q⟩ := qm31_mul_refines eq comp ceq ccomp
  obtain ⟨q2,h2q,c2q,e2q⟩ := qm31_mul_refines c.mu h1 cmu ch1
  obtain ⟨q3,h3q,c3q,e3q⟩ := qm31_add_refines q1 q2 c1q c2q
  obtain ⟨q4,h4q,c4q,e4q⟩ := qm31_mul_refines c.mu c.mu cmu cmu
  obtain ⟨q5,h5q,c5q,e5q⟩ := qm31_sub_refines aspis_core.field.QM31.ONE active qm31_one_canon cactive
  obtain ⟨q6,h6q,c6q,e6q⟩ := qm31_mul_refines q5 h1 c5q ch1
  obtain ⟨q7,h7q,c7q,e7q⟩ := qm31_mul_refines q4 q6 c4q c6q
  obtain ⟨original,ho,co,eo1⟩ := qm31_add_refines q3 q7 c3q c7q
  refine ⟨original,a,m,gv,?_,co⟩
  simp only [terminal_parts,hr,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,uncurry,
    heq,h1q,h2q,h3q,h4q,h5q,h6q,h7q,ho]

theorem terminal_qm31_total
    (pub : r0.Public) (p : SemanticPublic) (hp : r0.Public.semantic pub = .ok p)
    (pc : TerminalW7.PubCanon p) (checks : PublicChecks p)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ i j, CanonQM31 (arrayAt (arrayAt claims i) j))
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (clam : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ct : CanonQM31 c.theta)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j)) (cmu : CanonQM31 c.mu) :
    ∃ out, r0.Public.terminal_qm31 pub claims point c = .ok (.Ok out) ∧ CanonQM31 out := by
  obtain ⟨selected,hs,es⟩ := terminal_selected_read claims
  have cs : ∀ j, CanonQM31 (arrayAt selected j) := by
    intro j
    have hj : j.val < 84 := j.isLt
    have ed := es ⟨j.val/28,by omega⟩ ⟨j.val%28,by omega⟩
    have ei : (⟨28*(j.val/28)+j.val%28,by scalar_tac⟩ : Fin 84#usize.val)=j := by
      apply Fin.ext
      dsimp only
      omega
    rw [ei] at ed
    rw [ed]
    exact cc _ _
  obtain ⟨out,a,m,g,ht,co⟩ := terminal_parts_total p pc checks selected point c
    cs cp clam cchi ct czc cmu
  refine ⟨out,?_,co⟩
  simp only [r0.Public.terminal_qm31,hs,hp,ht,bind_ok,core.result.Result.map,core.result.Result.map_err,
    r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31,
    r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once, uncurry, bind_ok]
  simp

#print axioms composition_total
#print axioms terminal_parts_total
#print axioms terminal_qm31_total
end AspisRefine.TerminalW10
