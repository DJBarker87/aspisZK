import AspisBlitzRustConvW13Lemmas
import AspisSemanticTerminalRows

/-! STEP 1 (W13): `terminal_qm31_converse` — constructive `r0.Public.terminal_qm31`
success and canonicality from `PublicPre` and canonical claims/point/challenges. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW13
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.Messages
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

def ValidateTransitionOfPublicPre (pub : Join.Public) : Prop :=
  ∀ sp : SemanticPublic, r0.Public.semantic pub = .ok sp → validate_transition sp = .ok (.Ok ())

theorem terminal_qm31_converse
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (hpre : PublicPre pub)
    (hvt_pub : ValidateTransitionOfPublicPre pub)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ r j, CanonQM31 (Semantic.arrayAt (Semantic.arrayAt claims r) j))
    (cp : ∀ j, CanonQM31 (Semantic.arrayAt point j))
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi)
    (ct : CanonQM31 c.theta) (czc : ∀ j, CanonQM31 (Semantic.arrayAt c.zc j))
    (cmu : CanonQM31 c.mu) :
    ∃ out : aspis_core.field.QM31,
      r0.Public.terminal_qm31 pub claims point c = .ok (.Ok out) ∧ CanonQM31 out := by
  obtain ⟨selected, hs, es⟩ := terminal_selected_read claims
  have hsp_ex : ∃ sp, r0.Public.semantic pub = .ok sp := by
    cases pub <;> exact ⟨_, rfl⟩
  obtain ⟨sp, hsp⟩ := hsp_ex
  have cs : ∀ j, CanonQM31 (Semantic.arrayAt selected j) := by
    intro j
    have hj : j.val < 84 := j.isLt
    have ed := es ⟨j.val / 28, by omega⟩ ⟨j.val % 28, by omega⟩
    have ei : (⟨28 * (j.val / 28) + j.val % 28, by scalar_tac⟩ : Fin 84#usize.val) = j := by
      ext; exact Nat.div_add_mod j.val 28
    rw [ei] at ed
    rw [ed]
    exact cc _ _
  obtain ⟨hfee_lt, hwd_ne, hwd_lt, hcan_fee⟩ := publicPre_fee_and_withdrawal pub sp hpre hsp
  obtain ⟨can, cn, crecip, cchange, cf, croot, cf2⟩ :=
    public_semantic_input_canonical pub mpub sp hpub hsp
  have hdig := semantic_digest_fact ContractMap pub sp hsp can cn crecip cchange cf croot cf2
  have heval := Semantic.SemBFact_evaluate_with_selectors ContractMap sp c.lambda c.chi clambda cchi
  obtain ⟨a, ha, ea⟩ := composition_openings0_read selected
  obtain ⟨b, hb, eb⟩ := composition_openings1_read selected
  obtain ⟨c2, hc, ec⟩ := composition_openings2_read selected
  obtain ⟨m, hm, em⟩ := composition_mask_read selected
  have cca : ∀ j, CanonQM31 (Semantic.arrayAt a j) := by intro j; rw [ea]; exact cs _
  have ccb : ∀ j, CanonQM31 (Semantic.arrayAt b j) := by intro j; rw [eb]; exact cs _
  have ccc : ∀ j, CanonQM31 (Semantic.arrayAt c2 j) := by intro j; rw [ec]; exact cs _
  let o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings := ⟨a, b, c2⟩
  obtain ⟨s, hs_sel, ch, cl, _, _⟩ := point_selectors_model point cp
  obtain ⟨ps, hps, cps, cpl, _, _⟩ := poseidon_selectors_refines ContractClone s ch cl
  obtain ⟨po, hpo, cpo, _⟩ := state_projected_poseidon_oracle_refines ContractMap o ps cca ccb ccc cpl cps
  have hca_pub : CanonM31 sp.asset_id := by
    obtain ⟨out, hout, _, _⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
    cases hpub_eq : pub with
    | Transfer p t =>
      rw [hpub_eq] at hout hsp
      simp only [r0.Public.semantic, private_public] at hsp
      have heq_sp := Result.ok_injective hsp
      rw [← heq_sp]
      exact (public_transfer_canonical_from_success p t out hout).1 p.asset_id (by simp)
    | Withdrawal p t =>
      rw [hpub_eq] at hout hsp
      simp only [r0.Public.semantic, withdrawal_public] at hsp
      have heq_sp := Result.ok_injective hsp
      rw [← heq_sp]
      exact (public_withdrawal_canonical_from_success p t out hout).1 p.asset_id (by simp)
  have hcw_pub : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) := by
    obtain ⟨out, hout, _, _⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
    cases hpub_eq : pub with
    | Transfer p t =>
      rw [hpub_eq] at hout hsp
      simp only [r0.Public.semantic, private_public] at hsp
      have heq_sp := Result.ok_injective hsp
      rw [← heq_sp]
      simp only [core.option.Option.unwrap_or, CanonM31]
      decide
    | Withdrawal p t =>
      rw [hpub_eq] at hout hsp
      simp only [r0.Public.semantic, withdrawal_public] at hsp
      have heq_sp := Result.ok_injective hsp
      rw [← heq_sp]
      exact (public_withdrawal_canonical_from_success p t out hout).1 _ (by simp)
  obtain ⟨se, hse, cse, _⟩ := semantic_packed_model_refines ContractMap ContractClone sp o s point cp hs_sel
    cca ccb ccc hca_pub hcw_pub hfee_lt (hdig o s cca ccb ccc ch cl)
  let h1v := Semantic.arrayAt selected ⟨26, by scalar_tac⟩
  obtain ⟨copy, hcopy, ccopy, cactive, _, _⟩ := heval a h1v s cca (cs _) ch cl
  dsimp only [o] at hpo hse
  dsimp only [h1v] at hcopy
  obtain ⟨value, hvalue, cvalue, _⟩ := composition_horner_refines c.theta copy.residual se po ct ccopy cse cpo
  obtain ⟨prep, hprep, hloop⟩ := Relation.bind_ok_inv _ _ _ hvalue
  obtain ⟨mid, hmid, hloop1⟩ := Relation.bind_ok_inv _ _ _ hloop
  obtain ⟨eq, heq, ceq, _⟩ := equality_value_refines c.zc point czc cp
  obtain ⟨q1, h1q, c1q, _⟩ := qm31_mul_refines eq value ceq cvalue
  obtain ⟨q2, h2q, c2q, _⟩ := qm31_mul_refines c.mu h1v cmu (cs _)
  obtain ⟨q3, h3q, c3q, _⟩ := qm31_add_refines q1 q2 c1q c2q
  obtain ⟨q4, h4q, c4q, _⟩ := qm31_mul_refines c.mu c.mu cmu cmu
  obtain ⟨q5, h5q, c5q, _⟩ := qm31_sub_refines aspis_core.field.QM31.ONE copy.active qm31_one_canon cactive
  obtain ⟨q6, h6q, c6q, _⟩ := qm31_mul_refines q5 h1v c5q (cs _)
  obtain ⟨q7, h7q, c7q, _⟩ := qm31_mul_refines q4 q6 c4q c6q
  obtain ⟨original, ho, co, _⟩ := qm31_add_refines q3 q7 c3q c7q
  dsimp only [h1v] at h2q h6q
  have hinv_wd : invalid_withdrawal_amount sp.withdrawal_amount = .ok false := by
    unfold invalid_withdrawal_amount
    cases hw : sp.withdrawal_amount with
    | none => rfl
    | some amt =>
      have hne : amt ≠ 0#u32 := fun h => hwd_ne (by rw [hw, h])
      have hlt : amt.val < 2 ^ 30 := hwd_lt amt hw
      have hshl : U32.wrapping_shl 1#u32 30#u32 = 1073741824#u32 := by decide
      have hge : ¬ (1073741824 ≤ amt.val) := by
        rw [show (2 : Nat) ^ 30 = 1073741824 from rfl] at hlt
        omega
      simp [hne, hshl, lift, bind_ok, UScalar.le_equiv, hge]
  have hv30 : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  have hge : ¬ sp.fee_amount ≥ 1073741824#u32 := by
    change ¬ sp.fee_amount.val ≥ 1073741824
    rw [show (2:Nat) ^ 30 = 1073741824 from rfl] at hfee_lt
    omega
  have hvfee := validate_fee_of_canonical sp.fee_amount sp.fee_payout_token_account hcan_fee hfee_lt
  let v := match sp.variant with
    | .PrivateTransfer => aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer
    | .Withdrawal => aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal
  have hv : copy_variant sp.variant = .ok v := by cases hpv : sp.variant <;> simp only [copy_variant, v, hpv]
  simp only [compositionCopySource, hv, bind_tc_eq, bind_ok] at hcopy
  have lse : Slice.len (Array.to_slice se) = 24#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len, Array.to_slice, Slice.from_val, se.property]
    scalar_tac
  have lpo : Slice.len (Array.to_slice po) = 4#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len, Array.to_slice, Slice.from_val, po.property]
    scalar_tac
  have hvt : validate_transition sp = .ok (.Ok ()) := hvt_pub sp hsp
  refine ⟨original, ?_, co⟩
  unfold r0.Public.terminal_qm31
  rw [hs, hsp]
  simp only [bind_ok, terminal_parts, composition_parts, hinv_wd, hv30, if_neg hge, hvfee,
    hvt, Bool.false_eq_true, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq, uncurry,
    ha, hb, hc, hm, hs_sel, hps, hpo, hse, hv, hcopy, lse, lpo, hprep, hmid, hloop1, heq, h1q, h2q, h3q, h4q, h5q, h6q, h7q, ho,
    selected_h1_column, selected_g_column,
    selected_claim_refines selected 0#usize 26#usize (by scalar_tac) (by scalar_tac),
    selected_claim_refines selected 0#usize 27#usize (by scalar_tac) (by scalar_tac),
    show (0#usize).val = 0 from by scalar_tac,
    show (26#usize).val = 26 from by scalar_tac,
    show (27#usize).val = 27 from by scalar_tac,
    Nat.mul_zero, Nat.zero_add,
    core.result.Result.map, core.result.Result.map_err,
    r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once]

end AspisBlitzRustConvW13
end
