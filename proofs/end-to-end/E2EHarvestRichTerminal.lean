import E2EHarvestRichTransition
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Semantic.TransitionReturn
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.Messages
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

open AspisBlitzRustConvW13

theorem terminal_returns
    (pub : Join.Public)
    (hpre : PublicPre pub)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ r j, CanonQM31 (Semantic.arrayAt (Semantic.arrayAt claims r) j))
    (cp : ∀ j, CanonQM31 (Semantic.arrayAt point j))
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi)
    (ct : CanonQM31 c.theta) (czc : ∀ j, CanonQM31 (Semantic.arrayAt c.zc j))
    (cmu : CanonQM31 c.mu) :
    (∃ e, r0.Public.terminal_qm31 pub claims point c = .ok (.Err e)) ∨
    ∃ out, r0.Public.terminal_qm31 pub claims point c = .ok (.Ok out) ∧ CanonQM31 out ∧
      ValidateTransitionOfPublicPre pub := by
  obtain ⟨mpub,hpub,_⟩ := Join.public_endpoint pub hpre
  obtain ⟨selected,hs,_⟩ := terminal_selected_read claims
  have hsp_ex : ∃ sp, r0.Public.semantic pub = .ok sp := by
    cases pub <;> exact ⟨_, rfl⟩
  obtain ⟨sp,hsp⟩ := hsp_ex
  obtain ⟨r,hvt⟩ := transition_returns sp
  cases r with
  | Ok u =>
    have valid : ValidateTransitionOfPublicPre pub := by
      intro sp' he
      cases Result.ok_injective (he.symm.trans hsp)
      exact hvt
    obtain ⟨out,run,canon⟩ := terminal_qm31_converse pub mpub hpre valid hpub claims point c
      cc cp clambda cchi ct czc cmu
    exact .inr ⟨out,run,canon,valid⟩
  | Err e =>
    have ⟨hfee_lt,hwd_ne,hwd_lt,hcan_fee⟩ := publicPre_fee_and_withdrawal pub sp hpre hsp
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

    left
    unfold r0.Public.terminal_qm31
    rw [hs,hsp]
    simp only [bind_ok, terminal_parts, composition_parts, hinv_wd, hv30, if_neg hge, hvfee,
      hvt, Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, lift, bind_tc_eq, uncurry, core.result.Result.map,
      core.result.Result.map_err,
      r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once]
    exact ⟨_,rfl⟩

#print axioms terminal_returns
end AspisRefine.Semantic.TransitionReturn
