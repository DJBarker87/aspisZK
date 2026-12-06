import BindValidationDigest
import AspisSamplerCanonical
set_option autoImplicit false
namespace AspisRefine.Semantic.BindValidation
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1
open AspisRefine.Relation (bind_ok_inv)

/-- Rewriting form of successful bind inversion, for controlled tactics. -/
theorem success_bind_iff {α β : Type} (p : Result α) (f : α → Result β) (b : β) :
    Aeneas.Std.bind p f = .ok b ↔ ∃ a, p = .ok a ∧ f a = .ok b := by
  constructor
  · exact bind_ok_inv p f b
  · rintro ⟨a,rfl,h⟩
    simpa only [bind_ok] using h

/-- Successful conditional control flow, without normalizing either branch. -/
theorem success_if_iff {α : Type} (c : Prop) [Decidable c]
    (yes no : Result α) (b : α) :
    (if c then yes else no) = .ok b ↔
      (c ∧ yes = .ok b) ∨ (¬c ∧ no = .ok b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, true_and, false_and,
    not_true_eq_false, not_false_eq_true, false_or, or_false]

/-- Follow only successful control-flow paths, retaining equations for every
actual call. Error and abort branches cannot satisfy the supplied success. -/
macro "success_simp " h:ident : tactic => `(tactic|
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, bind_ok, bind_tc_ok, Aeneas.Std.uncurry,
    Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1.closure_3.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLatePublicStatementErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once,
    aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairLiveSnapshotErrorV1PoolV1PairLatePublicStatementErrorV1.call_once,
    aspis_statement.pool_v1.pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1PoolV1PairLatePublicStatementErrorV1.call_once] at $h:ident)
macro "trace_success " h:ident : tactic => `(tactic|
  (try dsimp only at $h:ident
   try success_simp $h
   repeat' first
   | assumption
   | contradiction
   | (cases_type And Prod Unit PUnit core.result.Result core.ops.control_flow.ControlFlow <;> try success_simp $h)
   | (rw [success_if_iff] at $h:ident; rcases $h:ident with ⟨hc, $h⟩ | ⟨hc, $h⟩ <;> try success_simp $h)
   | (rw [success_bind_iff] at $h:ident; obtain ⟨v, hv, $h⟩ := $h; try success_simp $h)))

theorem transfer_encoder_validated
    (p : payment_relation.PoolV1PrivateTransferPublicV1) (out : Array U8 284#usize)
    (h : payment_relation.encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok out)) :
    payment_relation.validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ()) := by
  unfold payment_relation.encode_pool_v1_private_transfer_public_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok u => cases u; exact hr
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem withdrawal_encoder_validated
    (p : payment_relation.PoolV1WithdrawalPublicV1) (out : Array U8 284#usize)
    (h : payment_relation.encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok out)) :
    payment_relation.validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ()) := by
  unfold payment_relation.encode_pool_v1_withdrawal_public_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok u => cases u; exact hr
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem common_canonical (c : payment_relation.CommonPublicV1)
    (h : payment_relation.validate_common c = .ok (.Ok ())) :
    (∀ x ∈ c.anchor_root.val, CanonM31 x) ∧
    (∀ x ∈ c.nullifier.val, CanonM31 x) ∧ CanonM31 c.asset_id := by
  unfold payment_relation.validate_common at h
  obtain ⟨b,_,h⟩ := bind_ok_inv _ _ _ h
  split at h
  · simp at h
  · obtain ⟨b,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · simp at h
    · obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
      split at h
      · simp at h
      · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        · obtain ⟨b,hb',h⟩ := bind_ok_inv _ _ _ h
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
          · simp at h
          · split at h
            · simp at h
            · rename_i hc
              refine ⟨payment_digest_canonical _ hb, payment_digest_canonical _ hb', ?_⟩
              simpa [CanonM31, UScalar.le_equiv, aspis_core.field.P,
                AspisV8R15.ExactTowerBase.P] using hc

/-- All coordinate preconditions of the transfer serializer follow from the
payment validator, with no equality-library contract. -/
theorem transfer_canonical (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : payment_relation.validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x := by
  simp only [payment_relation.validate_pool_v1_private_transfer_public_v1,
    payment_relation.transfer_common, bind_ok] at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    cases u
    have hc := common_canonical _ hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1,hr1,h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u1 =>
      cases u1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · simp at h
      · obtain ⟨b,hb',h⟩ := bind_ok_inv _ _ _ h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        · have hd := payment_digest_canonical _ hb
          have hd' := payment_digest_canonical _ hb'
          simpa only [List.mem_append, List.mem_singleton, or_imp, forall_and,
            forall_eq] using And.intro (And.intro (And.intro (And.intro hc.1 hc.2.1) hc.2.2) hd) hd'

/-- The withdrawal guard supplies a canonical, nonzero field amount. -/
theorem withdrawal_canonical (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.change_commitment.val ++ [p.amount], CanonM31 x) ∧ absM31 p.amount ≠ 0 := by
  simp only [payment_relation.validate_pool_v1_withdrawal_public_v1,
    payment_relation.withdrawal_common, bind_ok] at h
  obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    cases u
    have hc := common_canonical _ hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1,hr1,h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok u1 =>
      cases u1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      split at h
      · simp at h
      · rename_i hn
        have hv : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by unfold aspis_statement.spend.VALUE_LIMIT; rfl
        simp only [hv, bind_ok] at h
        split at h
        · simp at h
        · rename_i ha
          have ca : CanonM31 p.amount := by
            change ¬ p.amount.val ≥ 1073741824 at ha
            change p.amount.val < 2147483647
            omega
          obtain ⟨b,_,h⟩ := bind_ok_inv _ _ _ h
          split at h
          · simp at h
          · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
            · simp at h
            · have hd := payment_digest_canonical _ hb
              refine ⟨?_, ?_⟩
              · intro x hx
                simp only [List.mem_append, List.mem_singleton] at hx
                rcases hx with (((hx | hx) | hx) | hx) | hx
                · exact hc.1 x hx
                · exact hc.2.1 x hx
                · simpa only [hx] using hc.2.2
                · exact hd x hx
                · simpa only [hx] using ca
              · intro hz
                apply hn
                exact absM31_injective_on _ 0#u32 ca (by change 0 < 2147483647; decide) (by simpa [absM31] using hz)

#print axioms success_if_iff
#print axioms success_bind_iff
#print axioms withdrawal_canonical
#print axioms transfer_encoder_validated
#print axioms withdrawal_encoder_validated
#print axioms common_canonical
#print axioms transfer_canonical
end AspisRefine.Semantic.BindValidation
