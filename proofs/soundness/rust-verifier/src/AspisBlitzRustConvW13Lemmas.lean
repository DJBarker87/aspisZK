import AspisBlitzRustConvW12Finish
import AspisBlitzRustConvW12Verdict
import AspisSemanticDigestFact
import AspisSemanticPublicProjection
import AspisSemanticPublicInputCanonical
import AspisSemanticBeginDomains
import AspisDigSemanticPrefixState
import AspisDigPublicState
import BindValidatedPublic

/-! STEP 1 (W13) helper lemmas and join-table verification:
- `begin_next_row`: `beginRows.foldl (prefixStep H p) t` advances `next_row` from `0#u8` to `15#u8`.
- `row2_payload_converse`: row-2 payload + `try_from` 32-byte root from `recordAt p 2#u8` length 37.
- `terminal_qm31_converse`: constructive `r0.Public.terminal_qm31` from `PublicPre` and canonical inputs.
- `verifyS_unpack`: unpack `AspisOneTx.verifyS` into `Boundaries` and `EquationEndpoint`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW13
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.SemanticTranscript AspisRefine.Messages
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

theorem begin_next_row (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (ht : t.next_row = 0#u8) :
    (beginRows.foldl (prefixStep H p) t).next_row = 15#u8 := by
  have step_row (t' : T) (r : U8) : (prefixStep H p t' r).next_row = U8.wrapping_add t'.next_row 1#u8 := rfl
  simp only [beginRows, List.foldl_cons, List.foldl_nil, step_row, ht]
  rfl

theorem row2_payload_converse (p : r1_wire.Prefix)
    (hlen : (recordAt p 2#u8).val.length = 37) :
    ∃ (payload : Slice U8) (root : Array U8 32#usize),
      r1_wire.Prefix.payload p 2#u8 = .ok (.Ok payload) ∧
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 payload = .ok (.Ok root) := by
  have hi : 2 < p.records.val.length := by rw [p.records.property]; decide
  have hc : UScalar.cast .Usize 2#u8 = 2#usize := by
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_eq]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hidx : p.records[2#usize]? = some (recordAt p 2#u8) := by
    unfold recordAt
    simp only [Array.getElem?_Usize_eq, show (2#usize).val = 2 from rfl,
      show (2#u8).val = 2 from rfl, List.getElem?_eq_getElem hi, Option.getD_some]
  have h5 : (5#usize).val ≤ (recordAt p 2#u8).val.length := by
    rw [hlen]; decide
  have hpay_eq : r1_wire.Prefix.payload p 2#u8 =
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (recordAt p 2#u8) { start := 5#usize } >>= fun s =>
        .ok (.Ok s) := by
    unfold r1_wire.Prefix.payload r1_wire.Prefix.record
    simp only [show (2#u8 >= 27#u8) = False from by decide, ↓reduceIte, hc,
      lift, Array.index_usize, hidx, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  have hslice_ok : ∃ payload : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (recordAt p 2#u8) { start := 5#usize } = .ok payload ∧
      payload.val.length = 32 := by
    simp only [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, UScalar.le_equiv,
      if_pos h5]
    refine ⟨_, rfl, ?_⟩
    simp [Slice.drop, hlen]
  obtain ⟨payload, hslice, hplen⟩ := hslice_ok
  have hpay : r1_wire.Prefix.payload p 2#u8 = .ok (.Ok payload) := by
    simp [hpay_eq, hslice]
  have htry : ∃ root : Array U8 32#usize,
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 payload = .ok (.Ok root) := by
    unfold core.array.TryFromArrayCopySlice.try_from
    simp only [Slice.length, hplen, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨root, htry⟩ := htry
  exact ⟨payload, root, hpay, htry⟩

theorem publicPre_fee_and_withdrawal
    (pub : Join.Public) (sp : SemanticPublic)
    (hpre : PublicPre pub) (hsp : r0.Public.semantic pub = .ok sp) :
    sp.fee_amount.val < 2 ^ 30 ∧ sp.withdrawal_amount ≠ some 0#u32 ∧
    (∀ amt, sp.withdrawal_amount = some amt → amt.val < 2 ^ 30) ∧
    CanonicalFee sp.fee_amount sp.fee_payout_token_account := by
  obtain ⟨s, hvalid, hsem⟩ := hpre
  cases s with
  | PrivateTransfer c p =>
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at hsem
    have epub : pub = .Transfer p c.lane_transition := Result.ok_injective hsem.symm
    subst pub
    simp only [r0.Public.semantic, private_public] at hsp
    cases Result.ok_injective hsp
    have hfee := BindValidation.validated_transfer_fee c p hvalid
    exact ⟨hfee.1, by simp, fun _ hamt => by simp at hamt, hfee.2⟩
  | Withdrawal c p =>
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at hsem
    have epub : pub = .Withdrawal p c.lane_transition := Result.ok_injective hsem.symm
    subst pub
    simp only [r0.Public.semantic, withdrawal_public] at hsp
    cases Result.ok_injective hsp
    have hfee := BindValidation.validated_withdrawal_fee c p hvalid
    have hw := (BindValidation.validated_withdrawal_preconditions c p hvalid).2.2
    have hlt : p.amount.val < 2 ^ 30 := by
      simp only [validate_pool_v1_pair_forest_terminal_statement_v1,
        PoolV1PairForestTerminalStatementV1.common, bind_ok] at hvalid
      have hp : ∃ out, aspis_statement.pool_v1.payment_relation.encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok out) := by
        trace_success hvalid
        all_goals (subst_vars; exact ⟨_, by assumption⟩)
      obtain ⟨out, hp⟩ := hp
      have hv := BindValidation.withdrawal_encoder_validated _ _ hp
      simp only [aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1,
        aspis_statement.pool_v1.payment_relation.withdrawal_common, bind_ok] at hv
      obtain ⟨r, _, hv⟩ := Relation.bind_ok_inv _ _ _ hv
      cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hv
      | Ok u =>
        cases u
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hv
        obtain ⟨r1, _, hv⟩ := Relation.bind_ok_inv _ _ _ hv
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hv
        | Ok u1 =>
          cases u1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hv
          split at hv
          · simp at hv
          · have hvl : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
              unfold aspis_statement.spend.VALUE_LIMIT; rfl
            simp only [hvl, bind_ok] at hv
            split at hv
            · simp at hv
            · rename_i ha
              change ¬ p.amount.val ≥ 1073741824 at ha
              rw [show (2 : Nat) ^ 30 = 1073741824 from rfl]
              omega
    refine ⟨hfee.1, ?_, fun amt hamt => by cases Option.some.inj hamt; exact hlt, hfee.2⟩
    intro hz
    have hp0 : p.amount = 0#u32 := Option.some.inj hz
    apply hw
    rw [hp0]
    simp [absM31]

theorem verifyS_unpack
    (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hread : LiteralMatchingData.read ((typedRows parsed q tr).take 33) = some i.data)
    (hverifyS : AspisOneTx.verifyS (typedRows parsed q tr) i = true) :
    AspisOneTx.Boundaries i.data ∧
    R3SemanticRemainingJoins.EquationEndpoint i.decoded ((typedRows parsed q tr).take 33) i.data := by
  unfold AspisOneTx.verifyS at hverifyS
  rw [hread] at hverifyS
  rw [decide_eq_true_eq] at hverifyS
  exact ⟨hverifyS.2.1, hverifyS.2.2.1⟩

end AspisBlitzRustConvW13
end
