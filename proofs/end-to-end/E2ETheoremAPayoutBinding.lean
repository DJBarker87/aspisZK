import E2ETheoremAStatement
import E2EHarvestConcreteSolvency

/-!
# E2ETheoremAPayoutBinding — Payout Binding (M-F2-7), Root-History Membership, and Same-Note Double-Spend

Proves the three core bridge results needed by Theorem A:

1. **Full Pool request-account extraction (`validate_request_full_extract`,
   `load_terminal_inputs_full_extract`)**:
   From `AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)`,
   extracts `accounts[0] = ma`, `accounts[1] = ca`, retained checkpoint decoding
   `decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok inputs.checkpoint)`, and all nine
   Pool-to-request identity equalities (`pool_program`, `ma.key`, `master.identity.{pool,
   deployment_domain, asset_id}`, and `checkpoint.{master, deployment_domain, checkpoint_sequence,
   global_root}`) for both `PrivateTransfer` and `Withdrawal`.
2. **Payout binding (`payout_binding_of_debit`, census M-F2-7)**:
   Combines `E2EPortHRuntimeNPPublic.terminal_debit_paid`, `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`
   (via `E2EClose.decoded_coreAgree`), `E2EVerifierSoundness.not_rustFails_extracts_valid`, and
   `E2EVerifierSoundness.emitted_withdrawal_decoded_eq` to prove that whenever a committed Pool
   instruction debits a native SOL vault and the campaign avoids `rustFails`, the extractor recovers
   a valid spend witness `(decoded, w)` satisfying `BoundNativePayoutWitness` (exact physical
   destination account, withdrawal amount, fee payout account, fee amount, exact vault debit,
   integer balance `< 2^30`, pool program ID, master pool address, deployment domain, asset ID,
   checkpoint anchor root, and nullifier).
3. **Root-history membership (`unauthenticated_root_history_imp_badExtract`)** and
   **same-note double-spend reduction (`same_note_double_spend_imp_p2coll`)**:
   On `¬ BadExtractV`, every initialized master (`PathLedger`) satisfies
   `AllTerminalAnchorsInRootHistory` via `checkpoint_tree_sequence_invariant_boundSZ` and has an
   extracted valid witness for every terminal event; and given M-F1-5's
   `(committedNullifiersForMaster pool m (ts H)).Nodup`, two distinct spends consuming the same
   note commitment imply an explicit `SeqPoseidon2Collision` (`noteCommitment` or `ownerKey`
   collision, requiring zero zero-preimage assumption).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.TheoremA

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Payment.Codecs AspisRefine.Extension AspisRefine.PoolHash3
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.PoolPoseidonBridge AspisE2E.AsmGlue AspisE2E.AsmGlue.Custody
open AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.F16BoundCorollary.PortS
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.PoolLedgerRefinement.PortS
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.PortH.M2

attribute [local instance] Classical.propDecidable

/-! ## 1. Full request-account identity extraction from `AspisX2` -/

private theorem bytes32_eq_of_array_ne_false (x y : Array U8 32#usize)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 x y = .ok false) :
    x = y := by
  simp only [core.array.equality.PartialEqArray.ne, byte_array_eq3, bind_tc_eq, bind_ok,
    Result.ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hne
  apply Aeneas.Std.Array.ext; exact hne

private theorem digest_eq_of_array_ne_false' (x y : Digest12)
    (hne : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x y = .ok false) :
    x = y := by
  simp only [core.array.equality.PartialEqArray.ne, field_array_eq3, bind_tc_eq, bind_ok,
    Result.ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hne
  apply Aeneas.Std.Array.ext; exact hne

private theorem m31_eq_of_ne_false (x y : aspis_core.field.M31)
    (hne : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x y = .ok false) :
    x = y := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 at hne
  simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok,
    Result.ok.injEq, decide_eq_false_iff_not, not_not] at hne
  exact of_decide_eq_true hne

private theorem try_branch_continue_ok {α ε : Type} (r : core.result.Result α ε) (v : α)
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    rfl
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases Result.ok_injective h

/-- Extract all nine Pool-to-request identity bindings from
`pair_forest.validate_pair_forest_request_accounts_v1 = .ok (.Ok ())`,
covering both `PrivateTransfer` and `Withdrawal`. -/
theorem validate_request_full_extract
    (pool : solana_pubkey.Pubkey)
    (ma ca la : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (ck : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (h : pair_forest.validate_pair_forest_request_accounts_v1 pool ma ca la master ck lane req = .ok (.Ok ())) :
    solana_pubkey.Pubkey.to_bytes pool = .ok req.pool_program ∧
    solana_pubkey.Pubkey.to_bytes ma.key = .ok (terminalPoolBytes req) ∧
    master.identity.pool = terminalPoolBytes req ∧
    master.identity.deployment_domain = terminalDeploymentDomain req ∧
    master.identity.asset_id = terminalAssetId req ∧
    ck.master = terminalPoolBytes req ∧
    ck.deployment_domain = terminalDeploymentDomain req ∧
    ck.checkpoint_sequence = terminalAnchorSeq req ∧
    ck.global_root = terminalAnchorRoot req := by
  unfold pair_forest.validate_pair_forest_request_accounts_v1 at h
  obtain ⟨a0, ha0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨b0, hb0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases b0 with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hProgEq : req.pool_program = a0 := bytes32_eq_of_array_ne_false req.pool_program a0 hb0
    have hPoolToB : solana_pubkey.Pubkey.to_bytes pool = .ok req.pool_program := by
      rw [hProgEq]; exact ha0
    cases hp : req.public with
    | PrivateTransfer pub =>
      rw [hp] at h
      obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨cf, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases cf with
      | Break res => exact False.elim (from_residual_not_ok _ res () h)
      | Continue _ =>
        obtain ⟨a2, ha2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨b1, hb1, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        cases b1 with
        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, hb2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases b2 with
          | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b3, hb3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            cases b3 with
            | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨b4, hb4, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              cases b4 with
              | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                obtain ⟨b5, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                cases b5 with
                | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨b6, hb6, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                  cases b6 with
                  | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨b7, hb7, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                    cases b7 with
                    | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hSeq : ck.checkpoint_sequence = pub.anchor_sequence
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = false := bne_eq_false_iff_eq.mpr hSeq
                        rw [hBne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                        obtain ⟨b8, hb8, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                        cases b8 with
                        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                        | false =>
                          have hPubA2 := bytes32_eq_of_array_ne_false pub.pool a2 hb1
                          refine ⟨hPoolToB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simpa [terminalPoolBytes, hp, hPubA2] using ha2
                          · simpa [terminalPoolBytes, hp] using bytes32_eq_of_array_ne_false master.identity.pool pub.pool hb2
                          · simpa [terminalDeploymentDomain, hp] using (bytes32_eq_of_array_ne_false pub.deployment_domain master.identity.deployment_domain hb3).symm
                          · simpa [terminalAssetId, hp] using (m31_eq_of_ne_false pub.asset_id master.identity.asset_id hb4).symm
                          · simpa [terminalPoolBytes, hp] using bytes32_eq_of_array_ne_false ck.master pub.pool hb6
                          · simpa [terminalDeploymentDomain, hp] using bytes32_eq_of_array_ne_false ck.deployment_domain pub.deployment_domain hb7
                          · simpa [terminalAnchorSeq, hp] using hSeq
                          · simpa [terminalAnchorRoot, hp] using digest_eq_of_array_ne_false' ck.global_root pub.anchor_root hb8
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = true := bne_iff_ne.mpr hSeq
                        rw [hBne] at h; simp only [↓reduceIte] at h
                        obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                        cases Result.ok_injective h
    | Withdrawal pub =>
      rw [hp] at h
      obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨cf, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases cf with
      | Break res => exact False.elim (from_residual_not_ok _ res () h)
      | Continue _ =>
        obtain ⟨a2, ha2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨b1, hb1, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        cases b1 with
        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, hb2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases b2 with
          | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b3, hb3, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            cases b3 with
            | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨b4, hb4, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
              cases b4 with
              | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                obtain ⟨b5, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                cases b5 with
                | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨b6, hb6, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                  cases b6 with
                  | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨b7, hb7, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                    cases b7 with
                    | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hSeq : ck.checkpoint_sequence = pub.anchor_sequence
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = false := bne_eq_false_iff_eq.mpr hSeq
                        rw [hBne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                        obtain ⟨b8, hb8, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                        cases b8 with
                        | true => simp only [↓reduceIte] at h; obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
                        | false =>
                          have hPubA2 := bytes32_eq_of_array_ne_false pub.pool a2 hb1
                          refine ⟨hPoolToB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simpa [terminalPoolBytes, hp, hPubA2] using ha2
                          · simpa [terminalPoolBytes, hp] using bytes32_eq_of_array_ne_false master.identity.pool pub.pool hb2
                          · simpa [terminalDeploymentDomain, hp] using (bytes32_eq_of_array_ne_false pub.deployment_domain master.identity.deployment_domain hb3).symm
                          · simpa [terminalAssetId, hp] using (m31_eq_of_ne_false pub.asset_id master.identity.asset_id hb4).symm
                          · simpa [terminalPoolBytes, hp] using bytes32_eq_of_array_ne_false ck.master pub.pool hb6
                          · simpa [terminalDeploymentDomain, hp] using bytes32_eq_of_array_ne_false ck.deployment_domain pub.deployment_domain hb7
                          · simpa [terminalAnchorSeq, hp] using hSeq
                          · simpa [terminalAnchorRoot, hp] using digest_eq_of_array_ne_false' ck.global_root pub.anchor_root hb8
                      · have hBne : (ck.checkpoint_sequence != pub.anchor_sequence) = true := bne_iff_ne.mpr hSeq
                        rw [hBne] at h; simp only [↓reduceIte] at h
                        obtain ⟨_, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
                        cases Result.ok_injective h

/-- Lift `validate_request_full_extract` through `pair_forest.load_terminal_inputs_v1`,
simultaneously exposing `accounts[0] = ma`, `accounts[1] = ca`, and the Pool's retained
checkpoint decoding `decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok inputs.checkpoint)`. -/
theorem load_terminal_inputs_full_extract
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts instruction_data = .ok (.Ok inputs)) :
    (∃ ma ca,
      Slice.index_usize accounts 0#usize = .ok ma ∧
      Slice.index_usize accounts 1#usize = .ok ca ∧
      pair_forest.decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok inputs.checkpoint) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok inputs.master.identity.pool) ∧
    solana_pubkey.Pubkey.to_bytes pool = .ok inputs.request.pool_program ∧
    inputs.master.identity.pool = terminalPoolBytes inputs.request ∧
    inputs.master.identity.deployment_domain = terminalDeploymentDomain inputs.request ∧
    inputs.master.identity.asset_id = terminalAssetId inputs.request ∧
    inputs.checkpoint.master = inputs.master.identity.pool ∧
    inputs.checkpoint.deployment_domain = inputs.master.identity.deployment_domain ∧
    inputs.checkpoint.checkpoint_sequence = terminalAnchorSeq inputs.request ∧
    inputs.checkpoint.global_root = terminalAnchorRoot inputs.request := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r0, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
  obtain ⟨cf0, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
  cases cf0 with
  | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
  | Continue p0 =>
    rcases p0 with ⟨request_bytes, hints⟩
    obtain ⟨r1, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
    | Continue req =>
      obtain ⟨bEmpty, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
      cases bEmpty with
      | true => simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hLoad
        obtain ⟨ma, hMa, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
        by_cases hLen1 : Slice.len accounts ≤ 1#usize
        · simp only [hLen1, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
        · simp only [hLen1, ↓reduceIte] at hLoad
          obtain ⟨ca, hCa, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
          by_cases hLen2 : Slice.len accounts ≤ 2#usize
          · simp only [hLen2, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hLoad
          · simp only [hLen2, ↓reduceIte] at hLoad
            obtain ⟨la, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
            obtain ⟨r2, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
            obtain ⟨cf2, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
            | Continue mst =>
              obtain ⟨r3, hr3, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
              obtain ⟨cf3, hcf3, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
              cases cf3 with
              | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
              | Continue ckp =>
                have hDecCk : pair_forest.decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok ckp) := by
                  rw [← try_branch_continue_ok r3 ckp hcf3]; exact hr3
                obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                obtain ⟨cf4, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                cases cf4 with
                | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                | Continue _ =>
                  obtain ⟨_, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                  obtain ⟨cf5, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                  cases cf5 with
                  | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                  | Continue ln =>
                    obtain ⟨r7, hr7, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                    obtain ⟨cf6, hcf6, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                    cases cf6 with
                    | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                    | Continue u7 =>
                      have hVal : pair_forest.validate_pair_forest_request_accounts_v1 pool ma ca la mst ckp ln req = .ok (.Ok ()) := by
                        rw [← try_branch_continue_ok r7 u7 hcf6]; exact hr7
                      obtain ⟨hProg, hMaB, hMPool, hMDep, hMAsset, hCkM, hCkDep, hCkSeq, hCkRoot⟩ :=
                        validate_request_full_extract pool ma ca la mst ckp ln req hVal
                      have hEq : inputs.request = req ∧ inputs.master = mst ∧ inputs.checkpoint = ckp := by
                        cases hp : req.public with
                        | PrivateTransfer pt =>
                          rw [hp] at hLoad; dsimp only at hLoad
                          obtain ⟨⟨feeAmt, _⟩, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                          obtain ⟨vl, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                          split at hLoad
                          · cases Result.ok_injective hLoad
                          · split at hLoad
                            · cases core.result.Result.Ok.inj (Result.ok_injective hLoad)
                              exact ⟨rfl, rfl, rfl⟩
                            · split at hLoad
                              · cases Result.ok_injective hLoad
                              · split at hLoad
                                · cases Result.ok_injective hLoad
                                · cases core.result.Result.Ok.inj (Result.ok_injective hLoad)
                                  exact ⟨rfl, rfl, rfl⟩
                        | Withdrawal wdr =>
                          rw [hp] at hLoad; dsimp only at hLoad
                          obtain ⟨⟨feeAmt, _⟩, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                          obtain ⟨vl, _, hLoad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLoad
                          split at hLoad
                          · cases Result.ok_injective hLoad
                          · cases core.result.Result.Ok.inj (Result.ok_injective hLoad)
                            exact ⟨rfl, rfl, rfl⟩
                      obtain ⟨hReq, hMst, hCkp⟩ := hEq
                      rw [hReq, hMst, hCkp]
                      refine ⟨⟨ma, ca, hMa, hCa, hDecCk, ?_⟩, hProg, hMPool, hMDep, hMAsset,
                        ?_, ?_, hCkSeq, hCkRoot⟩
                      · rw [hMPool]; exact hMaB
                      · rw [hMPool]; exact hCkM
                      · rw [hMDep]; exact hCkDep

/-! ## 2. Payout binding (census M-F2-7) -/

private theorem nat_eq_of_m31_cast_eq {a b : Nat}
    (ha : a < 2147483647) (hb : b < 2147483647)
    (h : (a : AspisV8R15.ExactTowerBase.M31Exact) = (b : AspisV8R15.ExactTowerBase.M31Exact)) :
    a = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  have h1 : a % AspisV8R15.ExactTowerBase.P = a := Nat.mod_eq_of_lt ha
  have h2 : b % AspisV8R15.ExactTowerBase.P = b := Nat.mod_eq_of_lt hb
  rw [h1, h2] at hv
  exact hv

/-- **Main M-F2-7 Payout Binding Theorem (`payout_binding_of_debit`)**:
Whenever a committed Pool instruction root `e = .call ix accounts sg b a ok body` debits a
native SOL vault `vaultKey` (under `NativeVaultShape pool (e.pre vaultKey)`), its verifier CPI
appears in `runs` (`OracleTerminalVerifierCall`), and the campaign avoids `rustFails`, the
extractor recovers `(decoded, w)` from that campaign submission satisfying the full
`BoundNativePayoutWitness` predicate: destination account, withdrawal amount, fee payout account,
fee amount, exact vault debit, integer conservation `< 2^30`, Pool program ID, master pool address,
deployment domain, asset ID, checkpoint anchor root, and nullifier all match. -/
theorem payout_binding_of_debit
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State)
    (dc : DataCells) (lc : LamportCells)
    (env : InvocationSyscalls7)
    (pool vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hProg : ix.program_id = pool)
    (hSucc : (Execution21.call ix accounts sg b a ok body).RootSuccess)
    (hProc : processAt7V (oracleSpec dc lc H).host env pool accounts ix.data.slice = .ok (.Ok ()))
    (bundleS : FaithfulPoolVaultBundleS (sp := oracleSpec dc lc H) env pool vaultKey rentMin
      accounts ix.data.slice (.call ix accounts sg b a ok body))
    (hTake : ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
    (hShape : NativeVaultShape pool ((Execution21.call ix accounts sg b a ok body).pre vaultKey))
    (hDebit : ((Execution21.call ix accounts sg b a ok body).post vaultKey).copied_lamports.val <
      ((Execution21.call ix accounts sg b a ok body).pre vaultKey).copied_lamports.val)
    (hSub : ∃ r ∈ runs, OracleTerminalVerifierCall H pool accounts ix.data.slice r.context)
    (hShadow : ∀ r ∈ runs, r.reply = rustVerdict H r.context)
    (hNoFail : ¬ AspisBlitzRustEmb.rustFails D d runs coins) :
    BoundNativePayoutWitness D d pool vaultKey runs coins (.call ix accounts sg b a ok body) := by
  let root : Execution21 := .call ix accounts sg b a ok body
  obtain ⟨inputs, hLoad, hNat, hPaid⟩ :=
    terminal_debit_paid env pool vaultKey rentMin accounts ix.data.slice root
      hSucc hProc bundleS hTake hShape hDebit
  obtain ⟨hMaCa, hProgBytes, hMPool, hMDep, hMAsset, hCkM, hCkDep, hCkSeq, hCkRoot⟩ :=
    load_terminal_inputs_full_extract pool accounts ix.data.slice inputs hLoad
  obtain ⟨r, hrMem, hCall⟩ := hSub
  obtain ⟨inputs', requestBytes, bytes, hLoad', hEnc, hData, hStage⟩ := hCall
  have hInpEq : inputs' = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst inputs'
  obtain ⟨hVerd, _, himg⟩ :=
    stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
  have hReply : r.reply = true := (hShadow r hrMem).trans hVerd
  -- Extractor succeeds on `(r, coins)` because `¬ rustFails`.
  have hNotNode : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins :=
    fun hf => hNoFail ⟨r, hrMem, hf⟩
  have hExtNe : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
      coins ≠ none := by
    intro hNone
    exact hNotNode ⟨hReply, hNone⟩
  cases hExt : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
      coins with
  | none => exact absurd hExt hExtNe
  | some w =>
    obtain ⟨decoded, hParse, hRspend⟩ := extractWords_some_valid _ _ coins w hExt
    have hReqSub : RequestSubmittedAt H inputs.request r.context :=
      ⟨requestBytes, bytes, hEnc, hData, hStage⟩
    have hCore : CoreAgree decoded (terminalInputsToPublic inputs) :=
      decoded_coreAgree H inputs r.context hReqSub (callerImage d r.context) decoded himg hParse
    obtain ⟨hVar, hAnc, hNul, hAss, _hRec, _hChg, hWA, hDest, hPoolEq, hDepEq, hFeeEq, hFeePayEq⟩ := hCore
    have hPoolMatch : decoded.pool = bytes32List inputs.master.identity.pool := by
      rw [hPoolEq, hMPool]
      unfold terminalInputsToPublic terminalPoolBytes bytes32List
      cases inputs.request.public <;> rfl
    have hDepMatch : decoded.deploymentDomain = bytes32List inputs.master.identity.deployment_domain := by
      rw [hDepEq, hMDep]
      unfold terminalInputsToPublic terminalDeploymentDomain bytes32List
      cases inputs.request.public <;> rfl
    have hAssetMatch : decoded.assetId = m31ToExact inputs.master.identity.asset_id := by
      rw [hAss, hMAsset]
      unfold terminalInputsToPublic terminalAssetId
      cases inputs.request.public <;> rfl
    have hAnchorMatch : decoded.anchor = digest12ToM31 inputs.checkpoint.global_root := by
      rw [hAnc, hCkRoot]
      exact terminalInputsToPublic_anchor inputs
    have hNullMatch : decoded.nullifier = digest12ToM31 (terminalNullifier inputs.request) := by
      rw [hNul]
      unfold terminalInputsToPublic terminalNullifier
      cases inputs.request.public <;> rfl
    refine ⟨hProg, r, inputs, decoded, w, hrMem, hReply, hParse, hExt, hRspend, hLoad, hNat,
      hMaCa, hProgBytes, hMPool, hMDep, hMAsset, hCkM, hCkDep, hCkSeq, hCkRoot,
      hPoolMatch, hDepMatch, hAssetMatch, hAnchorMatch, hNullMatch, ?_⟩
    rcases hPaid with ⟨pub, dest, hPub, hExDb, hCredDest, hFeeCase⟩ | ⟨pub, payout, hPub, hExDb, hCredPay⟩
    · -- Withdrawal case (with or without relayer fee)
      have hDecVar : decoded.variant = .withdrawal := by
        rw [hVar]; unfold terminalInputsToPublic; rw [hPub]
      have hDecDest : decoded.destination = some (bytes32List pub.destination_token_account) := by
        rw [hDest]; unfold terminalInputsToPublic; rw [hPub]; rfl
      have hDecWA : decoded.withdrawalAmount = some (m31ToExact pub.amount) := by
        rw [hWA]; unfold terminalInputsToPublic; rw [hPub]
      have hDecFee : decoded.fee_amount.val = pub.fee_amount.val := by
        have hf : decoded.fee_amount = ⟨pub.fee_amount.val, pub.fee_amount.hBounds⟩ := by
          rw [hFeeEq]; unfold terminalInputsToPublic; rw [hPub]
        exact congrArg Fin.val hf
      have hDecFeePay : decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account := by
        rw [hFeePayEq]; unfold terminalInputsToPublic; rw [hPub]; rfl
      -- Prove `w.outputValue.val = pub.amount.val` using canonical M31 bound from `emitted_withdrawal_decoded_eq`.
      have hCanonAmt : pub.amount.val < 2147483647 := by
        obtain ⟨s0, pub0, proof0, hci0, _⟩ :=
          AspisBlitzRustConvW5.entry_caller_inputs (finish (dig H))
            r.context.program_id r.context.accounts r.context.data r.context.current_slot bytes hStage
        obtain ⟨validated, hval_v, hs0, hpub_v⟩ := callerInputs_validate_eq r.context s0 pub0 proof0 hci0
        subst hs0
        obtain ⟨req_v, auth, scanned, _, hdec_v, _, hrecon, _⟩ :=
          AspisRefine.Adapter.validate_asq8_success r.context.program_id r.context.accounts r.context.data
            r.context.current_slot validated hval_v
        have hstmt_eq :=
          AspisRefine.Adapter.reconstruct_asq8_statement_success req_v auth scanned.candidate_afterstate
            validated.statement hrecon
        unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq
        have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request :=
          AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs.request requestBytes
            r.context.data req_v hEnc hData hdec_v
        obtain ⟨s', pub', proof', hci', hinput_img⟩ := himg
        obtain ⟨val', hval', hs', hpub'⟩ := callerInputs_validate_eq _ s' pub' proof' hci'
        have hval_eq : val' = validated :=
          core.result.Result.Ok.inj (Result.ok_injective (hval'.symm.trans hval_v))
        subst hval_eq; subst hs'
        have hpub'_eq : pub' = pub0 := Result.ok_injective (hpub'.symm.trans hpub_v)
        subst hpub'_eq
        cases hrv : req_v.public with
        | PrivateTransfer pv =>
          have hcontra : inputs.request.public = .PrivateTransfer (poolPoolV1PrivateTransferPublicV1 pv) := by
            rw [← hreq_map]; simp [poolPoolV1PairForestTerminalRequestV1, poolPoolV1PairForestTerminalPaymentV1, hrv]
          rw [hPub] at hcontra; cases hcontra
        | Withdrawal pv =>
          have hpw : poolPoolV1WithdrawalPublicV1 pv = pub := by
            have heq : inputs.request.public = .Withdrawal (poolPoolV1WithdrawalPublicV1 pv) := by
              rw [← hreq_map]; simp [poolPoolV1PairForestTerminalRequestV1, poolPoolV1PairForestTerminalPaymentV1, hrv]
            rw [hPub] at heq; cases heq; rfl
          rw [hrv] at hstmt_eq
          have hpub_eq : pub' = .Withdrawal pv
              (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
            rw [hstmt_eq] at hpub_v
            simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
            exact (Result.ok_injective hpub_v).symm
          rw [hpub_eq] at hinput_img
          obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
          have hParse' : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded := by
            rw [← hstmt_mpub]; exact hParse
          have hc := (emitted_withdrawal_decoded_eq pv _ mpub decoded habs hParse').2
          have hAmtEq : pub.amount = pv.amount := by rw [← hpw]; rfl
          rw [hAmtEq]; exact hc
      have hOutEq : w.outputValue.val = pub.amount.val := by
        have hvout := hRspend.2.2.2.2.1
        unfold SpendRelation.variantOutput at hvout
        rw [hDecVar, hDecWA] at hvout
        have hM31Eq : (w.outputValue.val : AspisV8R15.ExactTowerBase.M31Exact) =
            (pub.amount.val : AspisV8R15.ExactTowerBase.M31Exact) := (Option.some.inj hvout).symm
        have hOutLt : w.outputValue.val < 2147483647 := by have := w.outputValue.isLt; omega
        exact nat_eq_of_m31_cast_eq hOutLt hCanonAmt hM31Eq
      have hCons : w.inputValue.val = pub.amount.val + w.changeValue.val + pub.fee_amount.val := by
        have hb := hRspend.2.2.1
        rw [hOutEq, hDecFee] at hb
        exact hb
      refine Or.inl ⟨pub, dest, hPub, hDecVar, ?_, hCredDest, hDecDest, hOutEq, hDecFee, hDecFeePay, hFeeCase, hCons⟩
      rw [hOutEq, hDecFee]
      exact hExDb
    · -- PrivateTransfer with relayer fee case
      have hDecVar : decoded.variant = .privateTransfer := by
        rw [hVar]; unfold terminalInputsToPublic; rw [hPub]
      have hDecDest : decoded.destination = none := by
        rw [hDest]; unfold terminalInputsToPublic; rw [hPub]
      have hDecWA : decoded.withdrawalAmount = none := by
        rw [hWA]; unfold terminalInputsToPublic; rw [hPub]
      have hDecFee : decoded.fee_amount.val = pub.fee_amount.val := by
        have hf : decoded.fee_amount = ⟨pub.fee_amount.val, pub.fee_amount.hBounds⟩ := by
          rw [hFeeEq]; unfold terminalInputsToPublic; rw [hPub]
        exact congrArg Fin.val hf
      have hDecFeePay : decoded.fee_payout_token_account = bytes32Fn pub.fee_payout_token_account := by
        rw [hFeePayEq]; unfold terminalInputsToPublic; rw [hPub]; rfl
      have hCons : w.inputValue.val = w.outputValue.val + w.changeValue.val + pub.fee_amount.val := by
        have hb := hRspend.2.2.1
        rw [hDecFee] at hb
        exact hb
      refine Or.inr ⟨pub, payout, hPub, hDecVar, hDecDest, hDecWA, ?_, hCredPay, hDecFee, hDecFeePay, hCons⟩
      rw [hDecFee]
      exact hExDb

/-! ## 3. Root-history membership on `PathLedger` (outside `BadExtractV`) -/

/-- Whenever a sample `(H, coins)` avoids `BadExtractV`, every cleanly initialized master
`L : Reached.PathLedger` observed on `ts H` satisfies `AllTerminalAnchorsInRootHistory`
(every committed terminal targeting `L.masterBytes` anchors to a prior historical root in
`L.ckTable`) AND every projected terminal event has an extracted valid `SpendRelationCore` witness. -/
theorem unauthenticated_root_history_imp_badExtract
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hBad : UnauthenticatedRootHistory D d ContractAny adv kV dc lc cellBytes1 refBytes
      borrow deref pool token system cellBytes cellLamports ts H coins) :
    BadExtractV D d adv kV H coins := by
  by_contra hNoBad
  obtain ⟨L, _, hFail⟩ := hBad
  rcases hFail with hNoAnc | ⟨pos, hPos, laneId, pub, hEv, hNoW⟩
  · apply hNoAnc
    have hGood : ∃ c, ¬ BadExtractV D d adv kV H c := ⟨coins, hNoBad⟩
    have hCkEq : L.ckTable ContractAny borrow deref H =
        f16CheckpointTableSZ (oracleSpec dc lc H) (L.hF16.toF16 ContractAny borrow deref hGood) := by
      unfold Reached.PathLedger.ckTable
      exact dite_eq_left hGood
    have hSpec := Classical.choose_spec
      ((checkpoint_tree_sequence_invariant_boundSZ (sp := oracleSpec dc lc H))
        (L.hF16.toF16 ContractAny borrow deref hGood))
    intro i hi hComm j hj ix infos sg b a ok body inputs hGet hProg hLoad hMaster
    rw [hCkEq]
    exact hSpec i hi hComm j hj ix infos sg b a ok body inputs hGet hProg hLoad hMaster
  · exact hNoW (L.covers ContractAny borrow deref coins hNoBad pos hPos laneId pub hEv)

/-! ## 4. Same-note double-spend reduction (needs `SeqPoseidon2Collision` only, no zero-preimage) -/

private theorem mem_seqNotePreimages_input'
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    {i : Nat} {hi : i < events.length} {lane : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal lane pub) (hW : extW i = some w) :
    (⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩ : NotePreimage) ∈ seqNotePreimages events extW := by
  unfold seqNotePreimages
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  cases hv : pub.variant <;> simp [hv]

private theorem ledgerNullifiers_eq_range_flatMap' (events : List LedgerEvent) :
    ledgerNullifiers events =
      (List.range events.length).flatMap (fun i =>
        match (events[i]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) => [pub.nullifier]
        | _ => []) := by
  unfold ledgerNullifiers
  have haux : ∀ (l : List LedgerEvent),
      l.filterMap (fun e => match e with | LedgerEvent.terminal _ pub => some pub.nullifier | _ => none) =
      (List.range l.length).flatMap (fun i =>
        match (l[i]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) => [pub.nullifier]
        | _ => []) := by
    intro l
    induction l with
    | nil => simp
    | cons e es ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [← ih]
      cases e <;> simp
  exact haux events

private theorem nullifiers_distinct_indices'
    {events : List LedgerEvent} (hNd : (ledgerNullifiers events).Nodup)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length)
    {l1 l2 : Fin 8} {pub1 pub2 : R0P.Public M31}
    (h1 : events[i]'hi = .terminal l1 pub1) (h2 : events[j]'hj = .terminal l2 pub2)
    (hNe : i ≠ j) : pub1.nullifier ≠ pub2.nullifier := by
  rw [ledgerNullifiers_eq_range_flatMap'] at hNd
  have haux : ∀ (l : List Nat), l.Nodup →
      (l.flatMap fun k => match (events[k]? : Option LedgerEvent) with
        | some (LedgerEvent.terminal _ pub) => [pub.nullifier] | _ => []).Nodup →
      ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
        ∀ (hi : i < events.length) (hj : j < events.length) l1 l2 pub1 pub2,
          events[i]'hi = .terminal l1 pub1 → events[j]'hj = .terminal l2 pub2 →
          pub1.nullifier ≠ pub2.nullifier := by
    intro l hNdL hNdMap
    induction l with
    | nil => intro _ hi; cases hi
    | cons k ks ih =>
      rcases List.nodup_cons.mp hNdL with ⟨_, hNdKs⟩
      simp only [List.flatMap_cons] at hNdMap
      have hNdTail : (ks.flatMap fun m => match (events[m]? : Option LedgerEvent) with
          | some (LedgerEvent.terminal _ pub) => [pub.nullifier] | _ => []).Nodup := by
        cases hEk : events[k]? with
        | none => simpa [hEk] using hNdMap
        | some ev =>
          cases ev <;> simp [hEk] at hNdMap
          · exact hNdMap
          · exact hNdMap
          · exact hNdMap.2
      intro i hiMem j hjMem hNeIJ hi hj l1 l2 pub1 pub2 hEv1 hEv2
      rcases List.mem_cons.mp hiMem with rfl | hiKs <;> rcases List.mem_cons.mp hjMem with rfl | hjKs
      · exact (hNeIJ rfl).elim
      · rw [List.getElem?_eq_getElem hi, hEv1] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨j, hjKs, ?_⟩
        rw [List.getElem?_eq_getElem hj, hEv2, hEq]; simp
      · rw [List.getElem?_eq_getElem hj, hEv2] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨i, hiKs, ?_⟩
        rw [List.getElem?_eq_getElem hi, hEv1, ← hEq]; simp
      · exact ih hNdKs hNdTail i hiKs j hjKs hNeIJ hi hj l1 l2 pub1 pub2 hEv1 hEv2
  exact haux (List.range events.length) List.nodup_range hNd i (List.mem_range.mpr hi)
    j (List.mem_range.mpr hj) hNe hi hj l1 l2 pub1 pub2 h1 h2

private theorem mem_seqSpendSks_terminal'
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    {i : Nat} {hi : i < events.length} {lane : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal lane pub) (hW : extW i = some w) :
    w.sk ∈ seqSpendSks events extW := by
  unfold seqSpendSks
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  simp

private theorem flatMap_opt_nodup_of_inj {α : Type} (n : Nat) (f : Nat → Option α)
    (hInj : ∀ i j, i < n → j < n → ∀ a b, f i = some a → f j = some b → a = b → i = j) :
    ((List.range n).flatMap (fun i => (f i).toList)).Nodup := by
  have haux : ∀ (l : List Nat), l.Nodup → (∀ k ∈ l, k < n) →
      (l.flatMap (fun i => (f i).toList)).Nodup := by
    intro l hNd hLt
    induction l with
    | nil => simp
    | cons k ks ih =>
      rcases List.nodup_cons.mp hNd with ⟨hkNot, hNdKs⟩
      have hTail := ih hNdKs (fun m hm => hLt m (List.mem_cons_of_mem _ hm))
      simp only [List.flatMap_cons]
      cases hfk : f k with
      | none => simpa using hTail
      | some a =>
        simp only [Option.toList_some, List.singleton_append, List.nodup_cons]
        refine ⟨?_, hTail⟩
        intro hMem
        obtain ⟨j, hjKs, hIn⟩ := List.mem_flatMap.mp hMem
        cases hfj : f j with
        | none => rw [hfj] at hIn; simp at hIn
        | some b =>
          rw [hfj] at hIn
          simp only [Option.toList_some, List.mem_singleton] at hIn
          have hEq := hInj k j (hLt k List.mem_cons_self) (hLt j (List.mem_cons_of_mem _ hjKs)) a b hfk hfj hIn
          exact hkNot (hEq ▸ hjKs)
  exact haux (List.range n) List.nodup_range (fun _ hm => List.mem_range.mp hm)

/-- Direct version of `UtxoConservation.spentNotes_nodup` requiring only `¬ SeqPoseidon2Collision`
(no `SeqNoteCommitmentZeroPreimage` and no `hAuthenticAnchors`). -/
theorem spentNotes_nodup_of_no_p2coll
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (hSpendValid : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : R0P.Public M31),
      events[i]'hi = .terminal laneId pub →
      ∃ w, extW i = some w ∧ SpendRelationCore pub w)
    (hNullNodup : (ledgerNullifiers events).Nodup)
    (hNoColl : ¬ SeqPoseidon2Collision events extW) :
    (spentNotesList events extW).Nodup := by
  have hNoNote : ¬ SeqNoteCommitmentCollision events extW := fun h => hNoColl (Or.inr (Or.inl h))
  have hNoOwner : ¬ SeqOwnerKeyCollision events extW := fun h => hNoColl (Or.inr (Or.inr h))
  let f : Nat → Option (DigestM31 × Nat) := fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (LedgerEvent.terminal _ pub) =>
        match extW i with
        | some w => some (inputCommitment pub w, w.inputValue.val)
        | none => none
    | _ => none
  have hListEq : spentNotesList events extW =
      (List.range events.length).flatMap (fun i => (f i).toList) := by
    unfold spentNotesList
    apply congrArg (fun g => (List.range events.length).flatMap g)
    funext i
    simp only [f]
    cases (events[i]? : Option LedgerEvent) with
    | none => rfl
    | some ev =>
      cases ev <;> try rfl
      cases extW i <;> rfl
  rw [hListEq]
  have hInj : ∀ i j, i < events.length → j < events.length → ∀ a b : DigestM31 × Nat,
      f i = some a → f j = some b → a = b → i = j := by
    intro i j hi hj a b hfi hfj hab
    by_contra hNe
    simp only [f, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hfi hfj
    cases hEi : events[i]'hi with
    | deposit _ _ _ _ _ => rw [hEi] at hfi; cases hfi
    | checkpoint _ => rw [hEi] at hfi; cases hfi
    | terminal l1 pub1 =>
      rw [hEi] at hfi
      cases hWi : extW i with
      | none => rw [hWi] at hfi; cases hfi
      | some w1 =>
        rw [hWi] at hfi
        have ha : a = (inputCommitment pub1 w1, w1.inputValue.val) := (Option.some.inj hfi).symm
        cases hEj : events[j]'hj with
        | deposit _ _ _ _ _ => rw [hEj] at hfj; cases hfj
        | checkpoint _ => rw [hEj] at hfj; cases hfj
        | terminal l2 pub2 =>
          rw [hEj] at hfj
          cases hWj : extW j with
          | none => rw [hWj] at hfj; cases hfj
          | some w2 =>
            rw [hWj] at hfj
            have hb : b = (inputCommitment pub2 w2, w2.inputValue.val) := (Option.some.inj hfj).symm
            have hCommEq : inputCommitment pub1 w1 = inputCommitment pub2 w2 := by
              rw [ha, hb] at hab; exact congrArg Prod.fst hab
            obtain ⟨w1', hW1', hR1⟩ := hSpendValid i hi l1 pub1 hEi
            obtain ⟨w2', hW2', hR2⟩ := hSpendValid j hj l2 pub2 hEj
            rcases Option.some.inj (hWi.symm.trans hW1') with rfl
            rcases Option.some.inj (hWj.symm.trans hW2') with rfl
            have hPre1 := mem_seqNotePreimages_input' hEi hWi
            have hPre2 := mem_seqNotePreimages_input' hEj hWj
            have hOwnerAndSalt : ownerKey w1.sk = ownerKey w2.sk ∧ w1.salt = w2.salt := by
              by_contra hNeg
              apply hNoNote
              refine ⟨⟨ownerKey w1.sk, w1.inputValue, pub1.assetId, w1.salt⟩, hPre1,
                      ⟨ownerKey w2.sk, w2.inputValue, pub2.assetId, w2.salt⟩, hPre2, ?_, hCommEq⟩
              by_cases ho : ownerKey w1.sk = ownerKey w2.sk
              · exact Or.inr (Or.inr (Or.inr fun hs => hNeg ⟨ho, hs⟩))
              · exact Or.inl ho
            have hSkEq : w1.sk = w2.sk := by
              by_contra hSkNe
              exact hNoOwner ⟨w1.sk, mem_seqSpendSks_terminal' hEi hWi,
                              w2.sk, mem_seqSpendSks_terminal' hEj hWj, hSkNe, hOwnerAndSalt.1⟩
            have hNfEq : pub1.nullifier = pub2.nullifier := by
              rw [hR1.2.1.nullifier, hR2.2.1.nullifier, hSkEq, hOwnerAndSalt.2]
            exact nullifiers_distinct_indices' hNullNodup hi hj hEi hEj hNe hNfEq
  exact flatMap_opt_nodup_of_inj events.length f hInj

/-- Pointwise reduction for `SameNoteDoubleSpend`: given M-F1-5's per-master nullifier uniqueness
and `¬ BadExtractV`, any same-note double spend on a tracked `PathLedger` produces an explicit
`SeqPoseidon2Collision` on that ledger. -/
theorem same_note_double_spend_imp_p2coll
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hNodup : ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup)
    (hNoBad : ¬ BadExtractV D d adv kV H coins)
    (hSame : SameNoteDoubleSpend D d ContractAny adv kV dc lc cellBytes1 refBytes
      borrow deref pool token system cellBytes cellLamports ts H coins) :
    ∃ (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports H),
      (∃ pre, ts H = pre ++ (L.initTx :: L.rest)) ∧
      SeqPoseidon2Collision (L.events ContractAny borrow deref H)
        (extWOf D d adv kV (L.events ContractAny borrow deref) H coins) := by
  obtain ⟨L, ⟨pre, hPre⟩, hNotNodup⟩ := hSame
  refine ⟨L, ⟨pre, hPre⟩, ?_⟩
  by_contra hNoColl
  apply hNotNodup
  have hGood : ∃ c, ¬ BadExtractV D d adv kV H c := ⟨coins, hNoBad⟩
  have hF16 := L.hF16.toF16 ContractAny borrow deref hGood
  have hNdSuffix : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
      pool L.master (L.initTx :: L.rest)).Nodup := by
    have h := hNodup L.master
    rw [hPre] at h
    exact nodup_forMaster_suffix pool L.master pre (L.initTx :: L.rest) h
  have hNullNodup : (ledgerNullifiers (L.events ContractAny borrow deref H)).Nodup :=
    pool_nullifiers_nodup_refines_forMaster pool L.master L.masterBytes hF16.bytesRow
      hF16.hMasterBytes (L.ckTable ContractAny borrow deref H) (L.initTx :: L.rest) hNdSuffix
  exact spentNotes_nodup_of_no_p2coll
    (L.covers ContractAny borrow deref coins hNoBad) hNullNodup hNoColl

#print axioms validate_request_full_extract
#print axioms load_terminal_inputs_full_extract
#print axioms payout_binding_of_debit
#print axioms unauthenticated_root_history_imp_badExtract
#print axioms spentNotes_nodup_of_no_p2coll
#print axioms same_note_double_spend_imp_p2coll

end AspisE2E.TheoremA
