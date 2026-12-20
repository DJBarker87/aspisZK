import E2EPortH13Final
import E2ELaneBytesCarried
import AspisMarkerPrepareFold33

/-!
# E2EPortHG4 — Discharge of G4 (`TerminalRootAppendSoundS` at world `H`) from the adopted row `carrierFaithfulAt`

TARGET: landing `1fe32599635` + asm-glue `18b083f6a59` + f16-hparam `fa0e6ea0913` + e2e-close
`373f4f1abf5` + f16-porth `cea6379772e`; QUICK prover translation, 32-bit wasm page; Pool
translation `AspisX2`, verifier translation `AspisX1`.  Branch `codex/f16-porth-20261210`
(job gm-q1porth2).

Contents:

1. **Adopted row `carrierFaithfulAt`** (verbatim from `archive/codex/lbs-row-20261210`,
   `docs/end-to-end/LANE-BYTES-SHARED-ROW.md` §2, adopted by the owner 10 Dec 2026 ~07:35 UTC):
   pinned to the forward run's own prepare log prefix `l1` and verifier CPI `cpiInfos` (`i < 7`,
   `KeyUntouched l1 a.key`).
2. **All four obligations of `LANE-BYTES-SHARED-ROW.md` §7 proved from source + adopted rows**:
   * `s2Entry_domain_of_snapshot_data`: `S2Entry.domain a3` follows from `owned.snapshot a3 ... = .ok o3`
     and `OwnedAccount.data o3 = .ok (.Ok b)` (the deferred-error branch cannot produce `.Ok b`).
   * `prepareTrace_lane_keyUntouched`: `KeyUntouched l1 ai2.key` follows from `prepareTrace` via
     `spend_layout_checks` (`require_unique_accounts infos = .ok (.Ok ())`, indices `0, marker, payer,
     system ≠ 2`), `marker_creation_result`, `seed_creation_log` (every CPI in `l1` passes
     `[payer, marker, master, system]`), and `unique_accounts_disjoint`.
   * `verifyTraceS_oracle_call_lane`: from `verifyTraceS (oracleSpec dc lc H)` + `metas` + `clone`,
     extracts the unique `RootCallCtx` context `c`, `cpiInfos`, `ai2 = infos[2]`, `cpiInfos[3] = ai2`,
     `paymentOwnedEntry (paymentCpiEntry dc lc cpiInfos) = .ok (c.accounts, c.current_slot)`, and
     `VerifiedCallAt H inputs verified c`.
   * `sharedLane_of_carrierFaithfulAt`: composes the above with `auth_lane_bytes` and sixth-pass
     `laneBytesShared_of_carried_rows` to derive `SharedLane infos c`.
3. **G4 proved (`terminalRootAppendSoundS_of_carrierFaithfulAt`)**: on the good event
   `∃ coins, ¬ BadExtractV D d adv kV H coins`, derives `TerminalRootAppendSoundS (oracleSpec dc lc H)`
   from adopted rows (`ContractAny`, `eqRow`, `clone`, `metas`, `carried`, `borrow`, `deref`,
   `carrierFaithfulAt` pinned to the root's own `(l1, cpiInfos)`) plus the identification premise
   `RootCallIdentifiedAt` for the root's own `env`.
4. **G4-free, zero-real-host headline (`e2e_funds_theorem_native_porth2_noG4`)**: replaces G4
   (`TerminalRootAppendSoundS`) in `F16SequenceHypsS` and drops the unused `hAppend` from `RootClassE2ES`,
   keeping ZERO real-host premises, ZERO acceptance premises in `hIdent`, and ZERO G4 premises, with the
   exact same conclusion and bound `e2eBoundSlack Q Q_P K`.

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

/-! ## 1. Adopted row `carrierFaithfulAt` (owner 10 Dec 2026 ~07:35 UTC) -/

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2

/-- The log entry mentions the account with key `k` as a Pool CPI account or as a boundary write target. -/
def Entry.mentionsKey {R : Type} (k : solana_pubkey.Pubkey) : Entry R → Prop
  | .pool p => ∃ a ∈ p.infos.val, a.key = k
  | .verifier (.invoke_for_return_data _ _ _ infos _) => ∃ a ∈ infos.val, a.key = k
  | .WRITE acct _ _ _ _ => acct.key = k

/-- Nothing in the log prefix `pre` touched the account with key `k`. -/
def KeyUntouched {R : Type} (pre : List (Entry R)) (k : solana_pubkey.Pubkey) : Prop :=
  ∀ e ∈ pre, ¬ e.mentionsKey k

/-- Adopted runtime row `carrierFaithfulAt` (owner 10 Dec 2026 ~07:35 UTC,
`docs/end-to-end/LANE-BYTES-SHARED-ROW.md` §2): for the seven accounts of the run's own verifier CPI
whose keys were untouched earlier in the step (`pre`), the verifier-side cell interpretation `cellBytes1`
at `dc a.data` agrees with the Pool-side cell interpretation `cellBytes2` at `a.data`. -/
def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.carrierFaithfulAt
    (dc : AspisRefine.Payment.DataCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellBytes2 : AspisX2.PoolCellBytes)
    {R : Type} (pre : List (Entry R))
    (infos : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ (i : Usize) (a : solana_account_info.AccountInfo),
    i.val < 7 →
    Slice.index_usize infos i = .ok a →
    KeyUntouched pre a.key →
    cellBytes1 (dc a.data) = cellBytes2 a.data

end AspisRefine.Pool.Combined30

namespace AspisE2E.PortH.G4

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisE2E.LaneBytesCarried AspisE2E.F16HostParam
open AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody
open AspisE2E.Assembly.DS AspisE2E.Assembly AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.Accept
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS
open AspisE2E.LeafTreeCore.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS
open AspisSequenceInvariants.PoolSeq4.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Class.PortS AspisE2E.AsmGlue.Custody.PortS AspisE2E.AsmGlue.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS
open AspisE2E.PoolCostF.PortS

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 2. Obligation 1: `S2Entry.domain a3` from successful `snapshot` and `OwnedAccount.data` -/

theorem s2Entry_domain_of_snapshot_data
    (a : AspisX1.solana_account_info.AccountInfo) (l1 l2 : Usize)
    (oa : AspisX1.r1_pool_adapter.owned.OwnedAccount) (b : Slice U8)
    (hs : AspisX1.r1_pool_adapter.owned.snapshot a l1 l2 = .ok oa)
    (hd : AspisX1.r1_pool_adapter.owned.OwnedAccount.data oa = .ok (.Ok b)) :
    AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a := by
  unfold AspisX1.r1_pool_adapter.owned.snapshot at hs
  obtain ⟨⟨r, rel⟩, hbr, hs⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hs
  cases r with
  | Ok guard => exact ⟨guard, rel, hbr⟩
  | Err e =>
    dsimp only [Aeneas.Std.uncurry] at hs
    obtain ⟨_, _, hs⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hs
    have hoa := Result.ok_injective hs
    subst hoa
    unfold AspisX1.r1_pool_adapter.owned.OwnedAccount.data at hd
    obtain ⟨_, _, hd⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hd
    cases Result.ok_injective hd

/-! ## 3. Obligation 4: `KeyUntouched l1 ai2.key` from `prepareTrace` + `eqRow` + `clone` -/

private theorem small_layout_add_g4 (x y : Usize) (h : x.val + y.val ≤ 32) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  have hs : 32 < Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by simpa using (show x.val + y.val < Usize.size by omega))

/-- Supplements `spend_layout_checks` with `system_program_index = marker_index + 2`. -/
theorem spend_layout_system_index
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hasFee is_native hints =
      .ok (.Ok layout)) :
    layout.system_program_index.val = layout.marker_index.val + 2 := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift, bind_ok] at h
  layout_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact small_layout_add_g4 _ _ (by simp)

private theorem seedCreationInfos_mem (payer account base system a : solana_account_info.AccountInfo)
    (h : a ∈ (seedCreationInfos payer account base system).val) :
    a = payer ∨ a = account ∨ a = base ∨ a = system := by
  unfold seedCreationInfos at h
  simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

private theorem loggedSeedCalls_untouched {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (r0 r1 : R) (copy : account_write.AccountCopyV1) (calls : List (CallRecord R))
    (trace : LoggedSeedCalls inst payer account base system seed size owner seeds r0 copy r1 calls)
    (k : solana_pubkey.Pubkey)
    (hp : k ≠ payer.key) (ha : k ≠ account.key) (hb : k ≠ base.key) (hs : k ≠ system.key) :
    KeyUntouched (calls.map Entry.pool) k := by
  have hInfo : ∀ a ∈ (seedCreationInfos payer account base system).val, a.key ≠ k := by
    intro a hmem hEq
    rcases seedCreationInfos_mem payer account base system a hmem with rfl | rfl | rfl | rfl
    · exact hp hEq.symm
    · exact ha hEq.symm
    · exact hb hEq.symm
    · exact hs hEq.symm
  cases trace with
  | create _ _ _ _ _ _ =>
    intro e he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    rintro ⟨a, hmem, hEq⟩
    exact hInfo a hmem hEq
  | allocate _ _ _ _ _ _ _ _ _ =>
    intro e he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (rintro ⟨a, hmem, hEq⟩; exact hInfo a hmem hEq)
  | fundAllocate _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro e he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> (rintro ⟨a, hmem, hEq⟩; exact hInfo a hmem hEq)

/-- **Guard proof (`KeyUntouched l1 ai2.key`)**: the prepare stage of a terminal Pool call never touches
the lane account `accounts[2]`, because `plan_pair_forest_spend_layout_v1` enforces `require_unique_accounts`
and `create_pair_forest_nullifier_marker_if_needed_v1` passes only `[payer, marker, master, system]`
(indices `0, 4..7 ≠ 2`). -/
theorem prepareTrace_lane_keyUntouched
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (rt1 : Unit) (l1 : List (Entry Unit))
    (hPrep : prepareTrace solana pool accounts inputs rent () [] =
      .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1))
    (ai2 : solana_account_info.AccountInfo)
    (hLane : Slice.index_usize accounts 2#usize = .ok ai2) :
    KeyUntouched l1 ai2.key := by
  unfold prepareTrace at hPrep
  obtain ⟨calls, hCall, hMap⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hPrep
  simp only [List.nil_append] at hMap
  subst hMap
  -- Unfold `prepare_terminal_marker_v1` down to `plan_pair_forest_spend_layout_v1` and `create_pair_forest_nullifier_marker_if_needed_v1`
  unfold pair_forest.prepare_terminal_marker_v1 at hCall
  obtain ⟨masterAcc, hMaster, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
  obtain ⟨isN, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
  obtain ⟨rLay, hLay, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
  obtain ⟨cfLay, hcfLay, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
  cases cfLay with
  | Break _ =>
    obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
    subst hOk
    exact False.elim (from_residual_not_ok _ _ _ hrE)
  | Continue lay =>
    rw [try_branch_continue_inv rLay lay hcfLay] at hLay
    obtain ⟨payerAcc, hPayer, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    obtain ⟨sysAcc, hSys, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    obtain ⟨r1, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    obtain ⟨cf1, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    cases cf1 with
    | Break _ =>
      obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
      have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue _ =>
      obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
      obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
      obtain ⟨cf2, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
      cases cf2 with
      | Break _ =>
        obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨markerAcc, hMarker, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        obtain ⟨cf3, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
        cases cf3 with
        | Break _ =>
          obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue planned =>
          obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          obtain ⟨cf4, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          cases cf4 with
          | Break _ =>
            obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
            have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue _ =>
            obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
            obtain ⟨cf5, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
            cases cf5 with
            | Break _ =>
              obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
              have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
              subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
            | Continue _ =>
              obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
              obtain ⟨_, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
              obtain ⟨seeds, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
              obtain ⟨⟨r6, rtOut⟩, hCreate, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
              dsimp only [Aeneas.Std.uncurry] at hCall
              obtain ⟨cf6, hcf6, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
              cases cf6 with
              | Break _ =>
                obtain ⟨rE, hrE, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
                have hOk : rE = .Ok (layout, marker, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hCall)
                subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
              | Continue val4 =>
                rcases val4 with ⟨readyM, createdLen⟩
                dsimp only at hCall
                have hEq := Result.ok_injective hCall
                have hLayEq : lay = layout := by
                  have h1 := core.result.Result.Ok.inj (Prod.mk.inj hEq).1
                  exact (Prod.mk.inj h1).1
                have hRtEq : rtOut = (rt1, calls) := (Prod.mk.inj hEq).2
                subst hLayEq; subst hRtEq
                rw [try_branch_continue_inv r6 (readyM, createdLen) hcf6] at hCreate
                -- Layout checks give uniqueness and index bounds
                obtain ⟨hUniq, hMarkIdx, hPayIdx, _, _⟩ :=
                  spend_layout_checks pool accounts inputs.lane inputs.withdrawal inputs.has_fee isN inputs.hints lay hLay
                have hSysIdx :=
                  spend_layout_system_index pool accounts inputs.lane inputs.withdrawal inputs.has_fee isN inputs.hints lay hLay
                have hNeMaster : ai2.key ≠ masterAcc.key :=
                  unique_accounts_disjoint eqRow accounts hUniq 2#usize 0#usize ai2 masterAcc
                    (fun h => by have := congrArg UScalar.val h; simp at this) hLane hMaster
                have hNeMarker : ai2.key ≠ markerAcc.key :=
                  unique_accounts_disjoint eqRow accounts hUniq 2#usize lay.marker_index ai2 markerAcc
                    (fun h => by have := congrArg UScalar.val h; simp at this; omega) hLane hMarker
                have hNePayer : ai2.key ≠ payerAcc.key :=
                  unique_accounts_disjoint eqRow accounts hUniq 2#usize lay.payer_index ai2 payerAcc
                    (fun h => by have := congrArg UScalar.val h; simp at this; omega) hLane hPayer
                have hNeSys : ai2.key ≠ sysAcc.key :=
                  unique_accounts_disjoint eqRow accounts hUniq 2#usize lay.system_program_index ai2 sysAcc
                    (fun h => by have := congrArg UScalar.val h; simp at this; omega) hLane hSys
                -- Marker creation either makes no CPIs or only seed-creation CPIs on `[payer, marker, master, sys]`
                obtain ⟨_, hNone | ⟨seed, copy, hSeedCall, _, _⟩⟩ :=
                  marker_creation_result (logged solana) ((), []) (rt1, calls) pool masterAcc
                    markerAcc payerAcc sysAcc seeds planned readyM rent createdLen hCreate
                · have hEmpty : calls = [] := congrArg Prod.snd hNone.2
                  rw [hEmpty]
                  intro e he; cases he
                · obtain ⟨rec, hRec, hTrace⟩ :=
                    seed_creation_log solana clone payerAcc markerAcc masterAcc sysAcc seed _ pool seeds rent
                      ((), []) (rt1, calls) copy hSeedCall
                  simp only [List.nil_append] at hRec
                  rw [hRec]
                  exact loggedSeedCalls_untouched solana payerAcc markerAcc masterAcc sysAcc seed _ pool seeds
                    () rt1 copy rec hTrace ai2.key hNePayer hNeMarker hNeMaster hNeSys

/-! ## 4. Obligation 2: Pool-side account identification (`cpiInfos[3] = accounts[2]`) and `VerifiedCallAt` -/

/-- `verifier_readonly_log_plan` extended with `cpiInfos[3] = lane` (via `clone`) and the
result-decoding equation `decode_pool_v1_pair_forest_terminal_result_v1 rb.deref = .ok (.Ok answer.value)`. -/
theorem verifier_readonly_log_plan_lane {V : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v, initial) = .ok (.Ok answer, (after, out))) :
    ∃ ix cpiInfos returnedProgram returnedBytes,
      inst.invoke_for_return_data_v1 v ix cpiInfos = .ok (.Ok (some (returnedProgram, returnedBytes)), after) ∧
      out = initial ++ [.invoke_for_return_data v after ix cpiInfos (.Ok (some (returnedProgram, returnedBytes)))] ∧
      ix.program_id = plan.selected_verifier ∧
      ix.data = plan.request_bytes ∧
      Slice.index_usize cpiInfos 3#usize = .ok lane ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        (alloc.vec.Vec.deref returnedBytes) = .ok (.Ok answer.value) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registry = 2#usize
  case neg =>
    have hn : (Slice.len registry != 2#usize) = true := by simpa using hl
    simp only [hn, ite_true] at h
    split at h <;> simp at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  pool_take
  pool_take
  pool_take
  simp only [metas.2, Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨ai3, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai4, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai5, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai6, _⟩, hcl6, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hLaneEq : ai6 = lane := clone _ _ _ hcl6
  subst hLaneEq
  obtain ⟨⟨ai7, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai8, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai9, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨⟨ai10, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨returned, nextRuntime⟩, hinvoke, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  try dsimp only [Aeneas.Std.uncurry] at h
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok returned =>
    try dsimp only [Aeneas.Std.uncurry] at h
    try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases returned with
    | none =>
      try dsimp only [Aeneas.Std.uncurry] at h
      pool_take
      simp at h
    | some value =>
      rcases value with ⟨retProg, retData⟩
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        pool_take
        simp at h
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨resLen, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        split at h
        · pool_take; simp at h
        · obtain ⟨decRes, hDec, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
          cases decRes with
          | Err _ =>
            obtain ⟨r5, hr5, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            obtain ⟨cf4, hcf4, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hR5Err : ∃ e5, r5 = .Err e5 := by
              unfold core.result.Result.map_err at hr5
              obtain ⟨e5, _, hr5⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hr5
              exact ⟨e5, (Result.ok_injective hr5).symm⟩
            obtain ⟨e5, rfl⟩ := hR5Err
            have hcf4Eq : cf4 = .Break (.Err e5) := Result.ok_injective hcf4.symm
            subst hcf4Eq
            obtain ⟨r6, hr6, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hOk : r6 = .Ok answer := (Prod.mk.inj (Result.ok_injective h)).1
            subst hOk
            exact False.elim (from_residual_not_ok _ _ _ hr6)
          | Ok valRes =>
            simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨s2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
            have hPair := Result.ok_injective h
            have hAns : answer = { value := valRes, exact_bytes := s2 } :=
              (core.result.Result.Ok.inj (Prod.mk.inj hPair).1).symm
            have hEnd : nextRuntime = (after, out) := (Prod.mk.inj hPair).2
            rw [hEnd] at hinvoke
            dsimp only [loggedVerifier] at hinvoke
            obtain ⟨⟨ret, st⟩, hc, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hinvoke
            dsimp only [Aeneas.Std.uncurry] at he
            have he := Result.ok_injective he
            cases he
            refine ⟨_, _, retProg, retData, hc, rfl, rfl, rfl, ?_, ?_⟩
            · simp [Slice.index_usize, Array.to_slice, Slice.from_val, Array.make]
            · rw [hAns]; exact hDec

theorem verifyTraceS_host_lane {sp : TerminalSpec} {R : Type}
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hVer : verifyTraceS (sp := sp) pool accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    ∃ (ai ai1 ai2 : solana_account_info.AccountInfo) (s : Slice solana_account_info.AccountInfo)
      (ai3 ai4 : solana_account_info.AccountInfo) (s1 : Slice solana_account_info.AccountInfo) (h1 : Unit),
      Slice.index_usize accounts 2#usize = .ok ai2 ∧
      hostVerifyS sp () pool ai ai1 ai2 inputs.master.verifier_policy s ai3 ai4 s1 inputs.request slot l1 =
        .ok ((.Ok verified.authenticated, h1), l2) := by
  unfold verifyTraceS at hVer
  obtain ⟨ai, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨ai1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨ai2, hai2, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨s, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨ai3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  obtain ⟨ai4, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
  cases hIdx : layout.verifier_checkpoint_index with
  | none =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨s1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', hHost, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, hcf0, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break _ =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      have hrAuth := try_branch_continue_inv r auth hcf0
      subst hrAuth
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break _ =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break _ =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue _ =>
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break _ =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue _ =>
            obtain ⟨hVeq, hLog⟩ := trace_pure_ok_inv _ _ _ _ hVer
            subst hLog
            have hAuthEq : verified.authenticated = auth := by
              have h1 := core.result.Result.Ok.inj (Prod.mk.inj hVeq).1
              rw [← h1]
            rw [hAuthEq]
            exact ⟨ai, ai1, ai2, s, ai3, ai4, s1, h1, hai2, hHost⟩
  | some idx =>
    rw [hIdx] at hVer; dsimp only at hVer
    obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨s1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    obtain ⟨⟨r, h1⟩, l1', hHost, hVer⟩ := trace_bind_inv _ _ _ _ hVer
    obtain ⟨cf, hcf0, hVer⟩ := trace_lift_inv _ _ _ _ hVer
    cases cf with
    | Break _ =>
      obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
      have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
      subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
    | Continue auth =>
      have hrAuth := try_branch_continue_inv r auth hcf0
      subst hrAuth
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      obtain ⟨cf1, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
      cases cf1 with
      | Break _ =>
        obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
        have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
        subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
      | Continue _ =>
        obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        obtain ⟨cf2, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
        cases cf2 with
        | Break _ =>
          obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
          have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
          subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
        | Continue _ =>
          obtain ⟨_, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          obtain ⟨cf3, _, hVer⟩ := trace_lift_inv _ _ _ _ hVer
          cases cf3 with
          | Break _ =>
            obtain ⟨rE, hrE, hVer⟩ := trace_lift_inv _ _ _ _ hVer
            obtain ⟨hP, _⟩ := trace_pure_ok_inv _ _ _ _ hVer
            have hOk : rE = .Ok verified := (Prod.mk.inj hP).1
            subst hOk; exact False.elim (from_residual_not_ok _ _ _ hrE)
          | Continue _ =>
            obtain ⟨hVeq, hLog⟩ := trace_pure_ok_inv _ _ _ _ hVer
            subst hLog
            have hAuthEq : verified.authenticated = auth := by
              have h1 := core.result.Result.Ok.inj (Prod.mk.inj hVeq).1
              rw [← h1]
            rw [hAuthEq]
            exact ⟨ai, ai1, ai2, s, ai3, ai4, s1, h1, hai2, hHost⟩

/-- From `verifyTraceS (oracleSpec dc lc H)`, extract the logged verifier CPI `(cpiIx, cpiInfos)`,
the lane account `ai2 = accounts[2]` identified with `cpiInfos[3]`, the verifier context `c` from
`paymentOwnedEntry (paymentCpiEntry dc lc cpiInfos)`, and `VerifiedCallAt H inputs verified c`. -/
theorem verifyTraceS_oracle_call_lane
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit)
    (l1 l2 : List (Entry Unit))
    (hVer : verifyTraceS (oracleSpec dc lc H) pool accounts inputs layout slot () l1 =
      .ok ((.Ok verified, host1), l2)) :
    ∃ (cpiIx : solana_instruction.Instruction) (cpiInfos : Slice solana_account_info.AccountInfo)
      (answer : ReturnData) (ai2 : solana_account_info.AccountInfo) (c : EntryContext),
      l2 = l1 ++ [.verifier (.invoke_for_return_data () () cpiIx cpiInfos answer)] ∧
      Slice.index_usize accounts 2#usize = .ok ai2 ∧
      Slice.index_usize cpiInfos 3#usize = .ok ai2 ∧
      paymentOwnedEntry (paymentCpiEntry dc lc cpiInfos) = .ok (c.accounts, c.current_slot) ∧
      c.program_id = cpiIx.program_id ∧ c.data = cpiIx.data.slice ∧
      VerifiedCallAt H inputs verified c := by
  obtain ⟨ai, ai1, ai2, s, ai3, ai4, s1, h1, hLane, hHost⟩ :=
    verifyTraceS_host_lane pool accounts inputs layout slot verified host1 l1 l2 hVer
  unfold hostVerifyS at hHost
  obtain ⟨rD, l', hDisp, hHost⟩ := trace_bind_inv _ _ _ _ hHost
  obtain ⟨hrD, hLogEq⟩ := trace_pure_ok_inv _ _ _ _ hHost
  have hrDEq : rD = .Ok verified.authenticated := (Prod.mk.inj hrD).1
  subst hrDEq; subst hLogEq
  unfold dispatchTraceS at hDisp
  obtain ⟨rP, hPlan, hDisp⟩ := trace_lift_inv _ _ _ _ hDisp
  obtain ⟨cfP, hcfP, hDisp⟩ := trace_lift_inv _ _ _ _ hDisp
  cases cfP with
  | Break _ =>
    dsimp only at hDisp
    obtain ⟨a, ha, he⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDisp
    have hae : a = .Ok verified.authenticated := (Prod.mk.inj (Result.ok_injective he)).1
    subst hae; exact False.elim (from_residual_not_ok _ _ _ ha)
  | Continue plan =>
    rw [try_branch_continue_inv rP plan hcfP] at hPlan
    dsimp only at hDisp
    obtain ⟨⟨r1, u⟩, l'', hSt, h2⟩ := trace_bind_inv _ _ _ _ hDisp
    dsimp only at h2
    obtain ⟨hr1, hLog2⟩ := trace_pure_ok_inv _ _ _ _ h2
    subst hr1; subst hLog2
    unfold verifierStageS at hSt
    obtain ⟨calls, hc, hl⟩ := collect_inv _ Entry.verifier l1 l'' (core.result.Result.Ok verified.authenticated) u hSt
    obtain ⟨cpiIx, cpiInfos, rp, rb, hi, ho, hProgIx, hDataIx, hCpiLane, hDec⟩ :=
      verifier_readonly_log_plan_lane metas clone (oracleSpec dc lc H).vr plan ai4 ai ai1 ai2 s ai3 s1
        () u [] calls verified.authenticated hc
    have hLogFinal : l'' = l1 ++ [.verifier (.invoke_for_return_data () () cpiIx cpiInfos (.Ok (some (rp, rb))))] := by
      simpa only [ho, List.nil_append, List.map_cons, List.map_nil] using hl
    obtain ⟨reqBytes, hEnc, hCopy⟩ := AspisRefine.Pool.plan_encodes_request (plan := plan) (h := hPlan)
    have hBytesVal : cpiIx.data.slice.val = reqBytes.val := by
      rw [hDataIx]
      have hcv := congrArg Slice.val (AspisRefine.Pool.byte_vector_copy _ _ hCopy)
      simpa only [Array.to_slice, Slice.from_val] using hcv
    -- Unfold `oracleVerifierRuntime` on `hi`
    dsimp only [oracleSpec, oracleVerifierRuntime] at hi
    obtain ⟨⟨owned, curSlot⟩, hOwned, hi⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hi
    obtain ⟨rStage, hStage, hi⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hi
    cases rStage with
    | Err _ =>
      simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hi
    | Ok bytes =>
      dsimp only at hi
      obtain ⟨vec, hVec, hi⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hi
      have hPair := Result.ok_injective hi
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at hPair
      have hRbEq : rb = vec := hPair.1.2.symm
      subst hRbEq
      have hDeref := to_vec_u8_deref (Array.to_slice bytes) rb hVec
      rw [hDeref] at hDec
      exact ⟨cpiIx, cpiInfos, .Ok (some (rp, rb)), ai2, ⟨cpiIx.program_id, owned, cpiIx.data.slice, curSlot⟩,
        hLogFinal, hLane, hCpiLane, hOwned, rfl, rfl, ⟨reqBytes, bytes, hEnc, hBytesVal, hStage, hDec⟩⟩

/-! ## 5. `SharedLane` from `carrierFaithfulAt` + adopted borrow rows (closing all of `LANE-BYTES-SHARED-ROW.md` §7) -/

private theorem paymentOwnedEntry_lane_snapshot
    (accounts : Slice AspisX1.solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (hOwned : paymentOwnedEntry accounts = .ok (owned, slot)) :
    ∃ a3 o3 laneLen,
      Slice.index_usize accounts 3#usize = .ok a3 ∧
      Slice.index_usize owned 3#usize = .ok o3 ∧
      AspisX1.r1_pool_adapter.owned.snapshot a3 laneLen laneLen = .ok o3 := by
  unfold paymentOwnedEntry at hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o0, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o1, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o2, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨a3, ha3, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨laneLen, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o3, ho3, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o4, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o5, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨o6, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  obtain ⟨_, _, hOwned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hOwned
  have hPair := Result.ok_injective hOwned
  have hOwEq : owned = Array.to_slice (Array.make 7#usize [o0, o1, o2, o3, o4, o5, o6]) :=
    (Prod.mk.inj hPair).1.symm
  rw [hOwEq]
  refine ⟨a3, o3, laneLen, ha3, ?_, ho3⟩
  simp [Slice.index_usize, Array.to_slice, Slice.from_val, Array.make]

private theorem slice_index_usize_eq_ok {α : Type} (s : Slice α) (i : Usize) (x : α)
    (h : Slice.index_usize s i = .ok x) :
    ∃ (hlt : i.val < s.val.length), s.val[i.val]'hlt = x := by
  unfold Slice.index_usize at h
  cases hq : s[i]? with
  | none => rw [hq] at h; simp at h
  | some y =>
    rw [hq] at h
    have hy : y = x := Result.ok_injective h
    subst hy
    have hq' : s.val[i.val]? = some y := hq
    exact List.getElem?_eq_some_iff.mp hq'

private theorem paymentCpiEntry_index3_data (dc : DataCells) (lc : LamportCells)
    (cpiInfos : Slice solana_account_info.AccountInfo) (ai2 : solana_account_info.AccountInfo)
    (a3 : AspisX1.solana_account_info.AccountInfo)
    (h3 : Slice.index_usize cpiInfos 3#usize = .ok ai2)
    (ha3 : Slice.index_usize (paymentCpiEntry dc lc cpiInfos) 3#usize = .ok a3) :
    a3.data = dc ai2.data := by
  obtain ⟨hLen, hElem⟩ := slice_index_usize_eq_ok cpiInfos 3#usize ai2 h3
  obtain ⟨hLen', hElem'⟩ := slice_index_usize_eq_ok (paymentCpiEntry dc lc cpiInfos) 3#usize a3 ha3
  rw [← hElem']
  simp only [cpi_entry_projection, List.getElem_map, List.getElem_take, hElem]
  rfl

/-- Derives `SharedLane infos c` from the adopted row `carrierFaithfulAt` pinned to `(l1, cpiInfos)`,
the adopted Pool/verifier borrow rows (`PoolBorrowCarried`, `tryBorrowData`, `refDeref`), and the
forward run (`prepareTrace` + `verifyTraceS` at `oracleSpec dc lc H`). -/
theorem sharedLane_of_carrierFaithfulAt
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (cellBytes2 : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes2)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (rt1 : Unit) (l1 : List (Entry Unit))
    (cpiInfos : Slice solana_account_info.AccountInfo)
    (ai2 : solana_account_info.AccountInfo) (c : EntryContext)
    (bytes : ResultBytes)
    (hPrep : prepareTrace solana pool infos inputs rent () [] =
      .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1))
    (hLane : Slice.index_usize infos 2#usize = .ok ai2)
    (hCpiLane : Slice.index_usize cpiInfos 3#usize = .ok ai2)
    (hOwned : paymentOwnedEntry (paymentCpiEntry dc lc cpiInfos) = .ok (c.accounts, c.current_slot))
    (hStage : AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes))
    (hCarrier : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.carrierFaithfulAt dc cellBytes1 cellBytes2 l1 cpiInfos) :
    SharedLane infos c := by
  intro ai2' la h2 h3
  have hAiEq : ai2' = ai2 := Result.ok_injective (h2.symm.trans hLane)
  cases hAiEq
  -- Extract snapshot equation at position 3
  obtain ⟨a3, o3, laneLen, ha3, ho3, hSnap⟩ :=
    paymentOwnedEntry_lane_snapshot (paymentCpiEntry dc lc cpiInfos) c.accounts c.current_slot hOwned
  have hLaEq : la = o3 := Result.ok_injective (h3.symm.trans ho3)
  cases hLaEq
  -- Extract `htotal` from `Stage2.entry` via `validate_asq8_success_auth` + `auth_lane_bytes`
  obtain ⟨s0, pub0, proof0, hci0, _⟩ := AspisBlitzRustConvW5.entry_caller_inputs
    (AspisRefine.Stage2.finish (AspisRefine.dig H)) c.program_id c.accounts c.data c.current_slot bytes hStage
  obtain ⟨validated, hval_v, _, _⟩ := callerInputs_validate_eq c s0 pub0 proof0 hci0
  obtain ⟨_, auth, _, _, _, _, _, _, pl, ol, sl, hauthEq⟩ :=
    validate_asq8_success_auth c.program_id c.accounts c.data c.current_slot validated hval_v
  obtain ⟨laAuth, laneBytes, hLaAuth, hDataOk, _, _, _⟩ :=
    auth_lane_bytes c.program_id c.accounts pl ol sl auth hauthEq
  have hLaAuthEq : laAuth = la := Result.ok_injective (hLaAuth.symm.trans ho3)
  cases hLaAuthEq
  -- Derive `S2Entry.domain a3`, `a3.data = dc ai2.data`, `KeyUntouched l1 ai2.key`, `hcompat`
  have hDom : AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a3 :=
    s2Entry_domain_of_snapshot_data a3 laneLen laneLen la laneBytes hSnap hDataOk
  have hSnapAcct : a3.data = dc ai2.data :=
    paymentCpiEntry_index3_data dc lc cpiInfos ai2 a3 hCpiLane ha3
  have hUntouched : KeyUntouched l1 ai2.key :=
    prepareTrace_lane_keyUntouched eqRow clone pool infos inputs rent layout marker plan feePlan created
      rt1 l1 hPrep ai2 hLane
  have hCompat : cellBytes1 (dc ai2.data) = cellBytes2 ai2.data :=
    hCarrier 3#usize ai2 (by simp) hCpiLane hUntouched
  exact laneBytesShared_of_carried_rows dc cellBytes2 carried
    AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes borrow deref
    ai2 hCompat a3 hSnapAcct hDom laneLen laneLen la hSnap ⟨laneBytes, hDataOk⟩

/-! ## 6. G4 proved: `TerminalRootAppendSoundS` at world `H` -/

/-- The adopted `carrierFaithfulAt` row instantiated ONLY at this root's own forward-run prepare log `l1`
and verifier CPI account slice `cpiInfos`. -/
def RootCarrierFaithful (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellBytes2 : PoolCellBytes)
    (H : Bytes → State) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (r : Execution21) : Prop :=
  match r with
  | .call ix infos _ _ _ _ _ =>
    ix.program_id = pool →
    ∀ (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (marker : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (rt1 : Unit) (l1 : List (Entry Unit))
      (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l2 : List (Entry Unit))
      (cpiIx : solana_instruction.Instruction)
      (cpiInfos : Slice solana_account_info.AccountInfo) (answer : ReturnData),
      env.clock = .ok (.Ok clock) →
      env.rent = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
      prepareTrace solana pool infos inputs rent () [] =
        .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1) →
      verifyTraceS (oracleSpec dc lc H) pool infos inputs layout clock.slot () l1 =
        .ok ((.Ok verified, host1), l2) →
      l2 = l1 ++ [.verifier (.invoke_for_return_data () () cpiIx cpiInfos answer)] →
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.carrierFaithfulAt dc cellBytes1 cellBytes2 l1 cpiInfos
  | _ => True

/-- Identification-only model premise C6 for a single Pool root under its own `env`: the unique
verifier-call context of its world-`H` forward run is one of the campaign's submissions `runs`.
No acceptance or request clause. -/
def RootCallIdentifiedAt (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (runs : List (Submission Bytes State EntryContext Bool))
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey) (r : Execution21) : Prop :=
  match r with
  | .call ix infos _ _ _ _ _ =>
    ix.program_id = pool →
    ∀ c : EntryContext, RootCallCtx dc lc H env pool infos ix.data.slice c →
      ∃ run ∈ runs, run.context = c
  | _ => True

/-- **G4 PROVED at world `H`.**  On the good event `∃ coins, ¬ BadExtractV D d adv kV H coins`,
`TerminalRootAppendSoundS (oracleSpec dc lc H)` is DERIVED from the adopted rows (`ContractAny`,
`eqRow`, `clone`, `metas`, `carried`, `borrow`, `deref`, `carrierFaithfulAt` pinned to the root's own
forward run) and the identification premise `RootCallIdentifiedAt` for the root's own `env`. -/
theorem terminalRootAppendSoundS_of_carrierFaithfulAt
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (cellBytes2 : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes2)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21)
    (hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins)
    (hCarrier : RootCarrierFaithful dc lc cellBytes1 cellBytes2 H env pool r)
    (hId : RootCallIdentifiedAt dc lc H (campaignRunsV D d adv kV H) env pool r) :
    TerminalRootAppendSoundS (oracleSpec dc lc H) env pool masterBytes r := by
  cases r with
  | atom _ _ => trivial
  | seq _ _ => trivial
  | call ix infos sg b a ok body =>
    intro hProg clock rent inputs layout marker plan feePlan created rt1 l1 verified host1 l2 result
      hClock hRent hLoad _ hPrep hVer hAuth
    obtain ⟨cpiIx, cpiInfos, answer, ai2, c, hLog, hLane, hCpiLane, hOwned, hCProg, hCData, hCall⟩ :=
      verifyTraceS_oracle_call_lane metas clone dc lc H pool infos inputs layout clock.slot
        verified host1 l1 l2 hVer
    have hCtx : RootCallCtx dc lc H env pool infos ix.data.slice c :=
      ⟨clock, rent, inputs, layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2,
        cpiIx, cpiInfos, answer, hClock, hRent, hLoad, hPrep, hVer, hLog, hOwned, hCProg, hCData⟩
    -- Campaign submission & extraction at `c`
    obtain ⟨run, hRunMem, hRunCtx⟩ := hId hProg c hCtx
    obtain ⟨_, bytes, _, _, hStage, _⟩ := id hCall
    obtain ⟨hVerdict, _, _⟩ := stage2_entry_ok_rustVerdict_true D d ContractAny H c bytes hStage
    obtain ⟨coins, hNoBad⟩ := hGood
    have hReply : run.reply = true :=
      (campaignRunsV_reply D d adv kV H run hRunMem).trans (hRunCtx ▸ hVerdict)
    obtain ⟨w, decoded, _, hDec, hRsp⟩ :=
      extractOut_valid_of_not_rustFails D d (campaignRunsV D d adv kV H) coins hNoBad run hRunMem hReply
    have hImg : EntryImage c (callerImage d c) :=
      (stage2_entry_ok_rustVerdict_true D d ContractAny H c bytes hStage).2.2
    have hEx : ExtractedCtx c := ⟨callerImage d c, decoded, w, hImg, hRunCtx ▸ hDec, hRsp⟩
    -- SharedLane from `carrierFaithfulAt`
    have hCF := hCarrier hProg clock rent inputs layout marker plan feePlan created rt1 l1 verified
      host1 l2 cpiIx cpiInfos answer hClock hRent hLoad hPrep hVer hLog
    have hShared : SharedLane infos c :=
      sharedLane_of_carrierFaithfulAt dc lc H cellBytes1 refBytes cellBytes2 carried borrow deref
        eqRow clone pool infos inputs rent layout marker plan feePlan created rt1 l1 cpiInfos ai2 c
        bytes hPrep hLane hCpiLane hOwned hStage hCF
    exact terminalAppendVerified_of_verifiedCallAt D ContractAny H pool infos ix.data.slice
      inputs verified result c hLoad hAuth hCall hEx hShared

/-! ## 7. G4-free, zero-real-host headline (`e2e_funds_theorem_native_porth2_noG4`) -/

/-- `RootClassE2ES` at world `H` WITHOUT the open G4 field `hAppend` (which M-F1-5 and M-F1-9 never used). -/
inductive RootClassE2ENoG4 (sp : TerminalSpec)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) :
    Execution21 → Prop where
  | poolRoot (env : InvocationSyscalls7) (root : Execution21)
      (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointF16S sp env pool cellBytes cellLamports u s v w lamportPost root)
      (hCreateVis : ∀ (ix : solana_instruction.Instruction)
        (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
        (b a : PhysicalAccountState) (ok : Bool) (body : Execution21),
        root = .call ix infos sg b a ok body →
        ∀ rent, env.rent = .ok (.Ok rent) →
        AspisSequenceInvariants.CarriedBorrow.TerminalCreationCopyVisible createExecute u s v w root.pre pool infos ix.data.slice rent ()) :
      RootClassE2ENoG4 sp pool cellBytes cellLamports createExecute u s v w lamportPost root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : AspisE2E.ForestBase.TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AspisE2E.ForestBase.AtomPoolOwnerWrite pool ix.program_id body)
      (hZero : AspisE2E.ForestBase.ForeignZeroAssignAtom pool ix.program_id body)
      (hGate : NestedPoolGateS sp pool body) :
      RootClassE2ENoG4 sp pool cellBytes cellLamports createExecute u s v w lamportPost
        (.call ix infos sg b a ok body)

inductive TxClassSharedE2ENoG4 (sp : TerminalSpec)
    (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.after)
      (hRoots : ∀ r ∈ t.1.instructions,
        RootClassE2ENoG4 sp pool cellBytes cellLamports createExecute u s v w lamportPost r)
  | failed
      (hFailed : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1)

structure TxClassE2ENoG4 (sp : TerminalSpec) (H : Bytes → State) (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (natives : List NativeVaultSpec)
    (runs : List (Submission Bytes State EntryContext Bool))
    (t : ObservedTransaction13) : Prop where
  shared : TxClassSharedE2ENoG4 sp pool sys cellBytes cellLamports createExecute u s v w lamportPost t
  native : ∀ nv ∈ natives, NativeVaultIxModelE2ES sp H pool nv.vaultKey nv.rentMin t runs

theorem RootClassE2ENoG4.rootSuccess {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2ENoG4 sp pool cellBytes cellLamports createExecute u s v w lamportPost r) :
    r.RootSuccess := by
  cases h with
  | poolRoot _ _ hSucc _ _ => exact hSucc
  | nonPoolRoot ix infos sg b a ok body _ hAll _ _ _ _ =>
    exact AspisE2E.ForestBase.rootSuccess_of_allCalls_call hAll

theorem RootClassE2ENoG4.toDS8 {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2ENoG4 sp pool cellBytes cellLamports createExecute u s v w lamportPost r) :
    RootClassDS8S sp pool cellBytes cellLamports createExecute u s v w lamportPost r := by
  cases h with
  | poolRoot env root hSucc hEp hCreateVis =>
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith hBounds hEO hED hEL =>
      exact RootClassDS8S.poolRoot
        (PoolRootEntrypoint8S.mk ix infos sg b a ok body env
          hEq hProg hEO hED hEL (hCreateVis ix infos sg b a ok body hEq) hProc hFaith)
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact RootClassDS8S.nonPoolRoot ix infos sg b a ok body rfl hNe
      (treeEndpoints_f16_to_ds _ hEp) (atomPoolOwnerWrite_f16_to_ds pool body _ hAtom)
      (nestedPoolGate_f16_to_ds pool body (AspisE2E.PortH.nestedPoolGateS_orig pool _ hGate))

theorem TxClassSharedE2ENoG4.toDS8 {sp : TerminalSpec} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (hSys : solana_sdk_ids.system_program.id = .ok sys)
    (h : TxClassSharedE2ENoG4 sp pool sys cellBytes cellLamports createExecute u s v w lamportPost t) :
    TxClassDS8S sp pool cellBytes cellLamports createExecute u s v w lamportPost t := by
  cases h with
  | committed hC hPre hThread hRoots =>
    exact TxClassDS8S.committed sys hC hPre
      (thread_tentative_of_committed hC hThread)
      (fun e he => (hRoots e he).rootSuccess) (fun e he => (hRoots e he).toDS8)
  | failed hF hRow => exact TxClassDS8S.failed sys hSys hF hRow

theorem TxClassSharedE2ENoG4.thread {sp : TerminalSpec} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (h : TxClassSharedE2ENoG4 sp pool sys cellBytes cellLamports createExecute u s v w lamportPost t) :
    t.1.committed = true → Thread21 t.1.instructions t.1.entry t.1.tentative := by
  intro hC
  cases h with
  | committed _ _ hThread _ => exact thread_tentative_of_committed hC hThread
  | failed hF _ => rw [hF] at hC; cases hC

theorem TxClassE2ENoG4.toRuntime {sp : TerminalSpec} {H : Bytes → State} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {natives : List NativeVaultSpec} {runs : List (Submission Bytes State EntryContext Bool)}
    {t : ObservedTransaction13}
    (h : TxClassE2ENoG4 sp H pool sys cellBytes cellLamports createExecute u s v w lamportPost natives runs t)
    (nv : NativeVaultSpec) (hnv : nv ∈ natives) :
    RuntimeMultiIxFaithfulTxModelS sp H pool nv.vaultKey nv.rentMin t runs :=
  (h.native nv hnv).toRuntime h.shared.thread

/-- `F16SequenceHypsS (oracleSpec dc lc H)` with G4 (`TerminalRootAppendSoundS`) REPLACED by the
adopted row `RootCarrierFaithful` (`carrierFaithfulAt` pinned to the root's own forward run) and the
identification-only premise `RootCallIdentifiedAt`. -/
structure F16SequenceHypsNoG4 (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (H : Bytes → State) (runs : List (Submission Bytes State EntryContext Bool))
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState) : Type where
  hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes
  eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq
  bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes
  boxFromVec : BoxArrayFromVec8 Lane12
  clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
  metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta
  createExecute : SignedCopyOneSemantics
  createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute
  createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable
  allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable
  assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
  transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable
  invoke : InvocationSemantics
  verifierBoundary : VRBoundary (oracleSpec dc lc H).vr invoke
  carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes
  lamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports
  builders : SystemBuilders12
  systemId : solana_sdk_ids.system_program.id = .ok system
  tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token
  hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys
  hPoolNeTok : pool ≠ token
  u : InvocationPostState
  s : SignedInvocationPostState
  v : InvocationPostState
  w : WriteDataPostState
  lamportPost : AspisRefine.NativeSol.TransferLamportsPostState
  ownerRow : PoolCpiOwnerWriteRow pool u s v
  zeroAssign : ForeignZeroAssignCpi pool u s v
  unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u
  signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s
  createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s
  verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v
  writeData : AspisContracts.AccountWriteBoundary.poolWriteData w
  writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w
  lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost
  hSeq : Transactions13 (initTx :: rest) before after
  hClean : PreInitClean pool masterBytes before
  initRoot : Execution21
  initTail : List Execution21
  hInitCommitted : initTx.1.committed = true
  hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1
  hInitInsts : initTx.1.instructions = initRoot :: initTail
  hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after
  initEnv : InvocationSyscalls7
  initIx : solana_instruction.Instruction
  initInfos : Slice solana_account_info.AccountInfo
  initSg : List solana_pubkey.Pubkey
  initB : PhysicalAccountState
  initA : PhysicalAccountState
  initOk : Bool
  initBody : Execution21
  hInitEq : initRoot = .call initIx initInfos initSg initB initA initOk initBody
  hInitProg : initIx.program_id = pool
  hInitSucc : initRoot.RootSuccess
  hInitProc : processAt7V (oracleSpec dc lc H).host initEnv pool initInfos initIx.data.slice = .ok (.Ok ())
  hInitFaith : RuntimeFaithfulPool33S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot
  hInitBounds : ∀ log, processTraceAt7S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    WriteLogInBounds32 u s v w lamportPost initRoot.pre log
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitCopy : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master
  hInitTailRoots : ∀ r ∈ initTail,
    RootClassF16PS (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r')
      pool cellBytes cellLamports u s v w lamportPost r
  hRestClass : ∀ t ∈ rest,
    TxClassF16PS (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r')
      pool system cellBytes cellLamports u s v w lamportPost t

private theorem rootClassF16PS_map_extra {sp : TerminalSpec}
    {P Q : InvocationSyscalls7 → Execution21 → Prop}
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (hImp : ∀ env r', P env r' → Q env r')
    (h : RootClassF16PS sp P pool cellBytes cellLamports u s v w lp r) :
    RootClassF16PS sp Q pool cellBytes cellLamports u s v w lp r := by
  cases h with
  | poolRoot env _ hSucc hEp hExtra => exact .poolRoot env r hSucc hEp (hImp env r hExtra)
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate

private theorem txClassF16PS_map_extra {sp : TerminalSpec}
    {P Q : InvocationSyscalls7 → Execution21 → Prop}
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (hImp : ∀ env r', P env r' → Q env r')
    (h : TxClassF16PS sp P pool sys cellBytes cellLamports u s v w lp t) :
    TxClassF16PS sp Q pool sys cellBytes cellLamports u s v w lp t := by
  cases h with
  | committed hC hPre hTh hRoots =>
    exact .committed hC hPre hTh (fun r hr => rootClassF16PS_map_extra hImp (hRoots r hr))
  | failed hF hRow => exact .failed hF hRow

/-- On `∃ coins, ¬ BadExtractV D d adv kV H coins`, `F16SequenceHypsNoG4` upgrades to
`F16SequenceHypsS (oracleSpec dc lc H)` with G4 (`TerminalRootAppendSoundS`) proved! -/
def F16SequenceHypsNoG4.toF16
    {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {H : Bytes → State}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG4 dc lc cellBytes1 H (campaignRunsV D d adv kV H)
      pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins) :
    F16SequenceHypsS (oracleSpec dc lc H) pool token system master masterBytes
      cellBytes cellLamports initTx rest before after where
  hMasterBytes := h.hMasterBytes
  eqRow := h.eqRow
  bytesRow := h.bytesRow
  boxFromVec := h.boxFromVec
  clone := h.clone
  metas := h.metas
  createExecute := h.createExecute
  createBoundary := h.createBoundary
  createMeta := h.createMeta
  allocateMeta := h.allocateMeta
  assignMeta := h.assignMeta
  transferMeta := h.transferMeta
  invoke := h.invoke
  verifierBoundary := h.verifierBoundary
  carried := h.carried
  lamportsCarried := h.lamportsCarried
  builders := h.builders
  systemId := h.systemId
  tokenId := h.tokenId
  hPoolNeSys := h.hPoolNeSys
  hPoolNeTok := h.hPoolNeTok
  u := h.u
  s := h.s
  v := h.v
  w := h.w
  lamportPost := h.lamportPost
  ownerRow := h.ownerRow
  zeroAssign := h.zeroAssign
  unsignedFrame := h.unsignedFrame
  signedFrame := h.signedFrame
  createFrame := h.createFrame
  verifierFrame := h.verifierFrame
  writeData := h.writeData
  writeFrame := h.writeFrame
  lamportBoundary := h.lamportBoundary
  hSeq := h.hSeq
  hClean := h.hClean
  initRoot := h.initRoot
  initTail := h.initTail
  hInitCommitted := h.hInitCommitted
  hInitPreprocess := h.hInitPreprocess
  hInitInsts := h.hInitInsts
  hInitThread := h.hInitThread
  initEnv := h.initEnv
  initIx := h.initIx
  initInfos := h.initInfos
  initSg := h.initSg
  initB := h.initB
  initA := h.initA
  initOk := h.initOk
  initBody := h.initBody
  hInitEq := h.hInitEq
  hInitProg := h.hInitProg
  hInitSucc := h.hInitSucc
  hInitProc := h.hInitProc
  hInitFaith := h.hInitFaith
  hInitBounds := h.hInitBounds
  hInitMagic := h.hInitMagic
  hInitCopy := h.hInitCopy
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := fun r hr =>
    rootClassF16PS_map_extra
      (fun env r' hEx => terminalRootAppendSoundS_of_carrierFaithfulAt D d ContractAny adv kV
        dc lc H cellBytes1 refBytes cellBytes h.carried borrow deref h.eqRow h.clone h.metas
        env pool masterBytes r' hGood hEx.1 hEx.2)
      (h.hInitTailRoots r hr)
  hRestClass := fun t ht =>
    txClassF16PS_map_extra
      (fun env r' hEx => terminalRootAppendSoundS_of_carrierFaithfulAt D d ContractAny adv kV
        dc lc H cellBytes1 refBytes cellBytes h.carried borrow deref h.eqRow h.clone h.metas
        env pool masterBytes r' hGood hEx.1 hEx.2)
      (h.hRestClass t ht)

/-- Acceptance half directly from `F16SequenceHypsNoG4` (no G4 needed): a Pool terminal root's
restated entrypoint premise yields its unique `RootCallCtx` with `RequestSubmittedAt`. -/
theorem callCtx_accepted_noG4 {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG4 dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    {env : InvocationSyscalls7} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hEp : PoolRootEntrypointF16S (oracleSpec dc lc H) env pool cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost (.call ix infos sg b a ok body))
    {inputs : pair_forest.TerminalInputsV1}
    (hL : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) :
    ∃ c, RootCallCtx dc lc H env pool infos ix.data.slice c ∧
      AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  cases hEp with
  | mk ix' infos' sg' b' a' ok' body' hEq hProg hProc hFaith hBounds32 hEO hED hEL =>
  cases hEq
  rcases processAt7_dispatch_faithful_f16S env pool infos ix.data.slice h.u h.s h.v h.w h.lamportPost _
      hProc hFaith with
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨rent, log30, hRent, _, _, hPl, _, _⟩ |
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨clock, rent, log32, hClock, hRent, hRun32, hTr32, _, hF32, _⟩
  · exact absurd hL (AspisE2E.PoolDispatch32.initialize_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.checkpoint_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.deposit_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · obtain ⟨log30, hRun30, _, _⟩ :=
      run32_to_run30_data_ownerS pool h.eqRow h.clone h.metas h.createExecute h.createBoundary
        h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
        h.u h.s h.v h.w h.lamportPost h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame
        h.writeData h.lamportBoundary cellLamports h.lamportsCarried
        infos ix.data.slice clock.slot rent log32 _ hEL hRun32 hF32 (hBounds32 _ hTr32)
    unfold runS at hRun30
    obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun30
    have hP := Prod.mk.inj (Result.ok_injective hRest)
    have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
    subst hAnsOk
    obtain ⟨inputs', layout, marker, plan, feePlan, created, rt1, _, verified, host1, _, _,
        l1, l2, _, _, hL', hPrep, hVer, _, _, _⟩ :=
      terminal_source_stagesS solana pool infos ix.data.slice clock.slot rent () sOut hostOut lOut hTerm
    have hInEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hL))
    subst hInEq
    obtain ⟨cpiIx, cpiInfos, answer, _, c, hLog, _, _, hOwned, hCProg, hCData, hCall⟩ :=
      verifyTraceS_oracle_call_lane h.metas h.clone dc lc H pool infos inputs' layout clock.slot
        verified host1 l1 l2 hVer
    exact ⟨c, ⟨clock, rent, inputs', layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2,
      cpiIx, cpiInfos, answer, hClock, hRent, hL, hPrep, hVer, hLog, hOwned, hCProg, hCData⟩,
      requestSubmittedAt_of_verifiedCallAt hCall⟩

/-- `F16SequenceHypsNoG4` already carries `TerminalCallsIdentified` (via `RootCallIdentifiedAt`),
hence derives `TerminalRootsSubmitted` (acceptance half of `hSubmitted`) directly! -/
theorem F16SequenceHypsNoG4.terminalRootsSubmitted
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG4 dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    TerminalRootsSubmitted H pool masterBytes (initTx :: rest) runs := by
  have hId : TerminalCallsIdentified dc lc H runs pool masterBytes cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost (initTx :: rest) := by
    intro t ht hComm ix infos sg b a ok body hMem hProg tInputs hLoad _
    rcases List.mem_cons.mp ht with rfl | htr
    · rw [h.hInitInsts] at hMem
      rcases List.mem_cons.mp hMem with hEq | hTail
      · exfalso
        have hIx : ix = h.initIx := by
          have := h.hInitEq.symm.trans hEq.symm; cases this; rfl
        have hMagT := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hLoad
        rw [hIx, h.hInitMagic] at hMagT
        have hB2 := congrArg (fun l => l[2]?) hMagT; simp at hB2
      · cases h.hInitTailRoots _ hTail with
        | poolRoot env _ _ hEp hEx => exact ⟨env, hEp, hEx.2 hProg⟩
        | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact absurd hProg hNe
    · cases h.hRestClass t htr with
      | failed hF _ => rw [hF] at hComm; cases hComm
      | committed _ _ _ hRoots =>
        cases hRoots _ hMem with
        | poolRoot env _ _ hEp hEx => exact ⟨env, hEp, hEx.2 hProg⟩
        | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact absurd hProg hNe
  intro t ht hComm ix infos sg b a ok body hMem hProg tInputs hLoad hMB
  obtain ⟨env, hEp, hCtxSub⟩ := hId t ht hComm ix infos sg b a ok body hMem hProg tInputs hLoad hMB
  obtain ⟨c, hCtx, hAcc⟩ := callCtx_accepted_noG4 h hEp hLoad
  obtain ⟨r, hr, hrc⟩ := hCtxSub c hCtx
  exact ⟨r, hr, hrc.symm ▸ hAcc⟩

/-- Per-master record with NO real-host premises and NO G4 (`TerminalRootAppendSoundS`) premise. -/
structure MasterLedgerNoG4 (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  initTx : (Bytes → State) → ObservedTransaction13
  rest : (Bytes → State) → List ObservedTransaction13
  before : (Bytes → State) → PhysicalAccountState
  after : (Bytes → State) → PhysicalAccountState
  hF16 : ∀ H, F16SequenceHypsNoG4 dc lc cellBytes1 H (campaignRunsV D d adv kV H)
    pool token system master masterBytes cellBytes cellLamports
    (initTx H) (rest H) (before H) (after H)
  extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness

/-- Checkpoint table of `MasterLedgerNoG4` at world `H`: on any `H` with a non-failing coin sample
(so G4 holds at `H`), `f16CheckpointTableS` of the upgraded world-`H` bundle; otherwise empty. -/
def MasterLedgerNoG4.ckTable {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerNoG4 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports)
    (H : Bytes → State) : Nat → Nat → List (Fin 8 → List Digest12) :=
  if hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins then
    f16CheckpointTableS (oracleSpec dc lc H) ((L.hF16 H).toF16 ContractAny borrow deref hGood)
  else fun _ _ => []

/-- Projected ledger events of `MasterLedgerNoG4` at world `H`.  On any `H` with a non-failing coin
sample, this equals `projectF16SeqS (oracleSpec dc lc H) ((L.hF16 H).toF16 …)`. -/
def MasterLedgerNoG4.events {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerNoG4 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports)
    (H : Bytes → State) : List LedgerEvent :=
  projectTxSeq pool L.master L.masterBytes (L.ckTable ContractAny borrow deref H) (L.initTx H :: L.rest H)

def E2EFundsBadNativeNoG4 (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerNoG4 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  NativePayoutBad D d adv kV pool ts before after natives H coins ∨
  ∃ L ∈ masters, utxoConservationBad (L.events ContractAny borrow deref) L.extW H coins

/-- **End-to-end native funds headline with ZERO real-host premises AND G4 DISCHARGED.**

Every premise is at world `H` (`oracleSpec dc lc H`), `TerminalRootAppendSoundS` (G4) is eliminated
via the eighth/ninth-pass theorems plus the adopted row `carrierFaithfulAt` (10 Dec ~07:35 UTC) and
the adopted verifier borrow rows (`tryBorrowData`, `refDeref`), and acceptance of every committed
terminal call is derived from `hProc` (`RootCallIdentifiedAt` carries identification only).
Exact same conclusion and exact same bound `e2eBoundSlack Q Q_P K`. -/
theorem e2e_funds_theorem_native_porth2_noG4
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG4 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG4 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.events ContractAny borrow deref))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : ∃ H, QueryAccountAllS (oracleSpec dc lc H) Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events ContractAny borrow deref H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events ContractAny borrow deref H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeNoG4 D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  -- 1. M-F1-5: per-master nullifier nodup at every world H (no G4 needed)
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup :=
    fun H => (rows H).nodup (ts H) (before H) (after H) (hSeq H)
      (fun t ht => (hClass H t ht).shared.toDS8 (rows H).systemId)
  have hF15 : ∀ L ∈ masters, ∀ H,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
        (L.initTx H :: L.rest H)).Nodup := by
    intro L hL H
    obtain ⟨pre, hpre⟩ := hSuffix L hL H
    have h := hNodup H L.master
    rw [hpre] at h
    exact nodup_forMaster_suffix pool L.master pre _ h
  -- 2. M-F1-9: native vault solvency and containment in BadExtractV at every world H (no G4 needed)
  have hRt : ∀ nv ∈ natives, ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModelS (oracleSpec dc lc H) H pool nv.vaultKey nv.rentMin t
        (campaignRuns D d adv kV H) :=
    fun nv hnv H t ht => (hClass H t ht).toRuntime nv hnv
  have hNatDet : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    obtain ⟨_, _, hShape, hRent, _, _⟩ :=
      multiIx33_seq_exhaust_and_solvencyS (sp := oracleSpec dc lc H) H pool
        nv.vaultKey nv.rentMin (hNatRent nv hnv) (ts H) (campaignRuns D d adv kV H)
        (before H) (after H) (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H)
    exact ⟨hShape, hRent⟩
  have hNatCov : ∀ H coins, NativePayoutBad D d adv kV pool ts before after natives H coins →
      BadExtractV D d adv kV H coins := by
    rintro H coins ⟨nv, hnv, hB⟩
    exact native_bad_imp_rustFailsS (sp := oracleSpec dc lc H) D d ContractAny pool
      nv.vaultKey nv.rentMin (hNatRent nv hnv) adv kV ts before after H coins
      (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H) hB
  -- 3. M-F1-6 + M-F1-7 conservation on `¬ BadExtractV` (G4 proved at every H with `¬ BadExtractV H coins`)
  obtain ⟨H₀, hAcct₀⟩ := hAcct
  have hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P kP Q_P_tot := hAcct₀.bound hChunks
  have hSub : ∀ H coins,
      E2EFundsBadNativeNoG4 D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters H coins →
      (BadExtractV D d adv kV H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtractV D d adv kV H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNat | ⟨L, hL, hConsBad⟩
      · exact Or.inl (Or.inl (hNatCov H coins hNat))
      · have hGood : ∃ coins', ¬ BadExtractV D d adv kV H coins' := ⟨coins, hExt⟩
        let hF16H := (L.hF16 H).toF16 ContractAny borrow deref hGood
        have hEvEq : L.events ContractAny borrow deref H = projectF16SeqS (oracleSpec dc lc H) hF16H := by
          unfold MasterLedgerNoG4.events MasterLedgerNoG4.ckTable projectF16SeqS
          simp only [hGood, ↓reduceDIte]
          rfl
        have hSpendCoversL : SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV)
            (L.events ContractAny borrow deref) L.extW := by
          rw [hExtW L hL]
          exact spendCovers_of_submitted D d ContractAny adv kV pool L.master L.masterBytes
            (L.ckTable ContractAny borrow deref)
            (fun H' => L.initTx H' :: L.rest H')
            (L.events ContractAny borrow deref)
            (fun _ => rfl)
            (fun H' => (L.hF16 H').terminalRootsSubmitted)
        have hCovH := hSpendCoversL H coins hExt
        dsimp only [utxoConservationBad] at hConsBad
        rw [hEvEq] at hCovH hConsBad
        rcases pool_ledger_refinement_to_conservation_forMasterS (sp := oracleSpec dc lc H)
            hChunks (hF15 L hL H) hF16H (L.extW H coins) hCovH with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · rw [← hEvEq] at hColl
          exact Or.inl (Or.inr (hReduceColl L hL H coins hColl))
        · rw [← hEvEq] at hZero
          exact Or.inr (hReduceZero L hL H coins hZero)
  have h1 := campaignMass_mono (domV D d adv kV) g hSub
  have h2 := campaignMass_union_le (domV D d adv kV) g
    (fun H coins => BadExtractV D d adv kV H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le (domV D d adv kV) g
    (BadExtractV D d adv kV) (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass (domV D d adv kV) g (fun H coins => collFound (H, coins)) ≤
      epsP2Coll (Q_P + 8064 * kP) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass (domV D d adv kV) g (fun H coins => zeroPreFound (H, coins)) ≤
      epsZeroPreimage (Q_P + 8064 * kP) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  have hS := verifierCampaignSoundness_slack D d ContractAny ContractReserve adv kV Q budget g
  have hSK := epsSoundSlack_mono_k Q hkV hK
  have hP2K := epsP2Coll_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  have hZPK := epsZeroPreimage_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  refine ⟨hNodup, hNatDet, ?_⟩
  unfold e2eBoundSlack
  linarith

/-! ## 8. Non-vacuity of `carrierFaithfulAt` and `#print axioms` -/

/-- `carrierFaithfulAt` is trivially satisfiable by choosing `cellBytes1` to agree with `cellBytes2`
on `dc`'s image (when `dc` is injective, or outright on a constant cell interpretation). -/
theorem carrierFaithfulAt_nonvacuous (dc : DataCells) (s : Slice U8) {R : Type}
    (pre : List (Entry R)) (infos : Slice solana_account_info.AccountInfo) :
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.carrierFaithfulAt dc (fun _ => s) (fun _ => s) pre infos :=
  fun _ _ _ _ _ => rfl

#print axioms s2Entry_domain_of_snapshot_data
#print axioms spend_layout_system_index
#print axioms prepareTrace_lane_keyUntouched
#print axioms verifier_readonly_log_plan_lane
#print axioms verifyTraceS_oracle_call_lane
#print axioms sharedLane_of_carrierFaithfulAt
#print axioms terminalRootAppendSoundS_of_carrierFaithfulAt
#print axioms e2e_funds_theorem_native_porth2_noG4
#print axioms carrierFaithfulAt_nonvacuous

end AspisE2E.PortH.G4
