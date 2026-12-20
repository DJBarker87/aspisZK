import E2ETheoremB6
import E2ESameHashAndClaimsBoxObstruction
import E2EHarvestAcceptedIds

/-!
# E2EWitnessV7Obstruction — Formal Obstructions to an Unassumed Committed `ASQ8` Withdrawal Witness

Proves that exhibiting a committed `ASQ8` withdrawal (`terminalCallSucceeded = true` in `stepTx`,
hence `txWdr.1.committed = true` and nonempty `committedNullifiersForMaster`) is **formally
impossible** from the frozen HVZK translations (`AspisX1`, `AspisX2`) and the currently owner-adopted
rows alone (without adopting an additional liveness/existence row or modifying frozen externals):

1. `terminalCallSucceeded_implies_claimsBoxOK` (zero extra assumptions):
   Every accepting `terminalCallSucceeded` run unconditionally implies `AspisBlitzRustClean.ClaimsBoxOK`,
   which was explicitly **NOT adopted** by owner decision (13 Dec 2026) and proved formally independent
   of the frozen translations and adopted `tryReserveExact` in `E2ESameHashAndClaimsBoxObstruction.lean`.
2. `terminalCallSucceeded_implies_sevenAllocsOK` (under adopted `ContractAny` and `ContractReserve`):
   Every accepting `terminalCallSucceeded` run implies `AspisBlitzRustAlloc.VerifierSevenAllocsOK`
   (unadopted allocation-success obligations beyond preservation-only `tryReserveExact`).
3. `terminalCallSucceeded_implies_programIds_bound`:
   Every accepting `terminalCallSucceeded` run implies
   `∃ p reg, AspisX1.r1_pool_adapter.pool_program_id = .ok p ∧ AspisX1.r1_pool_adapter.registry_program_id = .ok reg`
   (opaque frozen `AspisX1` axioms).
4. `processTraceAt7S_withdrawal_implies_write_ok` and `write_boundary_allows_always_err`:
   Every successful `ASQ8` execution of `processTraceAt7S` requires
   `∃ acc lo hi bs, AspisX2.account_write.write_account_data_v1 acc lo hi bs = .ok (.Ok ())`,
   whereas the adopted write-boundary rows (`poolWriteData` and `poolFrame12`) are implication-only
   and are satisfied by a total, non-failing `writeFn := fun _ _ _ _ => .ok (.Err .InvalidAccountData)`
   under which no write ever succeeds.
5. `processTraceAt7S_implies_setReturnData_and_txLevel`:
   Every successful `processTraceAt7S` run unconditionally implies
   `solana_program.program.set_return_data empty = .ok ()` and
   `∃ h, env.stackHeight = .ok h ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h`
   (both opaque `AspisX2` axioms).
6. `stepTx_terminal_committed_iff`:
   For any `ASQ8` terminal call `cWdr` targeting `pool`, `(stepTx ...).1.1.committed = true` holds
   if and only if `terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true`.
   Hence `AgaveExecutesPoolEntrypointRow` (whose antecedent is `ok = true`) cannot derive
   `committed = true` for `ASQ8` without circularity, and `CpiReturnDataAttributionRow` (which
   relates `solanaSpec` to `AspisX1` physical `hashv`) cannot bridge `terminalWithDigest sdkDigest`
   (`AspisX2.solana_hash.Hash.to_bytes`) to `terminalWithDigest (sharedDigest H0)`
   (`AspisX1.solana_hash.Hash.to_bytes`) without `SameHashBytes` (explicitly NOT adopted 13 Dec 2026;
   `sameHashBytes_obstruction_nonfailing`).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AspisE2E.WitnessV7Obstruction

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisX2.PortS
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Combined32
open AspisRefine.Pool.Combined32.PortS AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.State.Log5
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK claims_box_of_ok)
open AspisBlitzRustAlloc (VerifierSevenAllocsOK not_sevenAllocsOK_verdict_false)
open AspisE2E.PortH AspisE2E.PortH.Night.Sha AspisE2E.PortH.CampaignTrace
open AspisE2E.F16BoundCorollary.PortS (answer answer_eq)
open AspisE2E.NativeJoin AspisE2E.ReleaseIds
open AspisE2E.Obstructions20261213

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Monad-inversion helpers for `Trace` / `Trace32` -/

private theorem from_residual_ne_ok_v7 {α E F : Type} (inst : core.convert.From F E)
    (res : core.result.Result Never E) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α inst res ≠ .ok (.Ok a) := by
  cases res with
  | Ok inf => cases inf
  | Err err =>
    intro h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hOk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective hOk

private theorem plain32_ok_inv {R α : Type} {m : Result α} {l0 l1 : List (Entry32 R)} {a : α}
    (h : plain32 m l0 = .ok (a, l1)) : m = .ok a ∧ l1 = l0 := by
  unfold plain32 at h
  obtain ⟨a0, hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨hm, rfl⟩

private theorem trace32_lift_bind_inv {R α β : Type} {m : Result α}
    {f : α → Trace32 R β} {l0 l1 : List (Entry32 R)} {b : β}
    (h : (do let x ← liftM m; f x) l0 = .ok (b, l1)) :
    ∃ a, m = .ok a ∧ f a l0 = .ok (b, l1) := by
  change (do let (a, l') ← plain32 m l0; f a l') = .ok (b, l1) at h
  obtain ⟨⟨a, l'⟩, hp, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨hm, rfl⟩ := plain32_ok_inv hp
  exact ⟨a, hm, hf⟩

private theorem trace32_bind_inv {R α β : Type} {m : Trace32 R α}
    {f : α → Trace32 R β} {l0 l2 : List (Entry32 R)} {b : β}
    (h : (do let x ← m; f x) l0 = .ok (b, l2)) :
    ∃ a l1, m l0 = .ok (a, l1) ∧ f a l1 = .ok (b, l2) := by
  change (do let (a, l1) ← m l0; f a l1) = .ok (b, l2) at h
  obtain ⟨⟨a, l1⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l1, hm, hf⟩

private theorem plain_ok_inv {R α : Type} {m : Result α} {l0 l1 : List (Entry R)} {a : α}
    (h : plain m l0 = .ok (a, l1)) : m = .ok a ∧ l1 = l0 := by
  unfold plain at h
  obtain ⟨a0, hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨hm, rfl⟩

private theorem trace_lift_bind_inv {R α β : Type} {m : Result α}
    {f : α → Trace R β} {l0 l1 : List (Entry R)} {b : β}
    (h : (do let x ← liftM m; f x) l0 = .ok (b, l1)) :
    ∃ a, m = .ok a ∧ f a l0 = .ok (b, l1) := by
  change (do let (a, l') ← plain m l0; f a l') = .ok (b, l1) at h
  obtain ⟨⟨a, l'⟩, hp, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨hm, rfl⟩ := plain_ok_inv hp
  exact ⟨a, hm, hf⟩

private theorem trace_bind_inv {R α β : Type} {m : Trace R α}
    {f : α → Trace R β} {l0 l2 : List (Entry R)} {b : β}
    (h : (do let x ← m; f x) l0 = .ok (b, l2)) :
    ∃ a l1, m l0 = .ok (a, l1) ∧ f a l1 = .ok (b, l2) := by
  change (do let (a, l1) ← m l0; f a l1) = .ok (b, l2) at h
  obtain ⟨⟨a, l1⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l1, hm, hf⟩

private theorem write_ok_implies_write_account_data_ok {R : Type}
    (acc : solana_account_info.AccountInfo) (lo hi : Usize) (s : Slice U8)
    (init out : List (Entry R))
    (h : AspisRefine.Pool.Combined30.write acc lo hi s init = .ok (.Ok (), out)) :
    account_write.write_account_data_v1 acc lo hi s = .ok (.Ok ()) := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨ans, hw, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, _⟩
  exact hw

private theorem terminalWrites_implies_write_ok {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (marker_image : Array U8 208#usize) (created_marker_data_len : Option Usize)
    (init out : List (Entry R))
    (h : terminalWrites accounts layout lane verified marker_image created_marker_data_len init =
      .ok (.Ok (), out)) :
    ∃ acc lo hi s, account_write.write_account_data_v1 acc lo hi s = .ok (.Ok ()) := by
  unfold terminalWrites at h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
  obtain ⟨⟨_, pw, _⟩, _, h⟩ := trace_lift_bind_inv h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
  obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
  obtain ⟨r, _, h⟩ := trace_lift_bind_inv h
  cases r with
  | Err _ => have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
  | Ok _ =>
    obtain ⟨r1, _, h⟩ := trace_lift_bind_inv h
    cases r1 with
    | Err _ => have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
    | Ok _ =>
      obtain ⟨r2, _, h⟩ := trace_lift_bind_inv h
      cases r2 with
      | Err _ => have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
      | Ok _ =>
        obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
        obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
        obtain ⟨b, _, h⟩ := trace_lift_bind_inv h
        cases b with
        | false =>
          obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
          have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
        | true =>
          obtain ⟨b1, _, h⟩ := trace_lift_bind_inv h
          cases b1 with
          | false =>
            obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
            have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
          | true =>
            obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
            obtain ⟨b2, _, h⟩ := trace_lift_bind_inv h
            cases b2 with
            | false =>
              obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
              have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
            | true =>
              obtain ⟨_, _, h⟩ := trace_lift_bind_inv h
              obtain ⟨r3, l1, hw1, h⟩ := trace_bind_inv h
              cases r3 with
              | Err _ => have ⟨hE, _⟩ := plain_ok_inv h; cases Result.ok_injective hE
              | Ok u =>
                cases u
                exact ⟨_, _, _, _, write_ok_implies_write_account_data_ok _ _ _ _ _ _ hw1⟩

/-! ## 2. Stage extraction from `terminalCallSucceeded = true` -/

/-- Unpacking `terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H0) = true` yields:
1. `c.inst = solana`, `c.pool = pool`, `c.initial = []`;
2. `load_terminal_inputs_v1 pool c.accounts c.data = .ok (.Ok inputs)`;
3. an accepting `Stage2.entry (Stage2.finish (dig H0))` verifier call `c_v`. -/
theorem terminalCallSucceeded_extracts_stages
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (c : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H0) = true) :
    c.inst = solana ∧ c.pool = pool ∧ c.initial = [] ∧
    (∃ inputs : pair_forest.TerminalInputsV1,
      pair_forest.load_terminal_inputs_v1 pool c.accounts c.data = .ok (.Ok inputs)) ∧
    (∃ (c_v : EntryContext) (bytes : ResultBytes),
      Stage2.entry (Stage2.finish (dig H0)) c_v.program_id c_v.accounts c_v.data c_v.current_slot =
        .ok (.Ok bytes)) := by
  unfold terminalCallSucceeded at hSucc
  obtain ⟨hInst, hPool, hInit, hAns⟩ := of_decide_eq_true hSucc
  have hRun : ∃ out, (ShaCall.terminal c).run dc lc H0 = .ok ((.Ok (), (), ()), out) := by
    cases hOpt : answer ((ShaCall.terminal c).run dc lc H0) with
    | none => rw [hOpt] at hAns; cases hAns
    | some p =>
      rw [hOpt] at hAns
      rcases p with ⟨⟨res, rt, host⟩, out⟩
      cases res with
      | Err _ => cases hAns
      | Ok u =>
        cases u; cases rt; cases host
        exact ⟨out, (answer_eq _ ((core.result.Result.Ok (), (), ()), out)).mp hOpt⟩
  obtain ⟨out, hRunEq⟩ := hRun
  change terminalWithDigest (sharedDigest H0) (oracleSpec dc lc H0)
      c.inst c.pool c.accounts c.data c.slot c.rent c.runtime c.host c.initial =
      .ok ((.Ok (), (), ()), out) at hRunEq
  rw [hInst, hPool, hInit] at hRunEq
  have trace : terminalWithDigest (sharedDigest H0) (oracleSpec dc lc H0)
      solana pool c.accounts c.data c.slot c.rent () () [] = .ok ((.Ok (), (), ()), out) := by
    cases c.runtime; cases c.host; exact hRunEq
  have raw := trace
  unfold terminalWithDigest at raw
  obtain ⟨loaded, hLoad, raw⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
  cases loaded with
  | Err err =>
    cases Result.ok_injective (show Result.ok ((.Err err, (), ()), ([] : List (Entry32 Unit))) =
      Result.ok ((core.result.Result.Ok (), (), ()), out) from raw)
  | Ok inputs =>
    obtain ⟨⟨⟨prep, rt⟩, l1⟩, hp, later⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
    obtain ⟨⟨⟨status, rt', host⟩, l2⟩, hvp, final⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ later
    obtain ⟨prepared, checked, hp', hvp', _, _⟩ :=
      terminalWithDigest_loaded_returns dc lc H0 solana pool c.accounts c.data inputs c.slot c.rent
        () () [] out _ hLoad trace
    have eqp := Result.ok_injective (hp'.symm.trans hp)
    subst prepared
    have eqv := Result.ok_injective (hvp'.symm.trans hvp)
    subst checked
    cases prep with
    | Err err =>
      change Result.ok ((core.result.Result.Err err, rt', host), l2) =
        Result.ok ((core.result.Result.Ok (), (), ()), out) at final
      cases Result.ok_injective final
    | Ok fields =>
      rcases fields with ⟨layout, ready, plan, fp, created⟩
      cases status with
      | Err err =>
        change plain32 (Result.ok (core.result.Result.Err err, rt', host)) l2 =
          Result.ok ((core.result.Result.Ok (), (), ()), out) at final
        simp only [plain32, Aeneas.Std.bind_ok] at final
        cases Result.ok_injective final
      | Ok verVal =>
        unfold verifyPrepared at hvp'
        dsimp only at hvp'
        obtain ⟨⟨⟨status', host'⟩, log'⟩, hVerTr, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hvp'
        have same : ((status', rt, host'), log') = ((.Ok verVal, rt', host), l2) :=
          Result.ok_injective hRest
        have hStEq : status' = .Ok verVal := congrArg (fun x => x.1.1) same
        subst hStEq
        have hVerSim : pair_forest.verify_terminal_v1 (oracleSpec dc lc H0).host
            pool c.accounts inputs layout c.slot () = .ok (.Ok verVal, host') := by
          obtain ⟨log30, hVer30, _⟩ := liftTrace30_inv _ l1 log' _ hVerTr
          have hs := verifyTrace_simulationS (sp := oracleSpec dc lc H0) (R := Unit)
            pool c.accounts inputs layout c.slot () []
          unfold Projects at hs
          rw [hVer30, bind_ok] at hs
          exact hs.symm
        rw [oracleSpec_host] at hVerSim
        obtain ⟨_, master, checkpoint, lane, registry, verifier, proof, verifierCheckpoint,
            authenticated, _, _, _, hHost, _, _⟩ :=
          AspisRefine.Pool.verify_terminal_calls (oracleTerminalHost dc lc H0)
            pool c.accounts inputs layout c.slot () host' verVal hVerSim
        dsimp only [oracleTerminalHost] at hHost
        obtain ⟨rPlan, _, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
        cases rPlan with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at hHost
        | Ok plan0 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hHost
          obtain ⟨⟨rInv, _⟩, hInv, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
          have hInvEq : rInv = .Ok authenticated := congrArg Prod.fst (Result.ok_injective hHost)
          rw [hInvEq] at hInv
          obtain ⟨_, _, _, _, _, hCall, _⟩ :=
            AspisRefine.Pool.runtime_acceptance_call (oracleVerifierRuntime dc lc H0)
              plan0 proof master checkpoint lane registry verifier verifierCheckpoint () () authenticated hInv
          dsimp only [oracleVerifierRuntime] at hCall
          obtain ⟨p, _, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          obtain ⟨rStage, hStage, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          cases rStage with
          | Err _ =>
            simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hCall
          | Ok bytes =>
            exact ⟨hInst, hPool, hInit, ⟨inputs, hLoad⟩,
              ⟨⟨plan0.selected_verifier, p.1, plan0.request_bytes.slice, p.2⟩, bytes, hStage⟩⟩

/-! ## 3. Formal Obstruction Theorems (Rule 6) -/

/-- **Obstruction 1 (`ClaimsBoxOK`, explicitly NOT adopted 13 Dec 2026)**:
Every accepting `terminalCallSucceeded` run unconditionally implies `AspisBlitzRustClean.ClaimsBoxOK`
with ZERO extra assumptions (not even `ContractAny` or `ContractReserve`).
Combined with `Obstructions20261213.claimsBoxOK_obstruction_{tryReserve,intoBox,tryFrom}`, no
closed proof from the frozen translations and adopted rows can construct an accepting `ASQ8`
withdrawal without adopting `ClaimsBoxOK` or an equivalent liveness row. -/
theorem terminalCallSucceeded_implies_claimsBoxOK
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (c : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H0) = true) :
    ClaimsBoxOK := by
  obtain ⟨_, _, _, _, ⟨c_v, bytes, hStage⟩⟩ :=
    terminalCallSucceeded_extracts_stages dc lc H0 pool c hSucc
  obtain ⟨s, pub, proof, _, _, hFin⟩ :=
    Stage2.entry_success (Stage2.finish (dig H0)) c_v.program_id c_v.accounts c_v.data c_v.current_slot bytes hStage
  unfold Stage2.finish at hFin
  obtain ⟨rVer, hVer, hFin⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hFin
  cases rVer with
  | Err e =>
    obtain ⟨rMap, hMap, hFin⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hFin
    have hMapErr : ∃ e', rMap = .Err e' := by
      unfold core.result.Result.map_err at hMap
      obtain ⟨e', _, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hMap
      exact ⟨e', (Result.ok_injective heq).symm⟩
    obtain ⟨e', rfl⟩ := hMapErr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at hFin
  | Ok u =>
    cases u
    obtain ⟨_, prepared, gout, scratch, _, source, _, _, hpath, _, hcont, _⟩ :=
      AspisRefine.Parser.verify_success_parser_cut (dig H0) pub proof () .NONE hVer
    have hbuf := AspisRefine.Parser.allocated_cut_buffered proof scratch source hpath
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprefix⟩ :=
      (AspisRefine.Parser.packed_buffered_path_iff proof source).mp hbuf
    obtain ⟨sem, hs, _⟩ := AspisRefine.Parser.prepare_prefix_success (dig H0) pub () .NONE _ gout source prepared hcont
    have hverify := AspisRefine.Parser.prefix_semantic_call (dig H0) pub () source sem hprefix hs
    obtain ⟨p, _, _, _, _, _, _, claims, _, _, _, _, _, _, _, _, _, hclaims, _⟩ :=
      AspisRefine.SemanticTranscript.verified_carried_fields H0 pub source.1.semantic sem hverify
    exact claims_box_of_ok p claims hclaims

/-- **Obstruction 2 (`VerifierSevenAllocsOK`, unadopted)**:
Under adopted `ContractAny` and `ContractReserve`, every accepting `terminalCallSucceeded` run
implies `AspisBlitzRustAlloc.VerifierSevenAllocsOK`. -/
theorem terminalCallSucceeded_implies_sevenAllocsOK
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (c : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H0) = true) :
    VerifierSevenAllocsOK := by
  obtain ⟨_, _, _, _, ⟨c_v, bytes, hStage⟩⟩ :=
    terminalCallSucceeded_extracts_stages dc lc H0 pool c hSucc
  have hVerdict : rustVerdict H0 c_v = true :=
    (stage2_entry_ok_rustVerdict_true D d ContractAny H0 c_v bytes hStage).1
  by_contra hNo
  exact Bool.noConfusion (hVerdict.symm.trans (not_sevenAllocsOK_verdict_false ContractReserve hNo c_v H0))

/-- **Obstruction 3 (Opaque frozen `AspisX1` program IDs)**:
Every accepting `terminalCallSucceeded` run binds the opaque axioms
`AspisX1.r1_pool_adapter.pool_program_id` and `AspisX1.r1_pool_adapter.registry_program_id`. -/
theorem terminalCallSucceeded_implies_programIds_bound
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (c : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H0) = true) :
    ∃ p reg, Binds p reg := by
  obtain ⟨_, _, _, _, ⟨c_v, bytes, hStage⟩⟩ :=
    terminalCallSucceeded_extracts_stages dc lc H0 pool c hSucc
  obtain ⟨p, reg, hBinds, _⟩ :=
    entry_authenticates (Stage2.finish (dig H0)) c_v.program_id c_v.accounts c_v.data c_v.current_slot bytes hStage
  exact ⟨p, reg, hBinds⟩

private theorem slice_take4_eq_iff_v7 (data : Slice U8) (bs : List U8) (hbs : bs.length = 4)
    (hTake : data.val.take 4 = bs) :
    4 ≤ data.val.length ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := 4#usize } =
      .ok (Array.to_slice (Array.make 4#usize bs hbs)) := by
  have hLen4 : 4 ≤ data.val.length := by
    have h1 := congrArg List.length hTake
    rw [List.length_take, hbs] at h1
    omega
  refine ⟨hLen4, ?_⟩
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    UScalar.ofNatCore_val_eq]
  have hLen' : 4 ≤ data.length := hLen4
  rw [ite_eq_left hLen']
  apply congrArg Result.ok
  apply Slice.ext
  simp [Array.to_slice, hTake]

/-- **Obstruction 4a (`write_account_data_v1` required on `ASQ8` `processTraceAt7S`)**:
Every successful `ASQ8` execution of `processTraceAt7S` requires at least one `.ok (.Ok ())`
return from the opaque axiom `AspisX2.account_write.write_account_data_v1`. -/
theorem processTraceAt7S_withdrawal_implies_write_ok
    (sp : TerminalSpec) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hMagic : hasTerminalMagic data)
    (hTrace : processTraceAt7S sp env pool accounts data [] = .ok (.Ok (), log)) :
    ∃ acc lo hi bs, account_write.write_account_data_v1 acc lo hi bs = .ok (.Ok ()) := by
  unfold processTraceAt7S at hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv hTrace
  obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv hTrace
  obtain ⟨cf, _, hTrace⟩ := trace32_lift_bind_inv hTrace
  cases cf with
  | Break _ =>
    have ⟨hF, _⟩ := plain32_ok_inv hTrace
    exact False.elim (from_residual_ne_ok_v7 _ _ _ hF)
  | Continue _ =>
    obtain ⟨hLen4, hCut⟩ := slice_take4_eq_iff_v7 data [65#u8, 83#u8, 81#u8, 56#u8] rfl hMagic
    have hNotLt : ¬ Slice.len data < 4#usize := by
      change ¬ data.val.length < 4; omega
    rw [ite_eq_right hNotLt] at hTrace
    obtain ⟨r1, l1, hDisp, hTrace⟩ := trace32_bind_inv hTrace
    have hL1Eq : l1 = log ∧ r1 = .Ok (.Ok ()) := by
      cases r1 with
      | Err _ =>
        have ⟨hE, _⟩ := plain32_ok_inv hTrace; cases Result.ok_injective hE
      | Ok res =>
        cases res with
        | Ok u =>
          cases u
          have ⟨_, hEq⟩ := plain32_ok_inv hTrace
          exact ⟨hEq.symm, rfl⟩
        | Err _ =>
          obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv hTrace
          obtain ⟨_, _, hTrace⟩ := trace32_lift_bind_inv hTrace
          have ⟨hE, _⟩ := plain32_ok_inv hTrace; cases Result.ok_injective hE
    rcases hL1Eq with ⟨rfl, rfl⟩
    unfold dispatchTraceAt7S at hDisp
    obtain ⟨m, hm, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hmEq : m = Array.to_slice (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8]) :=
      Result.ok_injective (hm.symm.trans hCut)
    subst hmEq
    obtain ⟨s0, hs0, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hs0Eq : s0 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8]).to_slice :=
      Result.ok_injective hs0.symm
    subst hs0Eq
    obtain ⟨b0, hb0, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hb0F : b0 = false := by
      have h := Result.ok_injective (hb0.symm.trans (AspisRefine.PoolHash3.byte_slice_eq3 _ _))
      rw [h]; decide
    subst hb0F
    simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s1, hs1, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hs1Eq : s1 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8]).to_slice :=
      Result.ok_injective hs1.symm
    subst hs1Eq
    obtain ⟨b1, hb1, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hb1F : b1 = false := by
      have h := Result.ok_injective (hb1.symm.trans (AspisRefine.PoolHash3.byte_slice_eq3 _ _))
      rw [h]; decide
    subst hb1F
    simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s2, hs2, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hs2Eq : s2 = (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8]).to_slice :=
      Result.ok_injective hs2.symm
    subst hs2Eq
    obtain ⟨b2, hb2, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hb2F : b2 = false := by
      have h := Result.ok_injective (hb2.symm.trans (AspisRefine.PoolHash3.byte_slice_eq3 _ _))
      rw [h]; decide
    subst hb2F
    simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
    obtain ⟨s3, hs3, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hs3Eq : s3 = (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8]).to_slice :=
      Result.ok_injective hs3.symm
    subst hs3Eq
    obtain ⟨b3, hb3, hDisp⟩ := trace32_lift_bind_inv hDisp
    have hb3T : b3 = true := by
      have h := Result.ok_injective (hb3.symm.trans (AspisRefine.PoolHash3.byte_slice_eq3 _ _))
      rw [h]; decide
    subst hb3T
    simp only [↓reduceIte] at hDisp
    obtain ⟨_, _, hDisp⟩ := trace32_lift_bind_inv hDisp
    obtain ⟨cfC, _, hDisp⟩ := trace32_lift_bind_inv hDisp
    cases cfC with
    | Break _ =>
      have ⟨hF, _⟩ := plain32_ok_inv hDisp
      exact False.elim (from_residual_ne_ok_v7 _ _ _ hF)
    | Continue clk =>
      obtain ⟨_, _, hDisp⟩ := trace32_lift_bind_inv hDisp
      obtain ⟨cfR, _, hDisp⟩ := trace32_lift_bind_inv hDisp
      cases cfR with
      | Break _ =>
        have ⟨hF, _⟩ := plain32_ok_inv hDisp
        exact False.elim (from_residual_ne_ok_v7 _ _ _ hF)
      | Continue rent =>
        obtain ⟨⟨rw2, rt⟩, lWdr, hRun, hDisp⟩ := trace32_bind_inv hDisp
        have ⟨hOk, hEqL⟩ := plain32_ok_inv hDisp
        subst hEqL
        have hrw : rw2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
        subst hrw
        unfold run32S at hRun
        obtain ⟨⟨ans, st', hOut⟩, lT, hTerm, hPure⟩ := trace32_bind_inv hRun
        have hEqPure := Result.ok_injective hPure
        rcases Prod.mk.inj hEqPure with ⟨hPair, hLT⟩
        subst hLT
        have hAns : ans = .Ok () := congrArg Prod.fst hPair
        subst hAns
        obtain ⟨inputs, layout, _, _, _, created, _, _, verified, _, _, image,
          _, _, _, l4, _, _, _, _, _, _, _, hWr⟩ :=
          terminalTrace32_stagesS solana pool accounts data clk.slot rent () st' () hOut [] lT hTerm
        unfold terminalWrites32 at hWr
        obtain ⟨log30, hWr30, _⟩ := liftTrace30_inv _ l4 lT _ hWr
        exact terminalWrites_implies_write_ok accounts layout inputs.lane verified image created [] log30 hWr30

/-- **Obstruction 4b (Adopted write boundary is implication-only; allows always-`Err` writes)**:
Abstracting `AspisX2.account_write.write_account_data_v1` as `writeFn`, the exact adopted
write-boundary rows (`poolWriteData` and `poolFrame12`) are satisfied by the total, non-failing
interpretation `writeFn := fun _ _ _ _ => .ok (.Err .InvalidAccountData)`, under which NO write
ever succeeds (whereas `processTraceAt7S_withdrawal_implies_write_ok` requires a `.ok (.Ok ())` write). -/
theorem write_boundary_allows_always_err :
    ∃ (writeFn : solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
        Result (core.result.Result Unit solana_program_error.ProgramError))
      (writePost : WriteDataPostState),
      (∀ acc lo hi s, ∃ r, writeFn acc lo hi s = .ok r) ∧
      (∀ acc lo hi s before,
        lo.val ≤ hi.val → hi.val - lo.val = s.val.length →
        hi.val ≤ (before acc.key).copied_data.deref.val.length →
        writeFn acc lo hi s = .ok (.Ok ()) →
        (writePost acc lo hi s before acc.key).copied_owner = (before acc.key).copied_owner ∧
        (writePost acc lo hi s before acc.key).copied_lamports = (before acc.key).copied_lamports ∧
        (writePost acc lo hi s before acc.key).copied_data.deref.val =
          (before acc.key).copied_data.deref.val.take lo.val ++ s.val ++
          (before acc.key).copied_data.deref.val.drop hi.val ∧
        ∀ k, k ≠ acc.key → writePost acc lo hi s before k = before k) ∧
      AspisContracts.AccountWriteBoundary.poolFrame12 writePost ∧
      ¬ ∃ acc lo hi s, writeFn acc lo hi s = .ok (.Ok ()) := by
  refine ⟨fun _ _ _ _ => .ok (.Err .InvalidAccountData), fun _ _ _ _ st => st,
    fun _ _ _ _ => ⟨.Err .InvalidAccountData, rfl⟩, ?_,
    fun _ _ _ _ _ _ _ => rfl, ?_⟩
  · intro _ _ _ _ _ _ _ _ h
    exact absurd (Result.ok_injective h) (by simp)
  · rintro ⟨_, _, _, _, h⟩
    exact absurd (Result.ok_injective h) (by simp)

/-- **Obstruction 5 (Opaque entry syscalls in `processTraceAt7S`)**:
Every successful `processTraceAt7S` run unconditionally implies
`solana_program.program.set_return_data empty = .ok ()` and
`∃ h, env.stackHeight = .ok h ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h`. -/
theorem processTraceAt7S_implies_setReturnData_and_txLevel
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTrace : processTraceAt7S sp env pool accounts data [] = .ok (.Ok (), log)) :
    solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok () ∧
    ∃ h : Usize, env.stackHeight = .ok h ∧
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h := by
  unfold processTraceAt7S at hTrace
  obtain ⟨s, hs, hTrace⟩ := trace32_lift_bind_inv hTrace
  have hsEq : s = Array.to_slice (Std.Array.empty U8) := Result.ok_injective hs.symm
  subst hsEq
  obtain ⟨u, hSetRet, hTrace⟩ := trace32_lift_bind_inv hTrace
  cases u
  obtain ⟨h, hStack, hTrace⟩ := trace32_lift_bind_inv hTrace
  obtain ⟨r, hReq, hTrace⟩ := trace32_lift_bind_inv hTrace
  obtain ⟨cf, hBr, hTrace⟩ := trace32_lift_bind_inv hTrace
  cases cf with
  | Break _ =>
    have ⟨hF, _⟩ := plain32_ok_inv hTrace
    exact False.elim (from_residual_ne_ok_v7 _ _ _ hF)
  | Continue _ =>
    have hrOk : r = .Ok () := by
      cases r with
      | Ok u => cases u; rfl
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hBr
    subst hrOk
    unfold processor.require_transaction_level_invocation_v1 at hReq
    obtain ⟨txH, hTxH, hIf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hReq
    by_cases hNe : (h != txH) = true
    · rw [ite_eq_left hNe] at hIf
      obtain ⟨_, _, hErr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hIf
      cases Result.ok_injective hErr
    · have hEq : h = txH := by
        by_contra hDiff
        exact hNe (bne_iff_ne.mpr hDiff)
      subst hEq
      exact ⟨hSetRet, h, hStack, hTxH⟩

/-- **Obstruction 6 (`stepTx` terminal commitment equivalence + `SameHashBytes` gap)**:
On any `ASQ8` terminal call `cWdr` targeting `pool`, `stepTx` sets `committed = true` if and only if
`terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true`.
Consequently:
1. `AgaveExecutesPoolEntrypointRow` (which requires `ok = true` as antecedent) cannot derive
   `committed = true` for `ASQ8` without circularity;
2. Bridging a `solanaSpec` trace (`terminalWithDigest sdkDigest`, using `AspisX2.solana_hash.Hash.to_bytes`)
   with `CpiReturnDataAttributionRow` + `RuntimeSha256Value.digest H0` (`AspisX1.solana_hash.Hash.to_bytes`)
   to `oracleSpec dc lc H0` (`terminalWithDigest (sharedDigest H0)`) requires `SameHashBytes`,
   which is formally independent of `RuntimeSha256Value.digest H0` (`sameHashBytes_obstruction_nonfailing`)
   and explicitly NOT adopted by owner decision (13 Dec 2026). -/
theorem stepTx_terminal_committed_iff
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool : solana_pubkey.Pubkey) (runner : CampaignValidatorRunner pool)
    (st : PhysicalAccountState) (cWdr : TerminalCall Unit) (own : ShaHistory)
    (hPool : cWdr.pool = pool) (hMagic : hasTerminalMagic cWdr.data) :
    (stepTx pool runner st ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, own⟩).1.1.committed = true ↔
      terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true := by
  dsimp only [stepTx]
  rw [ite_eq_left ⟨hPool, hMagic⟩]

/-- Re-export of the combined formal obstructions on `ClaimsBoxOK` and `SameHashBytes`
from `E2ESameHashAndClaimsBoxObstruction` for single-file self-containedness. -/
theorem unadopted_obstructions_summary (K : AspisRefine.Oracle) :
    (∃ tryReserve, TryReservePreserves tryReserve ∧ ¬ ClaimsBoxOKParam tryReserve stdIntoBox stdBoxTryFrom) ∧
    (∃ (Hash : Type) (hashv : AspisRefine.Parts → Result Hash)
       (toBytes1 toBytes2 : Hash → Result (Array U8 32#usize)),
       DigestParam hashv toBytes1 K ∧
       (∀ h, ∃ out, toBytes2 h = .ok out) ∧
       ¬ SameHashBytesParam hashv toBytes1 toBytes2) :=
  ⟨claimsBoxOK_obstruction_tryReserve, sameHashBytes_obstruction_nonfailing K⟩

#print axioms terminalCallSucceeded_extracts_stages
#print axioms terminalCallSucceeded_implies_claimsBoxOK
#print axioms terminalCallSucceeded_implies_sevenAllocsOK
#print axioms terminalCallSucceeded_implies_programIds_bound
#print axioms processTraceAt7S_withdrawal_implies_write_ok
#print axioms write_boundary_allows_always_err
#print axioms processTraceAt7S_implies_setReturnData_and_txLevel
#print axioms stepTx_terminal_committed_iff
#print axioms unadopted_obstructions_summary

end AspisE2E.WitnessV7Obstruction
