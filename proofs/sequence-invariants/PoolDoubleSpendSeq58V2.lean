import PoolDoubleSpendSeq58
import PoolCarriedBorrow
import AspisPaymentCodecTypes

/-!
Second pass (gm-dsinv2): non-vacuous Pool sequence nullifier-uniqueness
corollary and S1-post (`hWithdrawalMarkerPost`) discharge.

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); nothing here is adopted except rows already adopted
on main and `CandidateRuntimePoolOwnerWrite` (adopted by owner 8 Dec ~21:04 UTC /
soundness lead 21:10 UTC).

Changes from `PoolDoubleSpendSeq58.lean` (Pass 1):
1. **Non-vacuity**: `paymentNullifier` is no longer a free parameter. It is
   concretely defined as `txPaymentNullifier pool : ObservedTransaction13 → Option (Array U32 8#usize)`,
   reading the Pool's own `pair_forest.load_terminal_inputs_v1` request and
   extracting `PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public`
   from the transaction's sole root instruction.
   - Discharged: `withdrawal_txPaymentNullifier_eq` and
     `withdrawalFee_txPaymentNullifier_eq` prove that EVERY `Tx49.withdrawal`
     and `TxFee49.withdrawalFee` satisfies `txPaymentNullifier pool t = some n`
     for that decoded request's nullifier `n`.
   - Discharged: `foreign_txPaymentNullifier_none` and
     `token_txPaymentNullifier_none` (and `failed` is skipped by `committed = false`),
     narrowing `hNonWithdrawalNoNullifier` to `NonTerminalPoolTx58` (`deposit49`, `checkpoint`).
   - Verifier link: `verifier_nullifier_eq_pool_nullifier` states the exact link
     to the verifier's decoded nullifier under the named hypothesis matching
     `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` (on `archive wip/e2e`,
     not importable on `main 61abe449c8f`).
2. **S1-post (`hWithdrawalMarkerPost`) discharged**:
   `terminal_root_marker_post`, `withdrawal_marker_post_discharged`, and
   `withdrawalFee_marker_post_discharged` discharge both `owner = pool` and
   `copied_data.deref.val = image.val` (for an `encode_pool_v1_nullifier_marker`
   output `image`) from `AspisMarkerFullFold33.root_marker_size` (:200),
   `EntryOwner` (already inside `WithdrawAntecedent18w`/`FeeAntecedent19w`),
   and the marker image write in `write_terminal_accounts_v1`
   (`run_marker_write_provenance` + `AspisRefine.State.marker_last_write`),
   inheriting the 18 adopted runtime/SDK rows of `root_marker_size` plus
   `AspisContracts.RuntimeFaithful31` (unadopted owner proposal).
3. **`hPoolPreserve`** is intentionally NOT attempted in this job (separate job).
4. **`hForeignPoolFrame`** (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec ~21:04 UTC /
   21:10 UTC) is retained as an explicit adopted runtime row.
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.PoolSeq58V2

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8 AspisRefine.State.MarkerFold33
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix24 AspisRefine.BorrowFix41
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44 AspisRefine.BorrowFix49
open AspisRefine.BorrowFix51 AspisRefine.BorrowFix58 AspisRefine.Fee27 AspisRefine.FeeL1
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultCons
open AspisSequenceInvariants AspisSequenceInvariants.PoolSeq58 AspisSequenceInvariants.CarriedBorrow

attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Concrete Non-Vacuous Nullifier Extractor -/

/-- Concrete nullifier extractor for an observed transaction: on a single-root
Pool instruction whose `load_terminal_inputs_v1` succeeds and yields a request
nullifier, returns `some n`; otherwise `none`. -/
def txPaymentNullifier (pool : solana_pubkey.Pubkey) (t : ObservedTransaction13) :
    Option (Array U32 8#usize) :=
  match t.1.instructions with
  | [.call ix infos _ _ _ _ _] =>
    if ix.program_id = pool then
      if h : ∃ (inputs : pair_forest.TerminalInputsV1) (n : Array U32 8#usize),
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok n then
        some (Classical.choose (Classical.choose_spec h))
      else none
    else none
  | _ => none

/-- Helper: when `t` has a single root Pool call whose `load_terminal_inputs_v1`
and `nullifier` succeed, `txPaymentNullifier pool t = some n`. -/
private theorem txPaymentNullifier_of_call
    {pool : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {s : Bool} {body : Execution21}
    {inputs : pair_forest.TerminalInputsV1} {n : Array U32 8#usize}
    (hInst : t.1.instructions = [.call ix infos sg b a s body])
    (hProg : ix.program_id = pool)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    txPaymentNullifier pool t = some n := by
  unfold txPaymentNullifier
  rw [hInst]
  have hex : ∃ (inputs' : pair_forest.TerminalInputsV1) (n' : Array U32 8#usize),
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs') ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs'.request.public = .ok n' := ⟨inputs, n, hLoad, hNull⟩
  simp only [hProg, ↓reduceIte, hex, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec hex)
  have hInEq : Classical.choose hex = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.1.symm.trans hLoad))
  have hN1 : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok (Classical.choose (Classical.choose_spec hex)) :=
    hInEq ▸ hSpec.2
  exact congrArg some (Result.ok_injective (hN1.symm.trans hNull))

private theorem thread21_nil_eq {s1 s2 : PhysicalAccountState}
    (h : Thread21 [] s1 s2) : s1 = s2 := by
  cases h; rfl

/-- Extract `t.1.after = root.post` from `TxFacts41`. -/
private theorem txFacts41_after_eq_root_post
    {pool token system : solana_pubkey.Pubkey} {root : Execution21}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (facts : TxFacts41 pool token system root t rss) :
    t.1.after = root.post := by
  have hAfter : t.1.after = t.1.tentative := by
    unfold Transaction21.after
    rw [facts.committed]
    rfl
  have hInst : t.1.instructions = [root] := facts.rootEnumeration.trans facts.soleRoot
  have hTh := facts.threading
  rw [hInst] at hTh
  cases hTh with
  | cons _ _ _ _ _ hTail =>
    exact hAfter.trans (thread21_nil_eq hTail).symm

/-- Index 4 of `Entry18 a` is `a 4`. -/
private theorem entry18_index4 (a : Fin 18 → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by
  simp [Entry18, Slice.index_usize, Slice.from_val]

/-- Index 4 of `Entry19 a` is `a 4`. -/
private theorem entry19_index4 (a : Fin 19 → solana_account_info.AccountInfo) :
    Slice.index_usize (Entry19 a) 4#usize = .ok (a 4) := by
  simp [Entry19, Slice.index_usize, Slice.from_val]

/-- Non-vacuity discharged for `Tx49.withdrawal`: `txPaymentNullifier pool t`
equals `some n` where `n` is the nullifier of the Pool's `load_terminal_inputs_v1`
request. -/
theorem withdrawal_txPaymentNullifier_eq
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {m : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (ant : WithdrawAntecedent18w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top m)
    (facts : TxFacts41 pool token system root t rss) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1),
      pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      txPaymentNullifier pool t = some payload.nullifier := by
  have hData : entryIx.data.slice = data := ant.2.1
  have hSites : AtSuccessfulSites18 pool token a data slot rent runtime runtimeOut root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hReached : AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry18 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProc : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (), runtimeOut) :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨inputsS, header, marker, plan, verified, dispatch, append, _, _, _, hSrc, _⟩ :=
    source24w ant
  obtain ⟨b, v, c, w1, w2, w3, w4, tokenBody, entryIx', _, hProg', _, hRoot', _⟩ :=
    hSites inputsS header marker plan verified dispatch append hSrc
  obtain ⟨_, sg, b0, a0, s0, body0, hRoot⟩ := hReached
  have hIxEq : entryIx' = entryIx := by
    have hEq := hRoot'.symm.trans hRoot
    cases hEq
    rfl
  subst hIxEq
  obtain ⟨inputs, _, payload, _, _, hLoad, hNull, _, _, _⟩ :=
    terminal_marker_image pool (Entry18 a) data slot rent runtime runtimeOut hProc
  refine ⟨inputs, payload, hLoad, hNull, ?_⟩
  have hInst : t.1.instructions = [root] := facts.rootEnumeration.trans facts.soleRoot
  rw [hRoot] at hInst
  rw [← hData] at hLoad
  exact txPaymentNullifier_of_call hInst hProg' hLoad hNull

/-- Non-vacuity discharged for `TxFee49.withdrawalFee`: `txPaymentNullifier pool t`
equals `some n` where `n` is the nullifier of the Pool's `load_terminal_inputs_v1`
request. -/
theorem withdrawalFee_txPaymentNullifier_eq
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {m : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (ant : FeeAntecedent19w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top m)
    (facts : TxFacts41 pool token system root t rss) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1),
      pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      txPaymentNullifier pool t = some payload.nullifier := by
  have hData : entryIx.data.slice = data := ant.2.1
  have hSites : AtSuccessfulSites19 pool token a data slot rent runtime runtimeOut root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hReached : AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry19 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProc : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) data slot rent runtime =
      .ok (.Ok (), runtimeOut) :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨inputsS, header, marker, plan, fplan, verified, dispatch, append, _, _, _, _, hSrc, _⟩ :=
    source19w ant
  obtain ⟨b, v, c, d, w1, w2, w3, w4, tokenBody, feeBody, entryIx', _, hProg', _, hRoot', _⟩ :=
    hSites inputsS header marker plan fplan verified dispatch append hSrc
  obtain ⟨_, sg, b0, a0, s0, body0, hRoot⟩ := hReached
  have hIxEq : entryIx' = entryIx := by
    have hEq := hRoot'.symm.trans hRoot
    cases hEq
    rfl
  subst hIxEq
  obtain ⟨inputs, _, payload, _, _, hLoad, hNull, _, _, _⟩ :=
    terminal_marker_image pool (Entry19 a) data slot rent runtime runtimeOut hProc
  refine ⟨inputs, payload, hLoad, hNull, ?_⟩
  have hInst : t.1.instructions = [root] := facts.rootEnumeration.trans facts.soleRoot
  rw [hRoot] at hInst
  rw [← hData] at hLoad
  exact txPaymentNullifier_of_call hInst hProg' hLoad hNull

/-- Foreign transactions (`ForeignOnly43`) always have `txPaymentNullifier pool t = none`. -/
theorem foreign_txPaymentNullifier_none
    {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    (hEnum : t.1.instructions = t.2.map Prod.fst)
    (hFor : ∀ r ∈ t.2, ForeignOnly43 pool token r.1) :
    txPaymentNullifier pool t = none := by
  unfold txPaymentNullifier
  cases hInst : t.1.instructions with
  | nil => rfl
  | cons e rest =>
    cases rest with
    | cons _ _ => simp
    | nil =>
      cases e with
      | atom _ _ => rfl
      | seq _ _ => rfl
      | call ix infos sg b a s body =>
        have hMem : Execution21.call ix infos sg b a s body ∈ t.2.map Prod.fst := by
          rw [← hEnum, hInst]
          simp
        obtain ⟨r, hr, hre⟩ := List.mem_map.mp hMem
        have hF := hFor r hr
        rw [hre] at hF
        simp [hF.1]

/-- Token-only transactions (`NoPool44`) always have `txPaymentNullifier pool t = none`. -/
theorem token_txPaymentNullifier_none
    {pool : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    (hEnum : t.1.instructions = t.2.map Prod.fst)
    (hNoPool : ∀ r ∈ t.2, NoPool44 pool r.1) :
    txPaymentNullifier pool t = none := by
  unfold txPaymentNullifier
  cases hInst : t.1.instructions with
  | nil => rfl
  | cons e rest =>
    cases rest with
    | cons _ _ => simp
    | nil =>
      cases e with
      | atom _ _ => rfl
      | seq _ _ => rfl
      | call ix infos sg b a s body =>
        have hMem : Execution21.call ix infos sg b a s body ∈ t.2.map Prod.fst := by
          rw [← hEnum, hInst]
          simp
        obtain ⟨r, hr, hre⟩ := List.mem_map.mp hMem
        have hN := hNoPool r hr
        rw [hre] at hN
        simp [hN.1]

/-- Verifier-nullifier agreement link: given the cross-program request codec
agreement (proved as `AspisE2E.CodecBridge.pool_encode_verifier_decode_eq` on
`archive wip/e2e`, stated here as the named hypothesis `hPoolEncodeVerifierDecode`
because `archive wip/e2e` is not merged into `main 61abe449c8f`), whenever the
Pool's `load_terminal_inputs_v1` request `r` encodes to `b` and the verifier
decodes `s` (`s.val = b.val`) to `rv`, the verifier's decoded request has the
exact same nullifier as `r`. -/
theorem verifier_nullifier_eq_pool_nullifier
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize) (s : Slice U8)
    (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hEnc : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b))
    (hs : s.val = b.val)
    (hDec : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 s =
      .ok (.Ok rv))
    (hPoolEncodeVerifierDecode :
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 rv = r) :
    (match rv.«public» with
     | .PrivateTransfer p => p.nullifier
     | .Withdrawal p => p.nullifier) =
    (match r.«public» with
     | .PrivateTransfer p => p.nullifier
     | .Withdrawal p => p.nullifier) := by
  have hPub :
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 rv.«public» = r.«public» :=
    congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.«public»
      hPoolEncodeVerifierDecode
  rw [← hPub]
  cases rv.«public» <;> rfl

/-! ## 2. S1-Post Discharge via `AspisMarkerFullFold33.root_marker_size` + `write_terminal_accounts_v1` -/

/-- Source stage extraction on `terminalTrace` retaining the exact
`ready_marker.encoded_marker` image passed to `terminalWrites`. -/
private theorem terminal_source_stages_marker {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (hostOut : Unit) (out : List (Entry R))
    (h : terminalTrace inst program accounts data slot rent r () [] = .ok ((.Ok (), s, hostOut), out)) :
    ∃ inputs layout marker plan feePlan created r1 verified image l1 l4,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      prepareTrace inst program accounts inputs rent r [] =
        .ok ((.Ok (layout, marker, plan, feePlan, created), r1), l1) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l4 = .ok (.Ok (), out) := by
  unfold terminalTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    exact ⟨_, _, _, _, _, _, _, _, _, _, _,
      by assumption, by assumption, by assumption, by assumption⟩

/-- Provenance of the trailing `.WRITE` entry of `run32`: it is the marker image
write in `write_terminal_accounts_v1`, writing the `encode_pool_v1_nullifier_marker`
output of the loaded request's nullifier at `layout.marker_index`, and the
unlogged `prepare_terminal_marker_v1` produces the same `layout`. -/
theorem run_marker_write_provenance {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (out : List (Entry32 R))
    (h : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), out)) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (marker : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (r1 : R)
      (ma : solana_account_info.AccountInfo)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (image : Array U8 208#usize)
      (priorLog : List (Entry32 R)),
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
        .ok (.Ok (layout, marker, plan, feePlan, created), r1) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        .ok (.Ok image) ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      account_write.write_account_data_v1 ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) ∧
      out = priorLog ++ [.WRITE ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] := by
  obtain ⟨inputs, layout, marker, plan, feePlan, created, r1, _, verified, _, _, image,
    l1, _, _, l4, hLoad, hp32, _, _, _, _, hImg, hw32⟩ :=
    run32_stages inst program accounts data slot rent r s out h
  obtain ⟨l1_30, hp30, _⟩ := liftTrace30_inv _ [] l1 _ hp32
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, _⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  obtain ⟨payload, hNull, hEnc⟩ :=
    preparation_encodes_nullifier (logged inst) program accounts inputs rent
      (r, []) (r1, pre) layout marker plan feePlan created hprep
  have hImgEq : marker.encoded_marker = image := Result.ok_injective hImg
  rw [hImgEq] at hEnc
  have hPrepSrc : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout, marker, plan, feePlan, created), r1) := by
    have hSim := prepare_simulation inst program accounts inputs rent r []
    unfold Projects at hSim
    rw [hprep] at hSim
    simpa only [bind_ok, eraseState] using hSim.symm
  obtain ⟨outW30, hw30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hw32
  obtain ⟨_, _, ma, _, _, _, _, _, _, _, _, _, hma, _, _, _, _, _, _, _, _, _, _, wm, _,
    priorW30, hOutW, _⟩ :=
    terminalWrites_fold unsigned signed verifier writePost before accounts layout inputs.lane
      verified image created [] outW30 hw30
  have hOutLog : out = (l4 ++ priorW30.map liftEntry30) ++
      [.WRITE ma 0#usize aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] := by
    rw [hOutEq, hOutW, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  exact ⟨inputs, layout, marker, plan, feePlan, created, r1, ma, payload, image,
    l4 ++ priorW30.map liftEntry30, hLoad, hPrepSrc, hNull, hEnc, hma, wm, hOutLog⟩

/-- S1-post discharged at the root endpoint over `RuntimeFaithful32` + `transferLamportsPoolFnV2`:
covers BOTH SPL and Native-SOL terminal runs. -/
theorem terminal_root_marker_post
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (root : Execution21)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lamportsCarried : ∀ i a lam, Slice.index_usize accounts i = .ok a →
      solana_account_info.AccountInfo.impl.lamports a = .ok lam → lam = cellLamports a.lamports)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (entryLamports : AspisContracts.EntryLamports cellLamports accounts root)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (createVisible : TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
      root.pre program accounts data rent runtime)
    (entryOwner : AspisContracts.EntryOwner accounts root)
    (hProc : pair_forest.process_pair_forest_terminal_v1 solana program accounts data slot rent runtime =
      .ok (.Ok (), after))
    (faithful : AspisContracts.RuntimeFaithful32 solana program accounts data slot rent runtime
      unsigned signed verifier writePost lamportPost root)
    (success : root.RootSuccess) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (marker : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (r1 : processor.SolanaPoolCpiRuntimeV1)
      (account : solana_account_info.AccountInfo)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (markerImage : Array U8 208#usize),
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 solana program accounts inputs rent runtime =
        .ok (.Ok (layout, marker, plan, feePlan, created), r1) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        .ok (.Ok markerImage) ∧
      (root.post account.key).copied_owner = program ∧
      (root.post account.key).copied_data.deref.val = markerImage.val := by
  obtain ⟨out, hRun⟩ :=
    successful_run32_logged solana program accounts data slot rent runtime after hProc
  obtain ⟨layout, account, markerImage, priorLog, hIdx, hOut, hPreLen, _, _, hOwnImpl⟩ :=
    root_marker_size_carried eqRow clone metas createExecute createBoundary unsigned signed
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
      VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame
      writePost writeBoundary lamportPost lamportBoundary root cellBytes carried cellLamports
      program accounts lamportsCarried entryData entryLamports data slot rent
      runtime after createVisible out hRun faithful success
  obtain ⟨inputs, layout', marker, plan, feePlan, created, r1, ma, payload, image', priorLog',
    hLoad, hPrep, hNull, hEnc, hIdx', hWrite, hOut'⟩ :=
    run_marker_write_provenance solana unsigned signed verifier writePost root.pre
      program accounts data slot rent runtime after out hRun
  have hTail :
      @Entry32.WRITE processor.SolanaPoolCpiRuntimeV1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ()) =
      @Entry32.WRITE processor.SolanaPoolCpiRuntimeV1 ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image') (.Ok ()) ∧
      priorLog = priorLog' := by
    have hRev := congrArg List.reverse (hOut.symm.trans hOut')
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hRev
    exact ⟨hRev.1, List.reverse_injective hRev.2⟩
  injection hTail.1 with hAccEq _ _ hSliceEq _
  have hEntryOwn : (root.pre account.key).copied_owner = account.owner :=
    entryOwner layout.marker_index account hIdx
  have hPostOwn : (root.post account.key).copied_owner = program :=
    (hOwnImpl hEntryOwn).1
  have hEnd : root.post = fold32 unsigned signed verifier writePost lamportPost root.pre out :=
    faithful success after out hRun
  have hPostEq : root.post = writePost ma 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image')
      (fold32 unsigned signed verifier writePost lamportPost root.pre priorLog) := by
    rw [hEnd, hOut, hAccEq, hSliceEq]
    simp [fold32, List.foldl_append, effect32]
  have hPreLen' :
      (fold32 unsigned signed verifier writePost lamportPost root.pre priorLog ma.key).copied_data.deref.val.length = 208 := by
    rw [← hAccEq]
    exact hPreLen
  have hLast :=
    marker_last_write writePost writeBoundary
      (fold32 unsigned signed verifier writePost lamportPost root.pre priorLog) ma image' hPreLen' hWrite
  have hPostData : (root.post ma.key).copied_data.deref.val = image'.val := by
    rw [hPostEq]
    exact hLast.2.2.1
  have hPostOwn' : (root.post ma.key).copied_owner = program := by
    rw [← hAccEq]
    exact hPostOwn
  exact ⟨inputs, layout', marker, plan, feePlan, created, r1, ma, payload, image',
    hLoad, hPrep, hNull, hIdx', hEnc, hPostOwn', hPostData⟩

/-- S1-post discharged for `Tx49.withdrawal`: `(t.1.after (a 4).key)` is owned by
`pool` and its bytes equal an `encode_pool_v1_nullifier_marker` output. -/
theorem withdrawal_marker_post_discharged
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {m : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (ant : WithdrawAntecedent18w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top m)
    (facts : TxFacts41 pool token system root t rss)
    (faithful : AspisContracts.RuntimeFaithful32 solana pool (Entry18 a) data slot rent runtime
      unsigned signed verifier writePost lamportPost root) :
    (t.1.after (a 4).key).copied_owner = pool ∧
    ∃ (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (image : Array U8 208#usize),
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        .ok (.Ok image) ∧
      (t.1.after (a 4).key).copied_data.deref.val = image.val := by
  have hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEntryData : AspisContracts.EntryData cells (Entry18 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEntryLamports : AspisContracts.EntryLamports lamports (Entry18 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEntryOwner : AspisContracts.EntryOwner (Entry18 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hReadMeta : AspisRefine.BorrowFix10.ReadMetadata10 cells lamports (Entry18 a) :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLamCarried : ∀ i acc lam, Slice.index_usize (Entry18 a) i = .ok acc →
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam → lam = lamports acc.lamports :=
    fun i acc lam hi hlam => (hReadMeta i acc hi).2.2 lam hlam
  have hSites : AtSuccessfulSites18 pool token a data slot rent runtime runtimeOut root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProc : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (), runtimeOut) :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨inputsS, header, markerS, planS, verifiedS, dispatchS, appendS, _, _, _, hSrc, _⟩ :=
    source24w ant
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRoot', _⟩ :=
    hSites inputsS header markerS planS verifiedS dispatchS appendS hSrc
  have hSuccess : root.RootSuccess := by
    rw [hRoot']
    rfl
  have hCreateVis : TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
      root.pre pool (Entry18 a) data rent runtime := by
    intro inputs' layout' ready' plan' feePlan' n' r1' pre' _ _ _ _ _ _ _ _ _ hLoad' hPrep' _ _ _
    have hInEq : inputs' = inputsS :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hSrc.1))
    subst hInEq
    have hSim := prepare_simulation solana pool (Entry18 a) inputs' rent runtime []
    unfold Projects at hSim
    rw [hPrep'] at hSim
    simp only [bind_ok, eraseState] at hSim
    have hEq := hSim.trans hSrc.2.1
    have hOk := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hEq))
    cases hOk
  obtain ⟨inputs, layout, marker, plan, feePlan, created, r1, account, payload, image,
    hLoad, hPrep, _, hIdx, hEnc, hOwn, hData⟩ :=
    terminal_root_marker_post eqRow clone metas createExecute createBoundary unsigned signed
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame
      createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute
      boundary frame writePost writeBoundary lamportPost lamportBoundary root cells hCarried
      lamports pool (Entry18 a) hLamCarried hEntryData hEntryLamports
      data slot rent runtime runtimeOut hCreateVis hEntryOwner hProc faithful hSuccess
  have hInputsEq : inputs = inputsS :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad.symm.trans hSrc.1))
  subst hInputsEq
  have hPrepEq : layout = Layout18 header := by
    have hEq := hPrep.symm.trans hSrc.2.1
    have hOk := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hEq))
    cases hOk
    rfl
  rw [hPrepEq] at hIdx
  have hAccEq : account = a 4 :=
    Result.ok_injective (hIdx.symm.trans (entry18_index4 a))
  subst hAccEq
  rw [txFacts41_after_eq_root_post facts]
  exact ⟨hOwn, payload, image, hEnc, hData⟩

/-- S1-post discharged for `TxFee49.withdrawalFee`: `(t.1.after (a 4).key)` is
owned by `pool` and its bytes equal an `encode_pool_v1_nullifier_marker` output. -/
theorem withdrawalFee_marker_post_discharged
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {m : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (ant : FeeAntecedent19w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top m)
    (facts : TxFacts41 pool token system root t rss)
    (faithful : AspisContracts.RuntimeFaithful32 solana pool (Entry19 a) data slot rent runtime
      unsigned signed verifier writePost lamportPost root) :
    (t.1.after (a 4).key).copied_owner = pool ∧
    ∃ (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (image : Array U8 208#usize),
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        .ok (.Ok image) ∧
      (t.1.after (a 4).key).copied_data.deref.val = image.val := by
  have hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEntryData : AspisContracts.EntryData cells (Entry19 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEntryLamports : AspisContracts.EntryLamports lamports (Entry19 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEntryOwner : AspisContracts.EntryOwner (Entry19 a) root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hReadMeta : AspisRefine.BorrowFix10.ReadMetadata10 cells lamports (Entry19 a) :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLamCarried : ∀ i acc lam, Slice.index_usize (Entry19 a) i = .ok acc →
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam → lam = lamports acc.lamports :=
    fun i acc lam hi hlam => (hReadMeta i acc hi).2.2 lam hlam
  have hSites : AtSuccessfulSites19 pool token a data slot rent runtime runtimeOut root :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProc : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) data slot rent runtime =
      .ok (.Ok (), runtimeOut) :=
    ant.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨inputsS, header, markerS, planS, fplanS, verifiedS, dispatchS, appendS, _, _, _, _, hSrc, _⟩ :=
    source19w ant
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRoot', _⟩ :=
    hSites inputsS header markerS planS fplanS verifiedS dispatchS appendS hSrc
  have hSuccess : root.RootSuccess := by
    rw [hRoot']
    rfl
  have hCreateVis : TerminalCreationCopyVisible createExecute unsigned signed verifier writePost
      root.pre pool (Entry19 a) data rent runtime := by
    intro inputs' layout' ready' plan' feePlan' n' r1' pre' _ _ _ _ _ _ _ _ _ hLoad' hPrep' _ _ _
    have hInEq : inputs' = inputsS :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hSrc.1))
    subst hInEq
    have hSim := prepare_simulation solana pool (Entry19 a) inputs' rent runtime []
    unfold Projects at hSim
    rw [hPrep'] at hSim
    simp only [bind_ok, eraseState] at hSim
    have hEq := hSim.trans hSrc.2.1
    have hOk := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hEq))
    cases hOk
  obtain ⟨inputs, layout, marker, plan, feePlan, created, r1, account, payload, image,
    hLoad, hPrep, _, hIdx, hEnc, hOwn, hData⟩ :=
    terminal_root_marker_post eqRow clone metas createExecute createBoundary unsigned signed
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame
      createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute
      boundary frame writePost writeBoundary lamportPost lamportBoundary root cells hCarried
      lamports pool (Entry19 a) hLamCarried hEntryData hEntryLamports
      data slot rent runtime runtimeOut hCreateVis hEntryOwner hProc faithful hSuccess
  have hInputsEq : inputs = inputsS :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad.symm.trans hSrc.1))
  subst hInputsEq
  have hPrepEq : layout = Layout19 header := by
    have hEq := hPrep.symm.trans hSrc.2.1
    have hOk := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hEq))
    cases hOk
    rfl
  rw [hPrepEq] at hIdx
  have hAccEq : account = a 4 :=
    Result.ok_injective (hIdx.symm.trans (entry19_index4 a))
  subst hAccEq
  rw [txFacts41_after_eq_root_post facts]
  exact ⟨hOwn, payload, image, hEnc, hData⟩

/-! ## 3. Narrowed Scoping & Non-Vacuous Sequence Corollary -/

/-- Narrowed non-terminal Pool constructors of `TxClassFee58`: only `deposit49`
and `checkpoint` remain (`failed`, `foreign`, and `token` are discharged). -/
inductive NonTerminalPoolTx58 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | deposit49 (x : Tx49 pool token t rss) (hDep : tx49IsDeposit x) :
      NonTerminalPoolTx58 pool token key initial t rss
  | checkpoint :
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ ForeignOnly43 pool token body) →
      NonTerminalPoolTx58 pool token key initial t rss

/-- Non-vacuous sequence nullifier-uniqueness corollary for `Transactions13`
under `TxClassFee58`:
- `paymentNullifier` is concretely defined as `txPaymentNullifier pool` (not a
  free parameter), and non-vacuity (`txPaymentNullifier pool t = some n` for
  every withdrawal / fee-withdrawal) is discharged by
  `withdrawal_txPaymentNullifier_eq` and `withdrawalFee_txPaymentNullifier_eq`.
- `hWithdrawalMarkerPost` (S1-post) is discharged from
  `AspisMarkerFullFold33.root_marker_size` + `write_terminal_accounts_v1`.
- `hNonWithdrawalNoNullifier` is discharged for `failed`, `foreign`, and `token`,
  narrowing it to `hNonTerminalPoolNoNullifier` (`deposit49`, `checkpoint`).
- `hForeignPoolFrame` (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec ~21:04 UTC /
  21:10 UTC) is an adopted Solana runtime row.
- `hPoolPreserve` is left as an explicit hypothesis (separate job).
- Note: proves accepted NULLIFIERS do not repeat; note-to-nullifier uniqueness
  is a separate claim not proved here. -/
theorem pool_sequence_no_double_spend_fee58_v2
    (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (markerKey : Array U32 8#usize → solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    -- 1. Deployment identity:
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    -- 2. S1-pre marker-key binding (single-master pool):
    (hWithdrawalMarkerKey : ∀ t rss n, txPaymentNullifier pool t = some n →
      (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
        TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n) ∧
      (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
        TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n))
    -- 3. Narrowed scoping (`deposit49` and `checkpoint` only; `failed`/`foreign`/`token` discharged):
    (hNonTerminalPoolNoNullifier : ∀ t rss,
      NonTerminalPoolTx58 pool token key initial t rss → txPaymentNullifier pool t = none)
    -- 4. S2 Pool-internal whole-root frame (deferred to separate job):
    (hPoolPreserve : ∀ t rss,
      CommittedPoolTx58 pool token key initial t rss → ∀ k,
      Occupied pool t.1.entry k → Occupied pool t.1.tentative k)
    -- 5. S2 ADOPTED Solana runtime row (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec 2026):
    (hForeignPoolFrame : ∀ t rss,
      CommittedForeignTx58 pool token key initial t rss → ∀ k,
      Occupied pool t.1.entry k → Occupied pool t.1.tentative k)
    -- 6. Inherited adopted runtime / SDK rows from `AspisMarkerFullFold33.root_marker_size`:
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    -- 7. Endpoint faithfulness (`RuntimeFaithful32`, unadopted proposal over extended log;
    -- borrow is already carried by `PoolBorrowCarried` + `EntryData` inside `TxClassFee58`):
    (hTerminalFaithful :
      (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m,
        WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
        AspisContracts.RuntimeFaithful32 solana pool (Entry18 a) data slot rent rt
          unsigned signed verifier writePost lamportPost root) ∧
      (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m,
        FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
        AspisContracts.RuntimeFaithful32 solana pool (Entry19 a) data slot rent rt
          unsigned signed verifier writePost lamportPost root)) :
    (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts).Nodup ∧
    SpentOccupied (Occupied pool) markerKey
      (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts) after := by
  have hMemClass : ∀ t ∈ ts, ∃ rss, TxClassFee58 pool token key initial t rss := by
    clear hThread
    induction hClasses with
    | nil => intro t ht; cases ht
    | @cons x y xs' ys' hxy _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hTail
      · exact ⟨y, hxy⟩
      · exact ih u hTail
  apply no_double_spend
    (fun t : ObservedTransaction13 => t.1.before)
    (fun t : ObservedTransaction13 => t.1.after)
    (fun t : ObservedTransaction13 => t.1.committed)
    (txPaymentNullifier pool) (Occupied pool) markerKey ts before after
    (transactions13_to_sequence ts before after hThread)
  · -- S1-pre: discharged for withdrawal / withdrawalFee; failed/foreign/token discharged;
    -- deposit49/checkpoint excluded by hNonTerminalPoolNoNullifier.
    intro t ht hComm n hNull
    obtain ⟨rss, c⟩ := hMemClass t ht
    have hBind := hWithdrawalMarkerKey t rss n hNull
    cases c with
    | old c58 =>
      cases c58 with
      | old c51 =>
        cases c51 with
        | kind x _ _ _ _ _ _ _ =>
          cases x with
          | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
            have hKey := hBind.1 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
            rw [← hKey]
            exact withdrawal_marker_unoccupied_before ant facts hPoolNeSys
          | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
        | failed _ hF _ _ _ _ =>
          have := hComm.symm.trans hF; cases this
        | foreign _ _ hEnum _ _ _ _ _ _ hFor _ _ _ _ =>
          have hNone := foreign_txPaymentNullifier_none hEnum hFor
          rw [hNone] at hNull; cases hNull
        | token _ _ _ _ _ hEnum _ _ _ _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
          have hNone := token_txPaymentNullifier_none hEnum hNoPool
          rw [hNone] at hNull; cases hNull
      | checkpoint _ _ _ _ _ _ _ _ _ _ hPoolR hBody _ _ _ _ =>
        have hNone := hNonTerminalPoolNoNullifier t rss (.checkpoint (fun r hr ix infos sg b a s body heq =>
          ⟨hPoolR r hr ix infos sg b a s body heq, hBody r hr ix infos sg b a s body heq⟩))
        rw [hNone] at hNull; cases hNull
    | feeKind x _ _ _ _ _ _ _ =>
      cases x with
      | base x49 =>
        cases x49 with
        | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
          have hKey := hBind.1 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
          rw [← hKey]
          exact withdrawal_marker_unoccupied_before ant facts hPoolNeSys
        | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
          rw [hNone] at hNull; cases hNull
        | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
          rw [hNone] at hNull; cases hNull
      | withdrawalFee a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
        have hKey := hBind.2 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
        rw [← hKey]
        exact withdrawalFee_marker_unoccupied_before ant facts hPoolNeSys
  · -- S1-post: DISCHARGED via `withdrawal_marker_post_discharged` /
    -- `withdrawalFee_marker_post_discharged` (`AspisMarkerFullFold33.root_marker_size` +
    -- `write_terminal_accounts_v1`) + `encoded_marker_nonzero`.
    intro t ht hComm n hNull
    obtain ⟨rss, c⟩ := hMemClass t ht
    have hBind := hWithdrawalMarkerKey t rss n hNull
    cases c with
    | old c58 =>
      cases c58 with
      | old c51 =>
        cases c51 with
        | kind x _ _ _ _ _ _ _ =>
          cases x with
          | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
            have hKey := hBind.1 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
            obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ :=
              withdrawal_marker_post_discharged eqRow clone metas createExecute createBoundary
                unsigned signed createMeta allocateMeta assignMeta transferMeta
                unsignedFrame signedFrame createFrame VerifierAccepts response verifier
                verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
                lamportPost lamportBoundary ant facts
                (hTerminalFaithful.1 a data slot rent rt rtOut cells lam root ix d top m ant)
            rw [← hKey]
            exact ⟨hOwn, encoded_marker_nonzero payload image
              (t.1.after (a 4).key).copied_data.deref hEnc hBytes⟩
          | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonTerminalPoolNoNullifier t rss
              (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
        | failed _ hF _ _ _ _ =>
          have := hComm.symm.trans hF; cases this
        | foreign _ _ hEnum _ _ _ _ _ _ hFor _ _ _ _ =>
          have hNone := foreign_txPaymentNullifier_none hEnum hFor
          rw [hNone] at hNull; cases hNull
        | token _ _ _ _ _ hEnum _ _ _ _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
          have hNone := token_txPaymentNullifier_none hEnum hNoPool
          rw [hNone] at hNull; cases hNull
      | checkpoint _ _ _ _ _ _ _ _ _ _ hPoolR hBody _ _ _ _ =>
        have hNone := hNonTerminalPoolNoNullifier t rss (.checkpoint (fun r hr ix infos sg b a s body heq =>
          ⟨hPoolR r hr ix infos sg b a s body heq, hBody r hr ix infos sg b a s body heq⟩))
        rw [hNone] at hNull; cases hNull
    | feeKind x _ _ _ _ _ _ _ =>
      cases x with
      | base x49 =>
        cases x49 with
        | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
          have hKey := hBind.1 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
          obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ :=
            withdrawal_marker_post_discharged eqRow clone metas createExecute createBoundary
              unsigned signed createMeta allocateMeta assignMeta transferMeta
              unsignedFrame signedFrame createFrame VerifierAccepts response verifier
              verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
              lamportPost lamportBoundary ant facts
              (hTerminalFaithful.1 a data slot rent rt rtOut cells lam root ix d top m ant)
          rw [← hKey]
          exact ⟨hOwn, encoded_marker_nonzero payload image
            (t.1.after (a 4).key).copied_data.deref hEnc hBytes⟩
        | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
          rw [hNone] at hNull; cases hNull
        | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
          have hNone := hNonTerminalPoolNoNullifier t rss
            (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
          rw [hNone] at hNull; cases hNull
      | withdrawalFee a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
        have hKey := hBind.2 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
        obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ :=
          withdrawalFee_marker_post_discharged eqRow clone metas createExecute createBoundary
            unsigned signed createMeta allocateMeta assignMeta transferMeta
            unsignedFrame signedFrame createFrame VerifierAccepts response verifier
            verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
            lamportPost lamportBoundary ant facts
            (hTerminalFaithful.2 a data slot rent rt rtOut cells lam root ix d top m ant)
        rw [← hKey]
        exact ⟨hOwn, encoded_marker_nonzero payload image
          (t.1.after (a 4).key).copied_data.deref hEnc hBytes⟩
  · -- S2: preprocessing discharged via `occupied_iff_preprocess`; entry→tentative split by
    -- Pool (`hPoolPreserve`, separate job) vs foreign/token (`hForeignPoolFrame`, adopted row).
    intro t ht hComm k hOcc
    obtain ⟨rss, c⟩ := hMemClass t ht
    have hAfterEq : t.1.after = t.1.tentative := by
      unfold Transaction21.after; rw [hComm]; rfl
    rw [hAfterEq]
    cases c with
    | old c58 =>
      cases c58 with
      | old c51 =>
        cases c51 with
        | kind x _ _ _ _ _ _ _ =>
          have hPre : Occupied pool t.1.entry k := by
            cases x with
            | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ sys _ _ facts
            | genesisProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | rolloverProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | genesisSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | rolloverSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ facts =>
              exact (occupied_iff_preprocess pool sys t.1 k facts.preprocess
                (hPoolNeSys sys facts.preprocess.1)).mp hOcc
          exact hPoolPreserve t rss (.kind x) k hPre
        | failed _ hF _ _ _ _ =>
          have := hComm.symm.trans hF; cases this
        | foreign sys hC _ _ _ preprocess _ _ _ hFor _ _ _ _ =>
          have hPre := (occupied_iff_preprocess pool sys t.1 k preprocess
            (hPoolNeSys sys preprocess.1)).mp hOcc
          exact hForeignPoolFrame t rss (.foreign hC hFor) k hPre
        | token sys _ _ _ hC _ _ _ preprocess _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
          have hPre := (occupied_iff_preprocess pool sys t.1 k preprocess
            (hPoolNeSys sys preprocess.1)).mp hOcc
          exact hForeignPoolFrame t rss (.token hC hNoPool) k hPre
      | checkpoint sys hC _ _ _ preprocess _ _ _ _ hPoolR hBody _ _ _ _ =>
        have hPre := (occupied_iff_preprocess pool sys t.1 k preprocess
          (hPoolNeSys sys preprocess.1)).mp hOcc
        exact hPoolPreserve t rss (.checkpoint hC (fun r hr ix infos sg b a s body heq =>
          ⟨hPoolR r hr ix infos sg b a s body heq, hBody r hr ix infos sg b a s body heq⟩)) k hPre
    | feeKind x _ _ _ _ _ _ _ =>
      have hPre : Occupied pool t.1.entry k := by
        cases x with
        | base x49 =>
          cases x49 with
          | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ sys _ _ facts
          | genesisProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | rolloverProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | genesisSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | rolloverSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ facts =>
            exact (occupied_iff_preprocess pool sys t.1 k facts.preprocess
              (hPoolNeSys sys facts.preprocess.1)).mp hOcc
        | withdrawalFee _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ facts =>
          exact (occupied_iff_preprocess pool sys t.1 k facts.preprocess
            (hPoolNeSys sys facts.preprocess.1)).mp hOcc
      exact hPoolPreserve t rss (.feeKind x) k hPre
  · -- S3: 100% discharged from `FailedTransactionRow43` + `hPoolNeSys`.
    intro t ht hUncomm k hOcc
    obtain ⟨rss, c⟩ := hMemClass t ht
    exact txClassFee58_failed_preserves_occupied c hPoolNeSys hUncomm k hOcc

#print axioms withdrawal_txPaymentNullifier_eq
#print axioms withdrawalFee_txPaymentNullifier_eq
#print axioms foreign_txPaymentNullifier_none
#print axioms token_txPaymentNullifier_none
#print axioms verifier_nullifier_eq_pool_nullifier
#print axioms run_marker_write_provenance
#print axioms terminal_root_marker_post
#print axioms withdrawal_marker_post_discharged
#print axioms withdrawalFee_marker_post_discharged
#print axioms pool_sequence_no_double_spend_fee58_v2

end AspisSequenceInvariants.PoolSeq58V2
end
