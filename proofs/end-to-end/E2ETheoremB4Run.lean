import E2ETheoremB4Oracle
import E2ETheoremB3Calls
import AspisRRPageOut3Call
import AspisRRPageOut3PrepProg
import ProviderCapacity

/-!
# E2ETheoremB4Run — Synchronised Single-Execution Engine for Theorem B4 (Repair of B3-3 and B3-4)

Eliminates ALL four execution divergences between F1 and F2 found in `AUDIT-B3.md` (Findings B3-3
and B3-4):

1. **No free `honestCall` parameter**: F1's `.call` step executes `honestWalletModelProg`, driven
   from the EXACT SAME upload seeds `seeds`, pre-nonce wallet coins `rc`, `RP.base.allowed`,
   `rngCap`, `aCap`, `ioOk`/`ioNext`, and nonce store as F2's `Fwallet`.
2. **Exact per-honest-call SHA-256 charge derived from the prover's cost lemmas**:
   `honestCallShaCap := 8 + ManySpend.Capacity.providerReadCap + PTOP.R2L.Fix32Core.pubFinishQueriesCore`
   `= 8 + 28,423,216 + 1,526 = 28,424,750`, proved in `honestWalletModelProg_reads_le` directly
   from `ManySpend.Capacity.native_read_envelope` (all 8 retry attempts of `honestCallGuarded21`),
   `AspisRRPageOut3PrepProg.queries_walletPostProg7_le` (`pack` + `verify_unobserved`), and the 8
   `upload.rs` nonce-key derivations `cwsAddr`.
3. **One verdict / Pool outcome for BOTH F1 and F2**: `UnifiedAdversary4.submitPool` passes the
   exact `(c : ShaCall Unit)` and `ans : c.Answer` (hence `callSucceededBool pool c ans`) to the
   continuation in BOTH F1 (`driver4`) and F2 (`toOwnDriver4`), while F2's `fnGame` still records
   the verifier verdict `.submitted j (pubOfIdx d0 ctx) (rustVerdict d.oracle ctx)` in `fnLog`.
4. **Prior rounds (`nPre`) visible to BOTH F1 and F2, and NO unconstrained `nCamp`**:
   `withPreHistory` compiles `nPre` prior chain rounds from `deployState` directly into the front
   of `UnifiedAdversary4`, and `driver4` executes all `b.submissions` rounds (`1 ≤ b.submissions`),
   eliminating `nPre = 0, nCamp = 0` truncation and F1-only prior rounds.
5. **Exact step-by-step F1/F2 trace synchronisation (`driver4_sync_with_fnGame_of_fresh_nz`) and
   automatic non-double-counted SHA-256 budget (`driver4_sha_budget_le`)**:
   - On `KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc`, `driver4` and `fnGame` on
     `toOwnDriver4` with `Fwallet` execute the exact same interactive run and emit the exact same
     sequence of Pool calls and verifier receipts;
   - Every SHA-256 query of `driver4` (attacker `.ask`/`.prove`, Pool/verifier `canonicalProgram`,
     and honest-wallet `honestWalletModelProg`) is proved `≤ b.work + honestCallShaCap * b.calls`
     with ZERO double-counting of `2 * kP + 1585 * kV`, and verifier invocations `≤ b.submissions`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremB4

open Classical
open Aeneas Aeneas.Std
open AspisX2
open ProverAspis PVQM31
open V1Close
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisE2E.PortH AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.CampaignTrace
open AspisE2E.TheoremB3 (toV8Prog toHonestProg callReceiptContext callSucceededBool
  extractedPoolCalls)
open AspisE2E.TheoremB3.UnifiedAdversary (lookupShaHist)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (realKDF)
open AspisE2E.F2Morning.Driver (OwnDriver)
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick ManySpend.RrFix
open ManySpend.Capacity (providerReadCap providerReadCap_eq native_read_envelope)
open HonestCall HonestCall.Rev2
open AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRPageOut
open AspisRRPageOut3Call (Fwallet walletPostReply Fwallet_fresh_nz_step)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Final7 (walletPostProg7Map)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Proved Per-Honest-Call SHA-256 Query Cap (`28,424,750`) and Honest Wallet Oracle Program -/

/-- Exact proved SHA-256 query cap per honest wallet call:
- `8` upload-key derivations (`upload.rs:62`, `cwsAddr`),
- `providerReadCap = 28,423,216` (`ManySpend.Capacity.native_read_envelope`, all 8 retry attempts
  of `honestCallGuarded21`),
- `pubFinishQueriesCore = 1,526` (`queries_walletPostProg7_le`, `one_tx.pack` + `one_tx.verify_unobserved`). -/
def honestCallShaCap : Nat :=
  8 + providerReadCap + pubFinishQueriesCore

theorem honestCallShaCap_eq : honestCallShaCap = 28424750 := by
  unfold honestCallShaCap
  rw [providerReadCap_eq, pubFinishQueriesCore_eq]

/-- Relating `MemoizedProgramLaw.eval` on `toV8Prog p` to `ManySpend.TraceFold.evalProgram`
and `ManySpend.FiniteTree.queries`. -/
theorem eval_toV8Prog_eq {α : Type} (H : Bytes → State) (p : HonestCall.Program Bytes State α) :
    (eval H (toV8Prog p)).2 = ManySpend.TraceFold.evalProgram H p ∧
    (eval H (toV8Prog p)).1.length = ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r =>
    simp [toV8Prog, eval, ManySpend.TraceFold.evalProgram, ManySpend.FiniteTree.queries]
  | ask q k ih =>
    obtain ⟨hv, hq⟩ := ih (H q)
    simp only [toV8Prog, eval, ManySpend.TraceFold.evalProgram, ManySpend.FiniteTree.queries,
      List.length_cons]
    exact ⟨hv, by omega⟩

/-- Relating `ProgReadsBounded q p` to `(eval H (toV8Prog p)).1.length ≤ q`. -/
theorem eval_toV8Prog_reads_le_of_bounded {α : Type} (H : Bytes → State) (q : Nat)
    (p : HonestCall.Program Bytes State α) (hb : ProgReadsBounded q p) :
    (eval H (toV8Prog p)).1.length ≤ q := by
  induction p generalizing q with
  | done _ => simp [toV8Prog, eval]
  | ask qry k ih =>
    cases q with
    | zero => exact False.elim hb
    | succ q' =>
      simp only [toV8Prog, eval, List.length_cons]
      exact Nat.succ_le_succ (ih (H qry) q' (hb (H qry)))

/-- Explicit 8-query SHA-256 oracle program computing `uploadKeys H base program seeds c`. -/
def uploadKeysRowProg (base prog : State) (rowSeeds : Fin 8 → Seed32) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (Fin 8 → State) :=
  .ask (cwsAddr base (rowSeeds 0) prog) fun k0 =>
  .ask (cwsAddr base (rowSeeds 1) prog) fun k1 =>
  .ask (cwsAddr base (rowSeeds 2) prog) fun k2 =>
  .ask (cwsAddr base (rowSeeds 3) prog) fun k3 =>
  .ask (cwsAddr base (rowSeeds 4) prog) fun k4 =>
  .ask (cwsAddr base (rowSeeds 5) prog) fun k5 =>
  .ask (cwsAddr base (rowSeeds 6) prog) fun k6 =>
  .ask (cwsAddr base (rowSeeds 7) prog) fun k7 =>
  .done (fun a : Fin 8 =>
    match a.val with
    | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3
    | 4 => k4 | 5 => k5 | 6 => k6 | _ => k7)

theorem eval_uploadKeysRowProg {n : Nat} (H : Bytes → State)
    (base program : Fin n → State) (seeds : Fin n → Fin 8 → Seed32) (c : Fin n) :
    (eval H (uploadKeysRowProg (base c) (program c) (seeds c))).2 =
      uploadKeys H base program seeds c ∧
    (eval H (uploadKeysRowProg (base c) (program c) (seeds c))).1.length = 8 := by
  refine ⟨?_, ?_⟩
  · funext a
    fin_cases a <;> rfl
  · rfl

/-- Explicit SHA-256 oracle program for one honest wallet call, using:
- `uploadKeysRowProg` (`8` queries, yielding `pc = setNonces (rc callIdx) (K callIdx)`),
- `honestCallGuarded21` (`≤ 28,423,216` queries),
- `truncateReply (min rC sC)` and `nextAvailState`,
- `walletPostProg7` (`≤ 1,526` queries).

On `KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc`, `honestWalletModelProg` produces the
EXACT SAME `Reply WireI` and `availState` transition as `Fwallet` (`honestWalletModelProg_sync_Fwallet`). -/
def honestWalletModelProg {UA : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (callIdx : Nat) (idx : Nat) (stM : NonceStore) (u : UA) (r : ManySpend.Request) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (Reply WireI × Nat × NonceStore × UA) :=
  let rows := compiledRows schedule
  let fb := fixedFallback schedule.length hnonempty
  let en := fixedEntry schedule.length hnonempty
  if hAllowed : Allowed (Multi.schedulePolicy rows en) r then
    if hc : callIdx < nCalls then
      let cFin : Fin nCalls := ⟨callIdx, hc⟩
      AspisV8R19.OracleProgramOps.bind (uploadKeysRowProg (base cFin) (program cFin) (seeds cFin)) fun kRow =>
        let pc := setNonces (rc cFin) kRow
        let x := r.publicInput
        let w := Multi.scheduleFamily rows en r.note
        let j := Multi.lookup rows fb x
        let row := rows j
        let P := row.protocol
        let baseInput := ManySpend.input Compile.maskPivot P.g P.base (protocolLayout P) P.words
          P.tower P.ext P.terminal P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard
          P.guard4 row.aw row.ae w x row.wallet.history
        let allSlotsInput :=
          { baseInput with
            helper := helperAllSlots23 Compile.maskPivot P.g (protocolLayout P)
              (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant
            arith4 := arithmetic423 Compile.maskPivot P.g P.base (protocolLayout P)
              P.words P.tower (canonicalRep22 P.base P.words P.tower)
              w.pre w.index w.variant P.terminal realModelEarlyGuard }
        AspisV8R19.OracleProgramOps.bind (honestCallGuarded21 (withCoins50 allSlotsInput pc) stM) fun out =>
          let repM := ManySpend.AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc out
          let rC := min (rngCap idx) aC
          let sC := storeCapFrom ioOk ioNext 8 u
          let visCore := truncateReply (min rC sC) repM
          let u' := nextAvailState ioNext rC sC repM u
          match visCore with
          | none => .done (none, idx + 1, out.store, u')
          | some wire =>
            let cp := schedule[j.val]'j.isLt
            AspisV8R19.OracleProgramOps.bind (toV8Prog (walletPostProg7 cp.payment cp.compiled wire)) fun visPage =>
              .done (visPage, idx + 1, out.store, u')
    else
      .done (none, idx + 1, stM, u)
  else
    .done (none, idx, stM, u)

/-- **Derived per-honest-call SHA-256 query bound**: every invocation of `honestWalletModelProg`
issues at most `honestCallShaCap = 28,424,750` SHA-256 queries (derived directly from
`ManySpend.Capacity.native_read_envelope`, `queries_walletPostProg7_le`, and the 8 upload-key reads). -/
theorem honestWalletModelProg_reads_le {UA : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (callIdx idx : Nat) (stM : NonceStore) (u : UA) (r : ManySpend.Request)
    (H : Bytes → State) :
    (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc callIdx idx stM u r)).1.length ≤ honestCallShaCap := by
  unfold honestWalletModelProg
  dsimp only
  by_cases hAllow : Allowed (Multi.schedulePolicy (compiledRows schedule) (fixedEntry schedule.length hnonempty)) r
  · rw [dite_eq_left hAllow]
    by_cases hc : callIdx < nCalls
    · rw [dite_eq_left hc]
      simp only [eval_bind, List.length_append]
      have hUp := (eval_uploadKeysRowProg H base program seeds ⟨callIdx, hc⟩).2
      generalize hInp : withCoins50 _ (setNonces (rc ⟨callIdx, hc⟩)
        (eval H (uploadKeysRowProg (base ⟨callIdx, hc⟩) (program ⟨callIdx, hc⟩) (seeds ⟨callIdx, hc⟩))).2) = inp
      have hProv := native_read_envelope H inp stM
      cases truncateReply _ _ with
      | none =>
        simp only [eval, List.length_nil]
        unfold honestCallShaCap
        omega
      | some wire =>
        simp only [eval_bind, eval, List.length_append, List.length_nil]
        let j := Multi.lookup (compiledRows schedule) (fixedFallback schedule.length hnonempty) r.publicInput
        let cp := schedule[j.val]'j.isLt
        have hPost : (eval H (toV8Prog (walletPostProg7 cp.payment cp.compiled wire))).1.length ≤ pubFinishQueriesCore := by
          rw [(eval_toV8Prog_eq H _).2]
          exact queries_walletPostProg7_le cp.payment cp.compiled wire H
        dsimp only [cp, j] at hPost
        unfold honestCallShaCap
        omega
    · rw [dite_eq_right hc]
      simp [eval]
  · rw [dite_eq_right hAllow]
    simp [eval]

/-- **Per-call exact synchronisation between `honestWalletModelProg` and `Fwallet`**:
whenever `BatchFresh` and `BatchNonZeroTape0` hold on the current store state,
`honestWalletModelProg` returns the EXACT SAME `Reply WireI` and `availState` transition as
`Fwallet` on `(H, setNonces (rc callIdx) (uploadKeys H ... callIdx), (idx, s))`. -/
theorem honestWalletModelProg_sync_Fwallet {S UA : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) walletMu walletNu 0)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (H : Bytes → State)
    (callIdx : Nat) (hc : callIdx < nCalls) (idx : Nat) (s : S) (stM : NonceStore)
    (r : ManySpend.Request)
    (hAllow : Allowed (Multi.schedulePolicy (compiledRows schedule) (fixedEntry schedule.length hnonempty)) r)
    (hFresh : BatchFresh (seen s ∪ pairStoreSeen stM)
      (setNonces (rc ⟨callIdx, hc⟩) (uploadKeys H base program seeds ⟨callIdx, hc⟩)))
    (hNz : BatchNonZeroTape0
      (setNonces (rc ⟨callIdx, hc⟩) (uploadKeys H base program seeds ⟨callIdx, hc⟩))) :
    let pc := setNonces (rc ⟨callIdx, hc⟩) (uploadKeys H base program seeds ⟨callIdx, hc⟩)
    let resProg := (eval H (honestWalletModelProg schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc callIdx idx stM (availState s) r)).2
    let resWal := Fwallet schedule (fixedFallback schedule.length hnonempty) stStore avail failure dupAbort
      r H pc (idx, s)
    resProg.1 = resWal.1 ∧
    resProg.2.1 = resWal.2.1 ∧
    resProg.2.2.2 = availState resWal.2.2 ∧
    seen resWal.2.2 ⊆ seen s ∪ batchNonces pc ∧
    pairStoreSeen resProg.2.2.1 ⊆ pairStoreSeen stM ∪ batchNonces pc := by
  intro pc resProg resWal
  have hStep := Fwallet_fresh_nz_step schedule (fixedFallback schedule.length hnonempty)
    (fixedEntry schedule.length hnonempty) distinct stStore seen availState ioOk ioNext wc
    contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    A hA haw hae returned htg hg4 side rngCap avail havBelow havFail failure dupAbort
    idx r hAllow H pc s stM hFresh hNz
  have hProgEq : resProg =
      (let resM := FmodelAllSlots (compiledRows schedule) (fixedFallback schedule.length hnonempty)
          (fixedEntry schedule.length hnonempty) (payloadSerializer compactProofVecOfPublication) r H pc stM
       let rC := min (rngCap idx) (aCap A)
       let sC := storeCapFrom ioOk ioNext 8 (availState s)
       let visCore := truncateReply (min rC sC) resM.1
       let j := Multi.lookup (compiledRows schedule) (fixedFallback schedule.length hnonempty) r.publicInput
       let cp := schedule[j.val]'j.isLt
       (match visCore with | none => none | some w => walletPostReply cp.payment cp.compiled w H,
        idx + 1, resM.2, nextAvailState ioNext rC sC resM.1 (availState s))) := by
    dsimp only [resProg]
    unfold honestWalletModelProg
    rw [dite_eq_left hAllow, dite_eq_left hc]
    simp only [eval_bind]
    have hUp := (eval_uploadKeysRowProg H base program seeds ⟨callIdx, hc⟩).1
    rw [hUp]
    change _ = _
    dsimp only [FmodelAllSlots]
    cases truncateReply _ _ with
    | none => rfl
    | some wire =>
      simp only [eval_bind, eval]
      rw [(eval_toV8Prog_eq H _).1, evalProgram_walletPostProg7]
  rw [hProgEq]
  refine ⟨hStep.1.symm, hStep.2.1.symm, hStep.2.2.1.symm, hStep.2.2.2.1, hStep.2.2.2.2⟩

/-! ## 2. Replay-Caching Helpers (Zero Repeated SHA-256 Queries Across Rounds) -/

/-- Replay a `MemoizedProgramLaw.Program` using cached answers in `hist` before querying the oracle. -/
def replayV8Prog {α : Type} (hist : ShaHistory) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State α →
    AspisV8R19.MemoizedProgramLaw.Program Bytes State α
  | .done r => .done r
  | .ask q k =>
    match lookupShaHist hist q with
    | some st => replayV8Prog hist (k st)
    | none => .ask q (fun st => replayV8Prog hist (k st))

theorem lookupShaHist_eq_oracle (H : Bytes → State) (hist : ShaHistory)
    (hCons : ∀ p ∈ hist, p.2 = H p.1) (q : Bytes) (st : State)
    (hLook : lookupShaHist hist q = some st) : st = H q := by
  unfold lookupShaHist at hLook
  cases hf : hist.find? (fun p => decide (p.1 = q)) with
  | none => rw [hf] at hLook; cases hLook
  | some p =>
    rw [hf] at hLook
    have hEq := Option.some.inj hLook
    have hMem := List.mem_of_find?_eq_some hf
    have hDec : decide (p.1 = q) = true := List.find?_some (p := fun x : Bytes × State => decide (x.1 = q)) hf
    have hPred : p.1 = q := of_decide_eq_true hDec
    rw [← hEq, hCons p hMem, hPred]

theorem lookupShaHist_isSome_of_mem (hist : ShaHistory) (q : Bytes) (st : State)
    (hMem : (q, st) ∈ hist) : ∃ st', lookupShaHist hist q = some st' := by
  unfold lookupShaHist
  have hEx : ∃ p ∈ hist, decide (p.1 = q) = true := ⟨(q, st), hMem, decide_eq_true rfl⟩
  cases hf : hist.find? (fun p => decide (p.1 = q)) with
  | none =>
    obtain ⟨p, hp, hdec⟩ := hEx
    have := List.find?_eq_none.mp hf p hp
    exact absurd hdec this
  | some p => exact ⟨p.2, rfl⟩

theorem eval_consistent_local {α : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α) :
    ∀ qa ∈ (eval H p).1, qa.2 = H qa.1 := by
  induction p with
  | done _ => intro _ h; cases h
  | ask q k ih =>
    intro qa hqa
    rcases List.mem_cons.mp hqa with rfl | htail
    · rfl
    · exact ih (H q) qa htail

theorem eval_replayV8Prog_val_and_le {α : Type} (H : Bytes → State) (hist : ShaHistory)
    (hCons : ∀ p ∈ hist, p.2 = H p.1)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α) :
    (eval H (replayV8Prog hist p)).2 = (eval H p).2 ∧
    (eval H (replayV8Prog hist p)).1.length ≤ (eval H p).1.length ∧
    (∀ qa ∈ (eval H p).1, qa ∈ hist ∨ qa ∈ (eval H (replayV8Prog hist p)).1) := by
  induction p with
  | done _ =>
    refine ⟨rfl, Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | ask q k ih =>
    unfold replayV8Prog
    cases hLook : lookupShaHist hist q with
    | some st =>
      have hst : st = H q := lookupShaHist_eq_oracle H hist hCons q st hLook
      subst hst
      obtain ⟨hVal, hLen, hCov⟩ := ih (H q)
      refine ⟨hVal, Nat.le_trans hLen (Nat.le_succ _), fun qa hqa => ?_⟩
      rcases List.mem_cons.mp hqa with rfl | htail
      · left
        unfold lookupShaHist at hLook
        cases hf : hist.find? (fun p => decide (p.1 = q)) with
        | none => rw [hf] at hLook; cases hLook
        | some p =>
          rw [hf] at hLook
          have hpMem := List.mem_of_find?_eq_some hf
          have hpDec : decide (p.1 = q) = true := List.find?_some (p := fun x : Bytes × State => decide (x.1 = q)) hf
          have hp1 : p.1 = q := of_decide_eq_true hpDec
          have hp2 : p.2 = H q := Option.some.inj hLook
          have hpEq : p = (q, H q) := Prod.ext hp1 hp2
          exact hpEq ▸ hpMem
      · exact hCov qa htail
    | none =>
      obtain ⟨hVal, hLen, hCov⟩ := ih (H q)
      simp only [eval, List.length_cons]
      refine ⟨hVal, Nat.succ_le_succ hLen, fun qa hqa => ?_⟩
      rcases List.mem_cons.mp hqa with rfl | htail
      · exact Or.inr List.mem_cons_self
      · rcases hCov qa htail with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem eval_replayV8Prog_nil_of_cached {α : Type} (H : Bytes → State) (hist : ShaHistory)
    (hCons : ∀ p ∈ hist, p.2 = H p.1)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (hCached : ∀ qa ∈ (eval H p).1, qa ∈ hist) :
    (eval H (replayV8Prog hist p)).1 = [] := by
  induction p with
  | done _ => rfl
  | ask q k ih =>
    have hHead : (q, H q) ∈ hist := hCached (q, H q) List.mem_cons_self
    obtain ⟨st, hLook⟩ := lookupShaHist_isSome_of_mem hist q (H q) hHead
    have hst : st = H q := lookupShaHist_eq_oracle H hist hCons q st hLook
    subst hst
    simp only [replayV8Prog, hLook]
    exact ih (H q) (fun qa hqa => hCached qa (List.mem_cons_of_mem _ hqa))

/-! ## 3. Concrete Zero-Query Non-Pool Idle Padding Call (`idleNoopCall`) -/

/-- Empty non-Pool direct call used ONLY after `fullAdv` reaches `.stop` to pad trailing rounds
of `canonicalShaCampaign`: zero Pool calls, zero verifier invocations, zero SHA-256 reads. -/
def idleNoopIx (otherProgId : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  { program_id := otherProgId
    accounts := alloc.vec.Vec.new solana_instruction.account_meta.AccountMeta
    data := alloc.vec.Vec.new U8 }

def idleNoopInfos : Slice AspisX2.solana_account_info.AccountInfo :=
  Slice.from [] (by simp)

def idleNoopCall (otherProgId : solana_pubkey.Pubkey) : ShaCall Unit :=
  .direct (idleNoopIx otherProgId) idleNoopInfos

private theorem paymentOwnedEntry_nil_ne_ok (dc : DataCells) (lc : LamportCells) :
    ∀ p, paymentOwnedEntry (paymentCpiEntry dc lc idleNoopInfos) ≠ .ok p := by
  intro p hOk
  have hLen : (paymentCpiEntry dc lc idleNoopInfos).val = [] := by
    rw [cpi_entry_projection]
    unfold idleNoopInfos
    rw [Slice.from_val]
    rfl
  have hIdx : Slice.index_usize (paymentCpiEntry dc lc idleNoopInfos) 0#usize = .fail .arrayOutOfBounds := by
    simp [Slice.index_usize, hLen]
  unfold paymentOwnedEntry at hOk
  rcases AspisE2E.PoolCostF.result_trichotomy
      AspisX1.aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES with
    ⟨pb, hPB⟩ | ⟨err, hPB⟩ | hPB
  · rw [hPB, Aeneas.Std.bind_ok] at hOk
    rcases AspisE2E.PoolCostF.result_trichotomy
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES with
      ⟨pl, hPL⟩ | ⟨err, hPL⟩ | hPL
    · rw [hPL, Aeneas.Std.bind_ok] at hOk
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, hIdx, Aeneas.Std.bind_fail] at hOk
      have hM := congrArg Aeneas.Std.Result.match hOk
      simp only [Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok] at hM
      cases hM
    · rw [hPL, Aeneas.Std.bind_fail] at hOk
      have hM := congrArg Aeneas.Std.Result.match hOk
      simp only [Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok] at hM
      cases hM
    · rw [hPL, Aeneas.Std.bind_div] at hOk
      have hM := congrArg Aeneas.Std.Result.match hOk
      simp only [Aeneas.Std.Result.match.div, Aeneas.Std.Result.match.ok] at hM
      cases hM
  · rw [hPB, Aeneas.Std.bind_fail] at hOk
    have hM := congrArg Aeneas.Std.Result.match hOk
    simp only [Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok] at hM
    cases hM
  · rw [hPB, Aeneas.Std.bind_div] at hOk
    have hM := congrArg Aeneas.Std.Result.match hOk
    simp only [Aeneas.Std.Result.match.div, Aeneas.Std.Result.match.ok] at hM
    cases hM

theorem idleNoopCall_zero_reads (dc : DataCells) (lc : LamportCells)
    (otherProgId : solana_pubkey.Pubkey) (H : Bytes → State) :
    (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).1 = [] ∧
    (idleNoopCall otherProgId).isPool = false := by
  have hNe := paymentOwnedEntry_nil_ne_ok dc lc
  refine ⟨?_, rfl⟩
  unfold idleNoopCall ShaCall.canonicalProgram canonicalReplyReads
  dsimp only
  cases hM : (paymentOwnedEntry (paymentCpiEntry dc lc idleNoopInfos)).match with
  | ok p =>
    exfalso
    exact hNe p (by
      cases hR : paymentOwnedEntry (paymentCpiEntry dc lc idleNoopInfos) with
      | ret a =>
        rw [hR] at hM
        cases hM
        rfl
      | vis i k => rw [hR] at hM; cases hM
      | div => rw [hR] at hM; cases hM)
  | vis e _ => cases e; rfl
  | div => rfl

/-! ## 4. Unified Interactive Adversary `UnifiedAdversary4` & One Synchronised Execution -/

/-- **One unified interactive adversary** for Theorem B4:
on `.submitPool p k`, BOTH F1 (`driver4`) and F2 (`toOwnDriver4`) execute `p` then
`sc.canonicalProgram dc lc` ONCE, obtain the EXACT SAME `(sc, ans)`, and pass `(sc, ans)`
(hence `callSucceededBool pool sc ans`) to `k`. -/
inductive UnifiedAdversary4 (W : Type) where
  | stop : Bool → UnifiedAdversary4 W
  | ask : Bytes → (State → UnifiedAdversary4 W) → UnifiedAdversary4 W
  | call : ManySpend.Request → Bool →
      (Option (Reply WireI) → UnifiedAdversary4 W) → UnifiedAdversary4 W
  | prove : AspisRR.Public → W → (Reply WireI → UnifiedAdversary4 W) → UnifiedAdversary4 W
  | submitPool : AspisE2E.F2Morning.Driver.Script Bytes State (ShaCall Unit) →
      ((c : ShaCall Unit) → c.Answer → UnifiedAdversary4 W) → UnifiedAdversary4 W
  | derive : AspisE2E.F2Count.Point → (Key → UnifiedAdversary4 W) → UnifiedAdversary4 W

namespace UnifiedAdversary4

/-- Embed any `MemoizedProgramLaw.Program` into `UnifiedAdversary4`. -/
def bindV8 {α W : Type} :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State α →
    (α → UnifiedAdversary4 W) → UnifiedAdversary4 W
  | .done r, k => k r
  | .ask q f, k => .ask q (fun st => bindV8 (f st) k)

/-- Prepend `nPre` prior chain rounds from `deployState` directly into `UnifiedAdversary4`,
making prior rounds visible to BOTH F1 and F2 in one unified execution (closing B3-3 item 3). -/
def withPreHistory {S_pre W : Type}
    (preSelect : S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (preStep : S_pre → (c : ShaCall Unit) → c.Answer → S_pre) :
    Nat → S_pre → ShaHistory → UnifiedAdversary4 W → UnifiedAdversary4 W
  | 0, _, _, uadv => uadv
  | n + 1, sPre, hist, uadv =>
    bindV8 (OracleProgramRecording.record (preSelect sPre hist)) fun r =>
      .submitPool (.done r.2) (fun c ans =>
        withPreHistory preSelect preStep n (preStep sPre c ans) (hist ++ r.1) uadv)

/-- Bind a `Driver.Script` into `OwnDriver`. -/
def scriptBindDriver {W α : Type}
    (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) : OwnDriver W EntryContext Unit :=
  match p with
  | .done r => k r
  | .ask q f => .ask q (fun a => scriptBindDriver (f a) k)
  | .derive pt f => .derive pt (fun y => scriptBindDriver (f y) k)

/-- Bind a `MemoizedProgramLaw.Program` into `OwnDriver`. -/
def progBindDriver {W α : Type}
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) : OwnDriver W EntryContext Unit :=
  match p with
  | .done r => k r
  | .ask q f => .ask q (fun a => progBindDriver (f a) k)

/-- **Deterministic F2 projection (`toOwnDriver4`)**:
on `.submitPool p k`, executes `p` then `sc.canonicalProgram dc lc` returning `ans`, logs
`.submit (.done (callReceiptContext dc lc padding sc ans))` so `fnGame` records the exact
verifier verdict `(pubOfIdx d0 ctx, rustVerdict d.oracle ctx)`, and passes the exact Pool
execution `(sc, ans)` to `k` — ignoring `rustVerdict` for branching so F1 and F2 NEVER diverge! -/
def toOwnDriver4 {W : Type} (dc : DataCells) (lc : LamportCells) (padding : EntryContext) :
    UnifiedAdversary4 W → OwnDriver W EntryContext Unit
  | .stop b => .stop b
  | .ask q k => .ask q (fun a => toOwnDriver4 dc lc padding (k a))
  | .call r del k => .call r del (fun a => toOwnDriver4 dc lc padding (k a))
  | .prove x w k => .prove x w (fun a => toOwnDriver4 dc lc padding (k a))
  | .submitPool p k =>
    scriptBindDriver p fun sc =>
      progBindDriver (sc.canonicalProgram dc lc) fun ans =>
        .submit (.done (callReceiptContext dc lc padding sc ans))
          (fun _ => toOwnDriver4 dc lc padding (k sc ans))
  | .derive pt k => .derive pt (fun y => toOwnDriver4 dc lc padding (k y))

/-- Step `UnifiedAdversary4` through completed prior Pool calls `prior : List ((c : ShaCall Unit) × c.Answer)`
using cached SHA-256 history `hist` (zero repeated queries on prior rounds) and execute the next
segment up to the next `.submitPool` (or emit `idleNoopCall` once `.stop` is reached), driving
honest `.call` nodes via `honestWalletModelProg` on the EXACT `(seeds, rc)` of `d`. -/
def replayToNextPoolCall4 {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (hist : ShaHistory) :
    UnifiedAdversary4 W → List ((c : ShaCall Unit) × c.Answer) →
    Nat → Nat → Nat → NonceStore → UA →
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit)
  | .stop _, _, _, _, _, _, _ => .done (idleNoopCall otherProgId)
  | .ask q k, prior, callIdx, idx, ownIdx, stM, u =>
    match lookupShaHist hist q with
    | some st =>
      replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId hist (k st) prior callIdx idx ownIdx stM u
    | none =>
      .ask q fun st =>
        replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
          own otherProgId hist (k st) prior callIdx idx ownIdx stM u
  | .derive pt k, prior, callIdx, idx, ownIdx, stM, u =>
    replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId hist (k (realKDF pt)) prior callIdx idx ownIdx stM u
  | .prove x w k, prior, callIdx, idx, ownIdx, stM, u =>
    AspisV8R19.OracleProgramOps.bind (replayV8Prog hist (toV8Prog (own ownIdx () x w))) fun rep =>
      replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId hist (k rep) prior callIdx idx (ownIdx + 1) stM u
  | .call req del k, prior, callIdx, idx, ownIdx, stM, u =>
    AspisV8R19.OracleProgramOps.bind (replayV8Prog hist
      (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
        base program seeds rc callIdx idx stM u req)) fun res =>
      replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId hist
        (k (if del then some res.1 else none)) prior (callIdx + 1) res.2.1 ownIdx res.2.2.1 res.2.2.2
  | .submitPool p k, [], _, _, _, _, _ =>
    replayV8Prog hist (toV8Prog (p.sha realKDF))
  | .submitPool _ k, ⟨c0, ans0⟩ :: rest, callIdx, idx, ownIdx, stM, u =>
    replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId hist (k c0 ans0) rest callIdx idx ownIdx stM u

/-- Deterministic F1 selector compiled from ONE `UnifiedAdversary4` with ZERO free `honestCall`. -/
def select4 {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (u0 : UA) (fullAdv : UnifiedAdversary4 W)
    (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
  replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
    own otherProgId hist fullAdv prior 0 0 0 [] u0

/-- Deterministic F1 state transition: appends the exact `(c, ans)` pair. -/
def step4 (prior : List ((c : ShaCall Unit) × c.Answer)) (c : ShaCall Unit) (ans : c.Answer) :
    List ((c : ShaCall Unit) × c.Answer) :=
  prior ++ [⟨c, ans⟩]

/-- **Deterministic F1 `canonicalShaCampaign`** driven by `fullAdv` for ALL `nTotal` rounds
(`nTotal := b.submissions`, NO unconstrained `nCamp`, NO free `honestCall`). -/
def driver4 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (u0 : UA) (nTotal : Nat) (fullAdv : UnifiedAdversary4 W) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (List (ShaFrame Unit)) :=
  canonicalShaCampaign dc lc
    (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own otherProgId u0 fullAdv)
    step4 nTotal [] []

/-! ## 5. Single-Pass Decomposition, Non-Double-Counted SHA Budget, and Exact F1/F2 Synchronisation -/

/-- Execute `a : UnifiedAdversary4 W` up to its next `.submitPool` (or `.stop`), returning
`none` if `.stop` is reached or `some (sc, k, nextCallIdx, nextIdx, nextOwnIdx, nextStM, nextU)`
together with all SHA-256 reads issued along that segment. -/
def stepSeg4 {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State) :
    UnifiedAdversary4 W → Nat → Nat → Nat → NonceStore → UA →
    ShaHistory × Option (ShaCall Unit × ((c : ShaCall Unit) → c.Answer → UnifiedAdversary4 W) ×
      Nat × Nat × Nat × NonceStore × UA)
  | .stop _, _, _, _, _, _ => ([], none)
  | .ask q k, callIdx, idx, ownIdx, stM, u =>
    let r := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
      (k (H q)) callIdx idx ownIdx stM u
    ((q, H q) :: r.1, r.2)
  | .derive pt k, callIdx, idx, ownIdx, stM, u =>
    stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
      (k (realKDF pt)) callIdx idx ownIdx stM u
  | .prove x w k, callIdx, idx, ownIdx, stM, u =>
    let pRes := eval H (toV8Prog (own ownIdx () x w))
    let r := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
      (k pRes.2) callIdx idx (ownIdx + 1) stM u
    (pRes.1 ++ r.1, r.2)
  | .call req del k, callIdx, idx, ownIdx, stM, u =>
    let cRes := eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc callIdx idx stM u req)
    let r := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
      (k (if del then some cRes.2.1 else none)) (callIdx + 1) cRes.2.2.1 ownIdx cRes.2.2.2.1 cRes.2.2.2.2
    (cRes.1 ++ r.1, r.2)
  | .submitPool p k, callIdx, idx, ownIdx, stM, u =>
    let sRes := eval H (toV8Prog (p.sha realKDF))
    (sRes.1, some (sRes.2, k, callIdx, idx, ownIdx, stM, u))

private theorem ownCampBounded_scriptBindDriver {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) :
    ∀ q sub calls,
      OwnCampBounded own q sub calls ((scriptBindDriver p k).project realKDF) →
      let ev := eval H (toV8Prog (p.sha realKDF))
      ev.1.length ≤ q ∧
      OwnCampBounded own (q - ev.1.length) sub calls ((k ev.2).project realKDF) := by
  induction p with
  | done r =>
    intro q sub calls hB
    exact ⟨Nat.zero_le _, by simpa [scriptBindDriver, AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval] using hB⟩
  | ask qry f ih =>
    intro q sub calls hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      obtain ⟨hLen, hNext⟩ := ih (H qry) q' sub calls (hB (H qry))
      refine ⟨Nat.succ_le_succ hLen, ?_⟩
      simpa [AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval, Nat.succ_sub_succ] using hNext
  | derive pt f ih =>
    intro q sub calls hB
    exact ih (realKDF pt) q sub calls hB

private theorem ownCampBounded_progBindDriver {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit) :
    ∀ q sub calls,
      OwnCampBounded own q sub calls ((progBindDriver p k).project realKDF) →
      let ev := eval H p
      ev.1.length ≤ q ∧
      OwnCampBounded own (q - ev.1.length) sub calls ((k ev.2).project realKDF) := by
  induction p with
  | done r =>
    intro q sub calls hB
    exact ⟨Nat.zero_le _, by simpa [progBindDriver, eval] using hB⟩
  | ask qry f ih =>
    intro q sub calls hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      obtain ⟨hLen, hNext⟩ := ih (H qry) q' sub calls (hB (H qry))
      refine ⟨Nat.succ_le_succ hLen, ?_⟩
      simpa [eval, Nat.succ_sub_succ] using hNext

private theorem ownCampBounded_mono_q {W : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    {C : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit}
    {q1 q2 k n : Nat} (hle : q1 ≤ q2) (h : OwnCampBounded own q1 k n C) :
    OwnCampBounded own q2 k n C := by
  induction C generalizing q1 q2 k n with
  | stop _ => trivial
  | ask _ _ ih =>
    cases q1 with
    | zero => exact False.elim h
    | succ q1' =>
      cases q2 with
      | zero => omega
      | succ q2' => intro a; exact ih a (by omega) (h a)
  | call _ _ _ ih =>
    cases n with
    | zero => exact False.elim h
    | succ n' => intro y; exact ih y hle (h y)
  | prove _ _ _ ih =>
    rcases h with ⟨qa, qb, hsum, hown, hnext⟩
    exact ⟨qa, qb, by omega, hown, hnext⟩
  | submit _ _ ih =>
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨qa, qb, hsum, hcode, hnext⟩
      exact ⟨qa, qb, by omega, hcode, hnext⟩
  | advance _ _ ih => exact ih hle h

/-- Step-level budget accounting for `stepSeg4` from `OwnCampBounded` on `toOwnDriver4`. -/
theorem stepSeg4_budget {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (a : UnifiedAdversary4 W) :
    ∀ (callIdx idx ownIdx : Nat) (stM : NonceStore) (u : UA) (q k n : Nat),
      OwnCampBounded own q k n ((a.toOwnDriver4 dc lc padding).project realKDF) →
      let seg := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
        a callIdx idx ownIdx stM u
      match seg.2 with
      | none => seg.1.length ≤ q + honestCallShaCap * n
      | some (sc, cont, callIdx', idx', ownIdx', stM', u') =>
        ∃ qRem k' nRem,
          k = k' + 1 ∧
          nRem ≤ n ∧
          seg.1.length + (eval H (sc.canonicalProgram dc lc)).1.length + qRem ≤
            q + honestCallShaCap * (n - nRem) ∧
          OwnCampBounded own qRem k' nRem
            (((cont sc (sc.run dc lc H)).toOwnDriver4 dc lc padding).project realKDF) := by
  induction a with
  | stop _ =>
    intro _ _ _ _ _ q k n _
    exact Nat.zero_le _
  | ask qry cont ih =>
    intro callIdx idx ownIdx stM u q k n hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      have hRec := ih (H qry) callIdx idx ownIdx stM u q' k n (hB (H qry))
      dsimp only [stepSeg4] at hRec ⊢
      cases hSeg : (stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
        (cont (H qry)) callIdx idx ownIdx stM u).2 with
      | none =>
        rw [hSeg] at hRec
        simp only [List.length_cons]
        omega
      | some tup =>
        rw [hSeg] at hRec
        rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
        obtain ⟨qRem, k', nRem, hk, hn, hsum, hNext⟩ := hRec
        refine ⟨qRem, k', nRem, hk, hn, ?_, hNext⟩
        simp only [List.length_cons]
        omega
  | derive pt cont ih =>
    intro callIdx idx ownIdx stM u q k n hB
    exact ih (realKDF pt) callIdx idx ownIdx stM u q k n hB
  | prove x w cont ih =>
    intro callIdx idx ownIdx stM u q k n hB
    rcases hB with ⟨q1, q2, hqSum, hOwnB, hNextB⟩
    have hP : (eval H (toV8Prog (own ownIdx () x w))).1.length ≤ q1 :=
      eval_toV8Prog_reads_le_of_bounded H q1 (own ownIdx () x w) (hOwnB ownIdx ())
    have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u q2 k n (hNextB _)
    dsimp only [stepSeg4] at hRec ⊢
    cases hSeg : (stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
      (cont (eval H (toV8Prog (own ownIdx () x w))).2) callIdx idx (ownIdx + 1) stM u).2 with
    | none =>
      rw [hSeg] at hRec
      simp only [List.length_append]
      omega
    | some tup =>
      rw [hSeg] at hRec
      rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
      obtain ⟨qRem, k', nRem, hk, hn, hsum, hNext⟩ := hRec
      refine ⟨qRem, k', nRem, hk, hn, ?_, hNext⟩
      simp only [List.length_append]
      omega
  | call req del cont ih =>
    intro callIdx idx ownIdx stM u q k n hB
    cases n with
    | zero => exact False.elim hB
    | succ n' =>
      have hCall := honestWalletModelProg_reads_le schedule hnonempty rngCap aC ioOk ioNext
        base program seeds rc callIdx idx stM u req H
      have hRec := ih (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.1 else none)
        (callIdx + 1)
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.1
        ownIdx
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.1
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.2
        q k n' (hB _)
      dsimp only [stepSeg4] at hRec ⊢
      cases hSeg : (stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
        (cont (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.1 else none))
        (callIdx + 1)
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.1
        ownIdx
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.1
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.2).2 with
      | none =>
        rw [hSeg] at hRec
        simp only [List.length_append, Nat.mul_succ]
        omega
      | some tup =>
        rw [hSeg] at hRec
        rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
        obtain ⟨qRem, k', nRem, hk, hn, hsum, hNext⟩ := hRec
        refine ⟨qRem, k', nRem, hk, Nat.le_succ_of_le hn, ?_, hNext⟩
        have hMul : honestCallShaCap * (n' + 1 - nRem) =
            honestCallShaCap * (n' - nRem) + honestCallShaCap := by
          have : n' + 1 - nRem = (n' - nRem) + 1 := by omega
          rw [this, Nat.mul_succ]
        simp only [List.length_append]
        omega
  | submitPool p cont =>
    intro callIdx idx ownIdx stM u q k n hB
    dsimp only [stepSeg4, toOwnDriver4] at hB ⊢
    obtain ⟨hpLen, hAfterP⟩ := ownCampBounded_scriptBindDriver own H p _ q k n hB
    obtain ⟨hcLen, hAfterC⟩ := ownCampBounded_progBindDriver own H
      ((eval H (toV8Prog (p.sha realKDF))).2.canonicalProgram dc lc) _
      (q - (eval H (toV8Prog (p.sha realKDF))).1.length) k n hAfterP
    cases k with
    | zero => exact False.elim hAfterC
    | succ k' =>
      rcases hAfterC with ⟨q1, q2, hq12, _, hAfterSub⟩
      have hSpec := (ShaCall.canonicalProgram_spec dc lc H (eval H (toV8Prog (p.sha realKDF))).2).1
      refine ⟨q2, k', n, rfl, le_refl n, ?_, ?_⟩
      · rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
        omega
      · have hSub0 := hAfterSub (rustVerdict H (callReceiptContext dc lc padding
          (eval H (toV8Prog (p.sha realKDF))).2
          (eval H ((eval H (toV8Prog (p.sha realKDF))).2.canonicalProgram dc lc)).2))
        rw [hSpec] at hSub0
        exact hSub0

/-- Relating `replayToNextPoolCall4` on a completed prefix `prior` (whose queries are cached in `hist`)
to `stepSeg4` on the remaining continuation! -/
private theorem replayToNextPoolCall4_cached_prefix {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (hist : ShaHistory)
    (hCons : ∀ p ∈ hist, p.2 = H p.1)
    (a : UnifiedAdversary4 W) :
    ∀ (callIdx idx ownIdx : Nat) (stM : NonceStore) (u : UA)
      (prior : List ((c : ShaCall Unit) × c.Answer)),
      match prior with
      | [] =>
        let seg := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM u
        let ev := eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)
        ev.1.length ≤ seg.1.length ∧
        (∀ qa ∈ seg.1, qa ∈ hist ∨ qa ∈ ev.1) ∧
        (match seg.2 with
         | none => ev.2 = idleNoopCall otherProgId
         | some tup => ev.2 = tup.1)
      | ⟨c0, ans0⟩ :: rest =>
        let seg := stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM u
        (∀ qa ∈ seg.1, qa ∈ hist) →
        match seg.2 with
        | none =>
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist a (⟨c0, ans0⟩ :: rest) callIdx idx ownIdx stM u) =
          ([], idleNoopCall otherProgId)
        | some (_, cont, ci', i', oi', sm', u') =>
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist a (⟨c0, ans0⟩ :: rest) callIdx idx ownIdx stM u) =
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist (cont c0 ans0) rest ci' i' oi' sm' u') := by
  induction a with
  | stop _ =>
    intro _ _ _ _ _ prior
    cases prior with
    | nil => exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    | cons _ _ => intro _; dsimp only [stepSeg4, replayToNextPoolCall4]; rfl
  | ask qry cont ih =>
    intro callIdx idx ownIdx stM u prior
    cases prior with
    | nil =>
      dsimp only
      unfold replayToNextPoolCall4 stepSeg4
      cases hLook : lookupShaHist hist qry with
      | some st =>
        have hst : st = H qry := lookupShaHist_eq_oracle H hist hCons qry st hLook
        subst hst
        have hRec := ih (H qry) callIdx idx ownIdx stM u []
        dsimp only at hRec ⊢
        refine ⟨Nat.le_trans hRec.1 (Nat.le_succ _), fun qa hqa => ?_, hRec.2.2⟩
        rcases List.mem_cons.mp hqa with rfl | htail
        · left
          unfold lookupShaHist at hLook
          cases hf : hist.find? (fun p => decide (p.1 = qry)) with
          | none => rw [hf] at hLook; cases hLook
          | some p =>
            rw [hf] at hLook
            have hpDec : decide (p.1 = qry) = true := List.find?_some (p := fun x : Bytes × State => decide (x.1 = qry)) hf
            have hpEq : p = (qry, H qry) := Prod.ext (of_decide_eq_true hpDec) (Option.some.inj hLook)
            exact hpEq ▸ List.mem_of_find?_eq_some hf
        · exact hRec.2.1 qa htail
      | none =>
        have hRec := ih (H qry) callIdx idx ownIdx stM u []
        dsimp only at hRec ⊢
        simp only [eval, List.length_cons]
        refine ⟨Nat.succ_le_succ hRec.1, fun qa hqa => ?_, hRec.2.2⟩
        rcases List.mem_cons.mp hqa with rfl | htail
        · exact Or.inr List.mem_cons_self
        · rcases hRec.2.1 qa htail with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
    | cons hd rest =>
      intro hCached
      dsimp only [stepSeg4] at hCached ⊢
      have hHead : (qry, H qry) ∈ hist := hCached (qry, H qry) List.mem_cons_self
      obtain ⟨st, hLook⟩ := lookupShaHist_isSome_of_mem hist qry (H qry) hHead
      have hst : st = H qry := lookupShaHist_eq_oracle H hist hCons qry st hLook
      subst hst
      simp only [replayToNextPoolCall4, hLook]
      exact ih (H qry) callIdx idx ownIdx stM u (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_cons_of_mem _ hqa))
  | derive pt cont ih =>
    intro callIdx idx ownIdx stM u prior
    exact ih (realKDF pt) callIdx idx ownIdx stM u prior
  | prove x w cont ih =>
    intro callIdx idx ownIdx stM u prior
    have hRep := eval_replayV8Prog_val_and_le H hist hCons (toV8Prog (own ownIdx () x w))
    cases prior with
    | nil =>
      dsimp only
      unfold replayToNextPoolCall4 stepSeg4
      simp only [eval_bind, hRep.1, List.length_append]
      have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u []
      dsimp only at hRec ⊢
      refine ⟨Nat.add_le_add hRep.2.1 hRec.1, fun qa hqa => ?_, hRec.2.2⟩
      rcases List.mem_append.mp hqa with h1 | h2
      · rcases hRep.2.2 qa h1 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_left _ hr)
      · rcases hRec.2.1 qa h2 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_right _ hr)
    | cons hd rest =>
      intro hCached
      dsimp only [stepSeg4] at hCached ⊢
      have hNil := eval_replayV8Prog_nil_of_cached H hist hCons (toV8Prog (own ownIdx () x w))
        (fun qa hqa => hCached qa (List.mem_append_left _ hqa))
      simp only [replayToNextPoolCall4, eval_bind, hNil, hRep.1, List.nil_append, Prod.mk.eta]
      exact ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_append_right _ hqa))
  | call req del cont ih =>
    intro callIdx idx ownIdx stM u prior
    have hRep := eval_replayV8Prog_val_and_le H hist hCons
      (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext base program seeds rc callIdx idx stM u req)
    cases prior with
    | nil =>
      dsimp only
      unfold replayToNextPoolCall4 stepSeg4
      simp only [eval_bind, hRep.1, List.length_append]
      have hRec := ih (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.1 else none)
        (callIdx + 1)
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.1
        ownIdx
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.1
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.2 []
      dsimp only at hRec ⊢
      refine ⟨Nat.add_le_add hRep.2.1 hRec.1, fun qa hqa => ?_, hRec.2.2⟩
      rcases List.mem_append.mp hqa with h1 | h2
      · rcases hRep.2.2 qa h1 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_left _ hr)
      · rcases hRec.2.1 qa h2 with hm | hr
        · exact Or.inl hm
        · exact Or.inr (List.mem_append_right _ hr)
    | cons hd rest =>
      intro hCached
      dsimp only [stepSeg4] at hCached ⊢
      have hNil := eval_replayV8Prog_nil_of_cached H hist hCons
        (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext base program seeds rc callIdx idx stM u req)
        (fun qa hqa => hCached qa (List.mem_append_left _ hqa))
      simp only [replayToNextPoolCall4, eval_bind, hNil, hRep.1, List.nil_append, Prod.mk.eta]
      exact ih (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.1 else none)
        (callIdx + 1)
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.1
        ownIdx
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.1
        (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).2.2.2.2 (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_append_right _ hqa))
  | submitPool p cont =>
    intro callIdx idx ownIdx stM u prior
    cases prior with
    | nil =>
      have hRep := eval_replayV8Prog_val_and_le H hist hCons (toV8Prog (p.sha realKDF))
      exact ⟨hRep.2.1, hRep.2.2, hRep.1⟩
    | cons hd rest =>
      intro _
      rcases hd with ⟨c0, ans0⟩
      rfl

/-- Unroll `replayToNextPoolCall4` across an already-executed prefix `prior` of `fullAdv`, landing
directly on the active tail `a` whenever every prior segment's SHA-256 reads are cached in `hist`. -/
private def PrefixAligned {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State)
    (fullAdv : UnifiedAdversary4 W) (u0 : UA) :
    List ((c : ShaCall Unit) × c.Answer) → ShaHistory →
    Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA) → Prop
  | prior, hist, target =>
    (∀ p ∈ hist, p.2 = H p.1) ∧
    ∀ (hist' : ShaHistory), (∀ p ∈ hist', p.2 = H p.1) → (∀ qa ∈ hist, qa ∈ hist') →
      ∀ (extra : List ((c : ShaCall Unit) × c.Answer)),
        eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist' fullAdv (prior ++ extra) 0 0 0 [] u0) =
        match target with
        | none => ([], idleNoopCall otherProgId)
        | some (a, callIdx, idx, ownIdx, stM, u) =>
          eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist' a extra callIdx idx ownIdx stM u)

private theorem prefixAligned_init {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (fullAdv : UnifiedAdversary4 W) (u0 : UA) :
    PrefixAligned dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId H fullAdv u0 [] [] (some (fullAdv, 0, 0, 0, [], u0)) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ _ _ => rfl⟩

/-- **Automatic non-double-counted SHA-256 and verifier-invocation budget of `driver4`**:
For EVERY oracle `H`, EVERY `(seeds, rc)`, and EVERY `fullAdv` with `OwnInClass own b (toOwnDriver4 ... fullAdv).project realKDF`:
1. `(eval H (driver4 ... b.submissions fullAdv)).1.length ≤ b.work + honestCallShaCap * b.calls`
   (NO double counting of `2 * kP + 1585 * kV`; every honest call charged at exact `honestCallShaCap = 28,424,750`),
2. `((eval H (driver4 ... b.submissions fullAdv)).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ b.submissions`. -/
theorem driver4_sha_budget_le {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (u0 : UA) (b : HonestCall.Budget) (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((fullAdv.toOwnDriver4 dc lc padding).project realKDF))
    (H : Bytes → State) :
    let drv := driver4 dc lc schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId u0 b.submissions fullAdv
    (eval H drv).1.length ≤ b.work + honestCallShaCap * b.calls ∧
    ((eval H drv).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ b.submissions := by
  have hGen : ∀ (rem : Nat) (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory)
      (target : Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA))
      (q k n : Nat),
      PrefixAligned dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId H fullAdv u0 prior hist target →
      (match target with
       | none => True
       | some (a, _, _, _, _, _) =>
         OwnCampBounded own q k n ((a.toOwnDriver4 dc lc padding).project realKDF)) →
      let run := eval H (canonicalShaCampaign dc lc
        (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own otherProgId u0 fullAdv)
        step4 rem prior hist)
      run.1.length ≤ q + honestCallShaCap * n ∧
      (run.2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ rem := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ _ q _ n _ _
      exact ⟨Nat.zero_le _, Nat.le_refl 0⟩
    | succ rem' ih =>
      intro prior hist target q k n hAlign hB
      simp only [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil, List.length_append, List.map_cons, List.sum_cons]
      cases target with
      | none =>
        have hSel0 : eval H (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
              own otherProgId u0 fullAdv prior hist) = ([], idleNoopCall otherProgId) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        generalize hRecSel : eval H (OracleProgramRecording.record (select4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId u0 fullAdv prior hist)) = recSel
        have hRecEq : recSel = ([], ([], idleNoopCall otherProgId)) := by
          rw [← hRecSel, OracleProgramRecording.eval_record, hSel0]
        subst hRecEq
        simp only [hSel0]
        have hNoop := idleNoopCall_zero_reads dc lc otherProgId H
        have hVerLe : ShaFrame.verifierInvocations dc lc H
            ⟨idleNoopCall otherProgId, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2, [],
              (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).1⟩ ≤ 1 := by
          unfold ShaFrame.verifierInvocations
          split <;> omega
        have hAlignNext : PrefixAligned dc lc schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId H fullAdv u0
            (step4 prior (idleNoopCall otherProgId) (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
            (hist ++ []) none := by
          refine ⟨by simpa using hAlign.1, fun hist' hC' hSub extra => ?_⟩
          have := hAlign.2 hist' hC' (by simpa using hSub)
            (⟨idleNoopCall otherProgId, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
          simpa [step4, List.append_assoc] using this
        have hTail := ih _ _ none q k n hAlignNext trivial
        have hNoopLen : (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).1.length = 0 := by
          rw [hNoop.1]; rfl
        dsimp only [List.length_nil] at hTail ⊢
        refine ⟨by omega, ?_⟩
        omega
      | some tup =>
        rcases tup with ⟨a, callIdx, idx, ownIdx, stM, u⟩
        have hSel0 : eval H (select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
              own otherProgId u0 fullAdv prior hist) =
            eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        generalize hRecSel : eval H (OracleProgramRecording.record (select4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId u0 fullAdv prior hist)) = recSel
        have hRecEq : recSel =
            ((eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)).1,
             eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)) := by
          rw [← hRecSel, OracleProgramRecording.eval_record, hSel0]
        subst hRecEq
        simp only [hSel0]
        have hStepB := stepSeg4_budget dc lc padding schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own H a callIdx idx ownIdx stM u q k n hB
        have hRep := replayToNextPoolCall4_cached_prefix schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId H hist hAlign.1 a callIdx idx ownIdx stM u []
        dsimp only at hStepB hRep ⊢
        generalize hEvSel : eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) = evSel
        rw [hEvSel] at hRep
        rcases evSel with ⟨evReads, evCall⟩
        dsimp only at hRep ⊢
        cases hSeg : (stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
            a callIdx idx ownIdx stM u).2 with
        | none =>
          rw [hSeg] at hStepB hRep
          have hCallEq : evCall = idleNoopCall otherProgId := hRep.2.2
          subst hCallEq
          have hNoop := idleNoopCall_zero_reads dc lc otherProgId H
          have hConsNew : ∀ p ∈ hist ++ evReads, p.2 = H p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hAlign.1 p h1
            · have h2' : p ∈ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
                  base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)).1 := by
                rw [hEvSel]; exact h2
              exact eval_consistent_local H _ p h2'
          have hAlignNext : PrefixAligned dc lc schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId H fullAdv u0
              (step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
              (hist ++ evReads)
              none := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨idleNoopCall otherProgId, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            rw [show step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨idleNoopCall otherProgId,
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra) by
              simp [step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM u
              (⟨idleNoopCall otherProgId,
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            dsimp only at h2
            rw [hSeg] at h2
            exact h2 (fun qa hqa => by
              rcases hRep.2.1 qa hqa with hm | hr
              · exact hSub qa (List.mem_append_left _ hm)
              · exact hSub qa (List.mem_append_right _ hr))
          have hTail := ih _ _ none 0 0 0 hAlignNext trivial
          have hVerLe : ShaFrame.verifierInvocations dc lc H
              ⟨idleNoopCall otherProgId, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2,
                evReads, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).1⟩ ≤ 1 := by
            unfold ShaFrame.verifierInvocations
            split <;> omega
          have hNoopLen : (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).1.length = 0 := by
            rw [hNoop.1]; rfl
          refine ⟨by omega, ?_⟩
          omega
        | some nextTup =>
          rw [hSeg] at hStepB hRep
          rcases nextTup with ⟨sc, cont, ci', i', oi', sm', u'⟩
          obtain ⟨qRem, k', nRem, hkEq, hnLe, hSumLe, hNextB⟩ := hStepB
          have hCallEq : evCall = sc := hRep.2.2
          subst evCall
          have hAnsEq : (eval H (sc.canonicalProgram dc lc)).2 = sc.run dc lc H :=
            (ShaCall.canonicalProgram_spec dc lc H sc).1
          have hConsNew : ∀ p ∈ hist ++ evReads, p.2 = H p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hAlign.1 p h1
            · have h2' : p ∈ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
                  base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)).1 := by
                rw [hEvSel]; exact h2
              exact eval_consistent_local H _ p h2'
          have hAlignNext : PrefixAligned dc lc schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId H fullAdv u0
              (step4 prior sc (eval H (sc.canonicalProgram dc lc)).2)
              (hist ++ evReads)
              (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u')) := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            rw [show step4 prior sc (eval H (sc.canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra) by
              simp [step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM u
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            dsimp only at h2
            rw [hSeg] at h2
            exact h2 (fun qa hqa => by
              rcases hRep.2.1 qa hqa with hm | hr
              · exact hSub qa (List.mem_append_left _ hm)
              · exact hSub qa (List.mem_append_right _ hr))
          have hTail := ih _ _ (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u'))
            qRem k' nRem hAlignNext (by rw [hAnsEq]; exact hNextB)
          have hVerLe : ShaFrame.verifierInvocations dc lc H
              ⟨sc, (eval H (sc.canonicalProgram dc lc)).2, evReads, (eval H (sc.canonicalProgram dc lc)).1⟩ ≤ 1 := by
            unfold ShaFrame.verifierInvocations
            split <;> omega
          have hMulSplit : honestCallShaCap * (n - nRem) + honestCallShaCap * nRem =
              honestCallShaCap * n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hnLe]
          refine ⟨?_, ?_⟩
          · have h1 := hRep.1
            have h2 := hTail.1
            omega
          · have h2 := hTail.2
            omega
  exact hGen b.submissions [] [] (some (fullAdv, 0, 0, 0, [], u0)) b.work b.submissions b.calls
    (prefixAligned_init dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId H fullAdv u0) hC

private theorem fnGame_scriptBindDriver_subset {Secrets Store Seed Coins W α : Type}
    (publicOf : Secrets → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : Draw Secrets Bytes State Seed)
    (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
    (k : α → OwnDriver W EntryContext Unit)
    (st : Store) (i j o : Nat) :
    ∀ e ∈ visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((k (eval d.oracle (toV8Prog (p.sha realKDF))).2).project realKDF) () st i j o).run d.oracle).2,
    e ∈ visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((scriptBindDriver p k).project realKDF) () st i j o).run d.oracle).2 := by
  induction p with
  | done r => intro e he; exact he
  | ask qry f ih =>
    intro e he
    have hRec := ih (d.oracle qry) e he
    simp only [scriptBindDriver, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
      HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
    exact List.mem_cons_of_mem _ hRec
  | derive pt f ih => exact ih (realKDF pt)

private theorem fnGame_progBindDriver_subset {Secrets Store Seed Coins W α : Type}
    (publicOf : Secrets → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : Draw Secrets Bytes State Seed)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (k : α → OwnDriver W EntryContext Unit)
    (st : Store) (i j o : Nat) :
    ∀ e ∈ visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((k (eval d.oracle p).2).project realKDF) () st i j o).run d.oracle).2,
    e ∈ visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
      ((progBindDriver p k).project realKDF) () st i j o).run d.oracle).2 := by
  induction p with
  | done r => intro e he; exact he
  | ask qry f ih =>
    intro e he
    have hRec := ih (d.oracle qry) e he
    simp only [progBindDriver, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
      HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
    exact List.mem_cons_of_mem _ hRec

private theorem fnGame_lift_visible_subset {Store : Type}
    (origin : HonestCall.Origin) (p : HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (cont : Reply WireI → HonestCall.Trace AspisRR.Public ManySpend.Request WireI Bytes State Unit (Bool × Store)) :
    ∀ e ∈ visible ((cont (eval H (toV8Prog p)).2).run H).2,
    e ∈ visible (((HonestCall.lift origin p).bind cont).run H).2 := by
  induction p with
  | done r => intro e he; exact he
  | ask qry f ih =>
    intro e he
    have hRec := ih (H qry) e he
    change e ∈ visible (HonestCall.Entry.read origin qry (H qry) ::
      (((HonestCall.lift origin (f (H qry))).bind cont).run H).2)
    unfold visible
    rw [List.filterMap_cons]
    cases HonestCall.visibleEntry (HonestCall.Entry.read origin qry (H qry)) with
    | none => exact hRec
    | some _ => exact List.mem_cons_of_mem _ hRec

/-- **Exact step-by-step F1/F2 synchronisation theorem (`driver4_sync_with_fnGame_of_fresh_nz`)**:
On EVERY sample `(seeds, rc, d)` satisfying `KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc`:
every active `.submitPool` frame `f ∈ (eval d.oracle (driver4 ...)).2` (all non-`idleNoopCall`
frames, in particular EVERY Pool call in `extractedPoolCalls`) emits its EXACT receipt verdict
`(.verdict (pubOfIdx d0 (callReceiptContext dc lc padding f.call f.answer)) (rustVerdict d.oracle ...))`
into `HonestCall.visible (fnLog ... Fwallet ... (toOwnDriver4 dc lc padding fullAdv) d)`! -/
theorem driver4_sync_with_fnGame_of_fresh_nz {S UA W : Type}
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (base program : Fin b.calls → State)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((fullAdv.toOwnDriver4 dc lc padding).project realKDF))
    (H : Bytes → State) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50)
    (hFresh : KeysFresh (seen s0) (uploadKeys H base program seeds))
    (hNz : AllBatchNonZeroTape0 (uploadKeys H base program seeds) rc) :
    let rows := compiledRows schedule
    let fb := fixedFallback schedule.length hnonempty
    let en := fixedEntry schedule.length hnonempty
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fb en side initial simInitial cost charges serialize exposed
    let K := uploadKeys H base program seeds
    let d := drawWithUploadKeys (MultiTable.protocols rows) dom b.calls rest H K rc
    let frames := (eval H (driver4 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc own otherProgId (availState s0) b.submissions fullAdv)).2
    let f2Log := fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      (Fwallet schedule fb stStore avail failure dupAbort)
      (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) ()
      ((fullAdv.toOwnDriver4 dc lc padding).project realKDF) d
    ∀ f ∈ frames, f.call ≠ idleNoopCall otherProgId →
      ∃ k : Nat,
        (HonestCall.visible f2Log)[k]? =
          some (HonestCall.Seen.verdict
            (pubOfIdx d0 (callReceiptContext dc lc padding f.call f.answer))
            (rustVerdict H (callReceiptContext dc lc padding f.call f.answer))) := by
  intro rows fb en serialize RP K d frames f2Log
  have hHoracle : d.oracle = H := rfl
  have hAllowEq : ∀ r, RP.base.allowed () r ↔ Allowed (Multi.schedulePolicy rows en) r := fun _ => Iff.rfl
  -- Step 1: Show that for any active tail `a` within `(q, k, n)` with `callIdx + n ≤ b.calls`,
  -- `stepSeg4` and `fnGame` agree step-for-step up to the next `.submitPool` (or `.stop`).
  have hSegSync : ∀ (a : UnifiedAdversary4 W) (callIdx idx ownIdx j : Nat)
      (s : S) (stM : NonceStore) (q k n : Nat),
      callIdx + n ≤ b.calls →
      (∀ t : Fin b.calls, callIdx ≤ t.val →
        BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t))) →
      OwnCampBounded own q k n ((a.toOwnDriver4 dc lc padding).project realKDF) →
      let seg := stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
        a callIdx idx ownIdx stM (availState s)
      match seg.2 with
      | none => True
      | some (sc, cont, callIdx', idx', ownIdx', stM', u') =>
        ∃ s' qRem k' nRem,
          k = k' + 1 ∧
          callIdx' + nRem ≤ b.calls ∧
          u' = availState s' ∧
          (∀ t : Fin b.calls, callIdx' ≤ t.val →
            BatchFresh (seen s' ∪ pairStoreSeen stM') (setNonces (rc t) (K t))) ∧
          OwnCampBounded own qRem k' nRem
            (((cont sc (sc.run dc lc H)).toOwnDriver4 dc lc padding).project realKDF) ∧
          let ctx := callReceiptContext dc lc padding sc (sc.run dc lc H)
          let visCur := visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            ((a.toOwnDriver4 dc lc padding).project realKDF) () (idx, s) callIdx j ownIdx).run H).2
          let visNext := visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            (((cont sc (sc.run dc lc H)).toOwnDriver4 dc lc padding).project realKDF)
            () (idx', s') callIdx' (j + 1) ownIdx').run H).2
          HonestCall.Seen.verdict (pubOfIdx d0 ctx) (rustVerdict H ctx) ∈ visCur ∧
          (∀ e ∈ visNext, e ∈ visCur) := by
    intro a
    induction a with
    | stop _ => intros; trivial
    | ask qry cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        have hRec := ih (H qry) callIdx idx ownIdx j s stM q' k n hcn hFr (hB (H qry))
        dsimp only [stepSeg4] at hRec ⊢
        cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
            (cont (H qry)) callIdx idx ownIdx stM (availState s)).2 with
        | none => trivial
        | some tup =>
          rw [hSeg] at hRec
          rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
          obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hMem, hSub⟩ := hRec
          refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_, ?_⟩
          · simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
              HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
            exact List.mem_cons_of_mem _ hMem
          · intro e he
            simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
              HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
            exact List.mem_cons_of_mem _ (hSub e he)
    | derive pt cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      exact ih (realKDF pt) callIdx idx ownIdx j s stM q k n hcn hFr hB
    | prove x w cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      rcases hB with ⟨q1, q2, _, _, hNextB⟩
      have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) j s stM q2 k n
        hcn hFr (hNextB _)
      dsimp only [stepSeg4] at hRec ⊢
      cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
          (cont (eval H (toV8Prog (own ownIdx () x w))).2) callIdx idx (ownIdx + 1) stM (availState s)).2 with
      | none => trivial
      | some tup =>
        rw [hSeg] at hRec
        rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
        obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hMem, hSub⟩ := hRec
        have hLiftSub :
            ∀ e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fwallet schedule fb stStore avail failure dupAbort)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              (((cont (eval H (toV8Prog (own ownIdx () x w))).2).toOwnDriver4 dc lc padding).project realKDF)
              () (idx, s) callIdx j (ownIdx + 1)).run H).2,
            e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fwallet schedule fb stStore avail failure dupAbort)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              (((UnifiedAdversary4.prove x w cont).toOwnDriver4 dc lc padding).project realKDF)
              () (idx, s) callIdx j ownIdx).run H).2 := by
          intro e he
          simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame]
          apply fnGame_lift_visible_subset
          simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
          exact List.mem_cons_of_mem _ he
        exact ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB',
          hLiftSub _ hMem, fun e he => hLiftSub e (hSub e he)⟩
    | call req del cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      cases n with
      | zero => exact False.elim hB
      | succ n' =>
        have hlt : callIdx < b.calls := by omega
        have hCoinEq : (d.samplerCoins callIdx).realCoins = setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩) :=
          drawWithUploadKeys_samplerCoins_realCoins (MultiTable.protocols rows) dom b.calls rest H K rc callIdx hlt
        by_cases hAllow : Allowed (Multi.schedulePolicy rows en) req
        · have hDec : @decide (RP.base.allowed () req) (RP.base.allowedDecidable () req) = true :=
            @decide_eq_true _ (RP.base.allowedDecidable () req) hAllow
          have hSync := honestWalletModelProg_sync_Fwallet schedule hnonempty distinct
            stStore seen availState ioOk ioNext wc
            contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
            zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
            A hA haw hae returned htg hg4 side rngCap avail havBelow havFail failure dupAbort
            base program seeds rc H callIdx hlt idx s stM req hAllow
            (hFr ⟨callIdx, hlt⟩ (le_refl _)) (hNz ⟨callIdx, hlt⟩)
          let cRes := (eval H (honestWalletModelProg schedule hnonempty rngCap (aCap A) ioOk ioNext
            base program seeds rc callIdx idx stM (availState s) req)).2
          let wRes := Fwallet schedule fb stStore avail failure dupAbort req H
            (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) (idx, s)
          have hFrNext : ∀ t : Fin b.calls, callIdx + 1 ≤ t.val →
              BatchFresh (seen wRes.2.2 ∪ pairStoreSeen cRes.2.2.1) (setNonces (rc t) (K t)) := by
            intro t ht
            have hTNe : t ≠ ⟨callIdx, hlt⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            have hOld := hFr t (by omega)
            have hSubU : seen wRes.2.2 ∪ pairStoreSeen cRes.2.2.1 ⊆
                (seen s ∪ pairStoreSeen stM) ∪ batchNonces (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · rcases Finset.mem_union.mp (hSync.2.2.2.1 h1) with ha | hb
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                · exact Finset.mem_union_right _ hb
              · rcases Finset.mem_union.mp (hSync.2.2.2.2 h2) with ha | hb
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
                · exact Finset.mem_union_right _ hb
            refine ⟨fun a hMem => ?_, hOld.2⟩
            rcases Finset.mem_union.mp (hSubU hMem) with hInOld | hInPrev
            · exact hOld.1 a hInOld
            · unfold batchNonces at hInPrev
              obtain ⟨b8, _, hbEq⟩ := Finset.mem_image.mp hInPrev
              have hKa : (publicCoins (setNonces (rc t) (K t)) a.val).1 = K t a := by
                simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a.isLt]
              have hKb : (publicCoins (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) b8.val).1 = K ⟨callIdx, hlt⟩ b8 := by
                simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt b8.isLt]
              rw [hKa, hKb] at hbEq
              exact hFresh.2 ⟨callIdx, hlt⟩ t b8 a (fun h => hTNe (congrArg Prod.fst h).symm) hbEq
          have hRec := ih (if del then some cRes.1 else none)
            (callIdx + 1) wRes.2.1 ownIdx j wRes.2.2 cRes.2.2.1 q k n' (by omega) hFrNext (hB _)
          dsimp only [stepSeg4] at hRec ⊢
          rw [← hSync.2.1, ← hSync.2.2.1] at hRec
          cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
              (cont (if del then some cRes.1 else none))
              (callIdx + 1) cRes.2.1 ownIdx cRes.2.2.1 cRes.2.2.2).2 with
          | none => trivial
          | some tup =>
            rw [hSeg] at hRec
            rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
            obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hMem, hSub⟩ := hRec
            have hVisCallSub :
                ∀ e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins)
                  (Fwallet schedule fb stStore avail failure dupAbort)
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (((cont (if del then some cRes.1 else none)).toOwnDriver4 dc lc padding).project realKDF)
                  () (cRes.2.1, wRes.2.2) (callIdx + 1) j ownIdx).run H).2,
                e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins)
                  (Fwallet schedule fb stStore avail failure dupAbort)
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (((UnifiedAdversary4.call req del cont).toOwnDriver4 dc lc padding).project realKDF)
                  () (idx, s) callIdx j ownIdx).run H).2 := by
              intro e he
              simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, hDec, ↓reduceIte,
                hHoracle, hCoinEq]
              change e ∈ visible (HonestCall.Entry.event (.request callIdx req _) ::
                HonestCall.Entry.event (.checked callIdx _ true) ::
                HonestCall.Entry.event (.replyReturned callIdx wRes.1 del) :: _)
              have hEq1 : cRes.1 = wRes.1 := hSync.1
              have hEq2 : cRes.2.1 = wRes.2.1 := hSync.2.1
              rw [hEq1, hEq2] at he
              cases del with
              | false =>
                simp only [visible, List.filterMap_cons, visibleEntry, Bool.false_eq_true, ↓reduceIte] at he ⊢
                exact List.mem_cons_of_mem _ he
              | true =>
                simp only [visible, List.filterMap_cons, visibleEntry, ↓reduceIte] at he ⊢
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
            exact ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB',
              hVisCallSub _ hMem, fun e he => hVisCallSub e (hSub e he)⟩
        · have hDec : @decide (RP.base.allowed () req) (RP.base.allowedDecidable () req) = false :=
            @decide_eq_false _ (RP.base.allowedDecidable () req) hAllow
          have hProgDis : (eval H (honestWalletModelProg schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc callIdx idx stM (availState s) req)).2 = (none, idx, stM, availState s) := by
            unfold honestWalletModelProg
            rw [dite_eq_right hAllow]
            rfl
          have hFrNext : ∀ t : Fin b.calls, callIdx + 1 ≤ t.val →
              BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t)) :=
            fun t ht => hFr t (by omega)
          have hRec := ih (if del then some none else none)
            (callIdx + 1) idx ownIdx j s stM q k n' (by omega) hFrNext (hB _)
          dsimp only [stepSeg4] at hRec ⊢
          rw [hProgDis]
          cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
              (cont (if del then some none else none))
              (callIdx + 1) idx ownIdx stM (availState s)).2 with
          | none => trivial
          | some tup =>
            rw [hSeg] at hRec
            rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
            obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hMem, hSub⟩ := hRec
            have hVisCallSub :
                ∀ e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins)
                  (Fwallet schedule fb stStore avail failure dupAbort)
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (((cont (if del then some none else none)).toOwnDriver4 dc lc padding).project realKDF)
                  () (idx, s) (callIdx + 1) j ownIdx).run H).2,
                e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
                  (fun sd : MultiTable.Seed rows => sd.realCoins)
                  (Fwallet schedule fb stStore avail failure dupAbort)
                  (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
                  (((UnifiedAdversary4.call req del cont).toOwnDriver4 dc lc padding).project realKDF)
                  () (idx, s) callIdx j ownIdx).run H).2 := by
              intro e he
              simp only [toOwnDriver4, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, hDec,
                Bool.false_eq_true, ↓reduceIte]
              cases del with
              | false =>
                simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
                  Bool.false_eq_true, ↓reduceIte] at he ⊢
                exact List.mem_cons_of_mem _ he
              | true =>
                simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry, ↓reduceIte] at he ⊢
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
            exact ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB',
              hVisCallSub _ hMem, fun e he => hVisCallSub e (hSub e he)⟩
    | submitPool p cont =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      dsimp only [stepSeg4, toOwnDriver4] at hB ⊢
      obtain ⟨_, hAfterP⟩ := ownCampBounded_scriptBindDriver own H p _ q k n hB
      let sc := (eval H (toV8Prog (p.sha realKDF))).2
      obtain ⟨_, hAfterC⟩ := ownCampBounded_progBindDriver own H (sc.canonicalProgram dc lc) _ _ k n hAfterP
      cases k with
      | zero => exact False.elim hAfterC
      | succ k' =>
        rcases hAfterC with ⟨_, q2, _, _, hAfterSub⟩
        have hSpec := (ShaCall.canonicalProgram_spec dc lc H sc).1
        refine ⟨s, q2, k', n, rfl, hcn, rfl, hFr, ?_, ?_, ?_⟩
        · have hSub0 := hAfterSub (rustVerdict H (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
          rw [hSpec] at hSub0
          exact hSub0
        · rw [← hHoracle]
          apply fnGame_scriptBindDriver_subset
          apply fnGame_progBindDriver_subset
          rw [hHoracle]
          change HonestCall.Seen.verdict (pubOfIdx d0 (callReceiptContext dc lc padding sc (sc.run dc lc H)))
              (rustVerdict H (callReceiptContext dc lc padding sc (sc.run dc lc H))) ∈
            visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fwallet schedule fb stStore avail failure dupAbort)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              ((OwnDriver.submit (.done (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
                (fun _ => (cont sc (eval H (sc.canonicalProgram dc lc)).2).toOwnDriver4 dc lc padding)).project realKDF)
              () (idx, s) callIdx j ownIdx).run H).2
          rw [hSpec]
          simp only [AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, visible]
          exact List.mem_cons_self
        · intro e he
          rw [← hHoracle]
          apply fnGame_scriptBindDriver_subset
          apply fnGame_progBindDriver_subset
          rw [hHoracle]
          change e ∈ visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins)
              (Fwallet schedule fb stStore avail failure dupAbort)
              (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              ((OwnDriver.submit (.done (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
                (fun _ => (cont sc (eval H (sc.canonicalProgram dc lc)).2).toOwnDriver4 dc lc padding)).project realKDF)
              () (idx, s) callIdx j ownIdx).run H).2
          rw [hSpec]
          simp only [AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, visible]
          exact List.mem_cons_of_mem _ he
  -- Step 2: Induct over the `rem` rounds of `canonicalShaCampaign` to collect every non-idle frame.
  have hRounds : ∀ (rem : Nat) (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory)
      (target : Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA)),
      PrefixAligned dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
        own otherProgId H fullAdv (availState s0) prior hist target →
      ∀ (j : Nat) (s : S) (q k n : Nat),
      (match target with
       | none => True
       | some (a, callIdx, idx, ownIdx, stM, u) =>
         u = availState s ∧
         callIdx + n ≤ b.calls ∧
         (∀ t : Fin b.calls, callIdx ≤ t.val →
           BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t))) ∧
         OwnCampBounded own q k n ((a.toOwnDriver4 dc lc padding).project realKDF)) →
      let fs := (eval H (canonicalShaCampaign dc lc
        (select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own otherProgId (availState s0) fullAdv)
        step4 rem prior hist)).2
      ∀ f ∈ fs, f.call ≠ idleNoopCall otherProgId →
        match target with
        | none => False
        | some (a, callIdx, idx, ownIdx, _, _) =>
          HonestCall.Seen.verdict
            (pubOfIdx d0 (callReceiptContext dc lc padding f.call f.answer))
            (rustVerdict H (callReceiptContext dc lc padding f.call f.answer)) ∈
          visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet schedule fb stStore avail failure dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            ((a.toOwnDriver4 dc lc padding).project realKDF) () (idx, s) callIdx j ownIdx).run H).2 := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ fs f hf _
      simp [fs, canonicalShaCampaign, eval] at hf
    | succ rem' ih =>
      intro prior hist target hAlign j s q k n hInv fs f hf hNe
      dsimp only [fs] at hf
      rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record] at hf
      simp only [eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil] at hf
      cases target with
      | none =>
        have hSel0 : eval H (select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
              own otherProgId (availState s0) fullAdv prior hist) = ([], idleNoopCall otherProgId) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        rw [hSel0] at hf
        dsimp only at hf
        rcases List.mem_cons.mp hf with rfl | htail
        · exact hNe rfl
        · have hAlignNext : PrefixAligned dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H fullAdv (availState s0)
              (step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
              (hist ++ []) none := by
            refine ⟨by simpa using hAlign.1, fun hist' hC' hSub extra => ?_⟩
            have := hAlign.2 hist' hC' (by simpa using hSub)
              (⟨idleNoopCall otherProgId,
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            simpa [step4, List.append_assoc] using this
          exact ih _ _ none hAlignNext j s q k n trivial f htail hNe
      | some tup =>
        rcases tup with ⟨a, callIdx, idx, ownIdx, stM, u⟩
        have hSel0 : eval H (select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
              own otherProgId (availState s0) fullAdv prior hist) =
            eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        rw [hSel0] at hf
        obtain ⟨huEq, hcn, hFr, hB⟩ := hInv
        subst huEq
        have hRep := replayToNextPoolCall4_cached_prefix schedule hnonempty rngCap (aCap A) ioOk ioNext
          base program seeds rc own otherProgId H hist hAlign.1 a callIdx idx ownIdx stM (availState s) []
        have hSync := hSegSync a callIdx idx ownIdx j s stM q k n hcn hFr hB
        dsimp only at hRep hSync hf ⊢
        cases hSeg : (stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
            a callIdx idx ownIdx stM (availState s)).2 with
        | none =>
          rw [hSeg] at hRep
          have hCallEq : (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).2 =
              idleNoopCall otherProgId := hRep.2.2
          rw [hCallEq] at hf
          rcases List.mem_cons.mp hf with rfl | htail
          · exact False.elim (hNe rfl)
          · have hConsNew : ∀ p ∈ hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A)
                ioOk ioNext base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1,
                p.2 = H p.1 := by
              intro p hp
              rcases List.mem_append.mp hp with h1 | h2
              · exact hAlign.1 p h1
              · exact eval_consistent_local H _ p h2
            have hAlignNext : PrefixAligned dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId H fullAdv (availState s0)
                (step4 prior (idleNoopCall otherProgId)
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
                (hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
                  base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1)
                none := by
              refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
              have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
                (⟨idleNoopCall otherProgId,
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
              rw [show step4 prior (idleNoopCall otherProgId)
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2 ++ extra =
                  prior ++ (⟨idleNoopCall otherProgId,
                    (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra) by
                simp [step4, List.append_assoc]]
              rw [h1]
              have h2 := replayToNextPoolCall4_cached_prefix schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM (availState s)
                (⟨idleNoopCall otherProgId,
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
              dsimp only at h2
              rw [hSeg] at h2
              exact h2 (fun qa hqa => by
                rcases hRep.2.1 qa hqa with hm | hr
                · exact hSub qa (List.mem_append_left _ hm)
                · exact hSub qa (List.mem_append_right _ hr))
            exact False.elim (ih _ _ none hAlignNext j s 0 0 0 trivial f htail hNe)
        | some nextTup =>
          rw [hSeg] at hRep hSync
          rcases nextTup with ⟨sc, cont, ci', i', oi', sm', u'⟩
          obtain ⟨s', qRem, k', nRem, _, hcn', hu', hFr', hNB', hMem, hSubVis⟩ := hSync
          have hCallEq : (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).2 = sc := hRep.2.2
          rw [hCallEq] at hf
          have hAnsEq : (eval H (sc.canonicalProgram dc lc)).2 = sc.run dc lc H :=
            (ShaCall.canonicalProgram_spec dc lc H sc).1
          rcases List.mem_cons.mp hf with rfl | htail
          · dsimp only
            rw [hAnsEq]
            exact hMem
          · have hConsNew : ∀ p ∈ hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A)
                ioOk ioNext base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1,
                p.2 = H p.1 := by
              intro p hp
              rcases List.mem_append.mp hp with h1 | h2
              · exact hAlign.1 p h1
              · exact eval_consistent_local H _ p h2
            have hAlignNext : PrefixAligned dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId H fullAdv (availState s0)
                (step4 prior sc (eval H (sc.canonicalProgram dc lc)).2)
                (hist ++ (eval H (replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
                  base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1)
                (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u')) := by
              refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
              have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
                (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
              rw [show step4 prior sc (eval H (sc.canonicalProgram dc lc)).2 ++ extra =
                  prior ++ (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra) by
                simp [step4, List.append_assoc]]
              rw [h1]
              have h2 := replayToNextPoolCall4_cached_prefix schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM (availState s)
                (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
              dsimp only at h2
              rw [hSeg] at h2
              exact h2 (fun qa hqa => by
                rcases hRep.2.1 qa hqa with hm | hr
                · exact hSub qa (List.mem_append_left _ hm)
                · exact hSub qa (List.mem_append_right _ hr))
            have hTailMem := ih _ _ (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u'))
              hAlignNext (j + 1) s' qRem k' nRem
              ⟨hu', hcn', hFr', by rw [hAnsEq]; exact hNB'⟩ f htail hNe
            rw [hAnsEq] at hTailMem
            exact hSubVis _ hTailMem
  -- Step 3: Specialize `hRounds` to the initial state `(0, s0)` and convert `∈` to `[k]? = some _`.
  intro f hf hNe
  have hInitFr : ∀ t : Fin b.calls, 0 ≤ t.val →
      BatchFresh (seen s0 ∪ pairStoreSeen ([] : NonceStore)) (setNonces (rc t) (K t)) := by
    intro t _
    have hEmpty : pairStoreSeen ([] : NonceStore) = ∅ := rfl
    rw [hEmpty, Finset.union_empty]
    refine ⟨fun a hMem => ?_, fun a1 a2 hne hEq => ?_⟩
    · have hKa : (publicCoins (setNonces (rc t) (K t)) a.val).1 = K t a := by
        simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a.isLt]
      rw [hKa] at hMem
      exact hFresh.1 t a hMem
    · have hKa1 : (publicCoins (setNonces (rc t) (K t)) a1.val).1 = K t a1 := by
        simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a1.isLt]
      have hKa2 : (publicCoins (setNonces (rc t) (K t)) a2.val).1 = K t a2 := by
        simp [publicCoins, coinsOf50, setNonces, Nat.mod_eq_of_lt a2.isLt]
      rw [hKa1, hKa2] at hEq
      exact hFresh.2 t t a1 a2 (fun h => hne (congrArg Prod.snd h)) hEq
  have hMem := hRounds b.submissions [] [] (some (fullAdv, 0, 0, 0, [], availState s0))
    (prefixAligned_init dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
      own otherProgId H fullAdv (availState s0))
    0 s0 b.work b.submissions b.calls ⟨rfl, by omega, hInitFr, hC⟩ f hf hNe
  exact List.mem_iff_getElem?.mp (by simpa only [f2Log, fnLog, fnExecution, hHoracle] using hMem)

end UnifiedAdversary4

#print axioms honestCallShaCap_eq
#print axioms honestWalletModelProg_reads_le
#print axioms honestWalletModelProg_sync_Fwallet
#print axioms idleNoopCall_zero_reads
#print axioms UnifiedAdversary4.driver4_sha_budget_le
#print axioms UnifiedAdversary4.driver4_sync_with_fnGame_of_fresh_nz

end AspisE2E.TheoremB4
