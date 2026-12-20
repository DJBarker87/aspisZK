import E2ETheoremA3
import E2EPoolRRBridge
import F2MorningCountedDriver

/-!
# E2ETheoremB3Calls — Deterministic Pool Call Extraction, Unified Adversary, and Unspent-Note Extraction (F-3 / F-4)

Provides three core components for composing F1 (`E2ETheoremA3`) and F2 (`E2ETheoremB2KeyRepair`)
inside one experiment:

1. **Deterministic Pool call extraction (`extractedPoolCalls`)**:
   Eliminates the free `calls` parameter of Theorem B2 by computing the `List (PoolTerminalCall Unit)`
   directly from the campaign's visible execution stream. Proves:
   - `extractedPoolCalls_nonempty_of_committed_terminal` (`calls` cannot be `[]` whenever a
     committed Pool terminal instruction succeeds), and
   - `extractedPoolCalls_committed_and_frame` (every extracted call satisfies
     `PoolTerminalCommitted solana dc lc H t` and corresponds to an executed campaign frame).
2. **One unified interactive adversary (`UnifiedAdversary W`)**:
   One syntax tree (`stop`, `ask`, `call`, `prove`, `submitPool`, `derive`) compiled
   deterministically to BOTH F2's `OwnDriver W EntryContext Unit` (`toOwnDriver`) AND F1's
   `canonicalShaCampaign` selector (`toShaSelect`).
3. **Unspent honest-note extraction reduction (`E2EPoolUnspentHonestNoteTheft`,
   `unspent_honest_note_theft_imp_badExtract_or_key_or_coll`)**:
   Proves deterministically on `extractedPoolCalls` that any committed Pool terminal spending an
   unspent honest note `R0P.nullifierHash key salt` implies EITHER `BadExtractV` (already bounded
   by F1), OR an explicit Poseidon2 nullifier collision against `keys`, OR exact secret-key
   recovery `w.sk ∈ keys`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremB3

open Classical
open Aeneas Aeneas.Std
open AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.DriverReplay (project)
open AspisE2E.TheoremA
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (realKDF)
open AspisE2E.PoolRR (PoolTerminalCall PoolTerminalCommitted PoolStatementImage poolRequestNullifier
  E2EPoolTerminalRedirect verifier_call_statement image_nullifier)
open AspisE2E.F2Morning.Driver (OwnDriver)
open HonestCall
open AspisRRIdxGame (WireI)
open AspisRRIdxFinal (pubOfIdx)
open AspisE2E.F16BoundCorollary.PortS (answer answer_eq)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Deterministic Pool call extraction from the campaign's visible stream (F-4) -/

/-- Deterministically extract every committed Pool terminal call from a campaign's visible stream.
Eliminates the free `calls` parameter of Theorem B2: `extractedPoolCalls` cannot be set to `[]`
whenever the campaign executes a committed Pool terminal instruction. -/
def extractedPoolCalls (pool : solana_pubkey.Pubkey) (stream : List VisibleCall) :
    List (PoolTerminalCall Unit) :=
  stream.filterMap fun ev =>
    match ev with
    | ⟨.terminal c, ans, _⟩ =>
      if c.pool = pool ∧ hasTerminalMagic c.data ∧ terminalCallSucceeded pool c ans then
        some { program_id := c.pool, accounts := c.accounts, data := c.data,
               slot := c.slot, rent := c.rent, runtime := (), runtimeOut := () }
      else none
    | ⟨.direct _ _, _, _⟩ => none

/-- Non-emptiness witness (F-4): whenever `stream` contains a succeeded Pool terminal call,
`extractedPoolCalls pool stream` is strictly non-empty and contains that call. -/
theorem extractedPoolCalls_nonempty_of_committed_terminal
    (pool : solana_pubkey.Pubkey) (stream : List VisibleCall)
    (c : TerminalCall Unit) (ans : (ShaCall.terminal c).Answer) (own : ShaHistory)
    (hMem : (⟨.terminal c, ans, own⟩ : VisibleCall) ∈ stream)
    (hPool : c.pool = pool) (hMagic : hasTerminalMagic c.data)
    (hSucc : terminalCallSucceeded pool c ans = true) :
    let t : PoolTerminalCall Unit :=
      { program_id := c.pool, accounts := c.accounts, data := c.data,
        slot := c.slot, rent := c.rent, runtime := (), runtimeOut := () }
    t ∈ extractedPoolCalls pool stream ∧
    extractedPoolCalls pool stream ≠ [] := by
  intro t
  have hIn : t ∈ extractedPoolCalls pool stream := by
    unfold extractedPoolCalls
    refine List.mem_filterMap.mpr ⟨⟨.terminal c, ans, own⟩, hMem, ?_⟩
    simp [t, hPool, hMagic, hSucc]
  exact ⟨hIn, List.ne_nil_of_mem hIn⟩

/-- Every `t ∈ extractedPoolCalls pool ((eval H driver).2.map ShaFrame.visible)` targets `pool`,
carries terminal magic `ASQ8`, and has a matching `successFrame` in `(eval H driver).2`. -/
theorem extractedPoolCalls_committed_and_frame {S : Type}
    (dc : DataCells) (lc : LamportCells) (pool : solana_pubkey.Pubkey)
    (select : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (H : Bytes → State)
    (t : PoolTerminalCall Unit)
    (ht : t ∈ extractedPoolCalls pool
      ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible)) :
    t.program_id = pool ∧
    hasTerminalMagic t.data ∧
    successFrame (eval H (canonicalShaCampaign dc lc select step n state [])).2
      pool t.accounts t.data := by
  unfold extractedPoolCalls at ht
  obtain ⟨ev, hEvMem, hOpt⟩ := List.mem_filterMap.mp ht
  obtain ⟨f, hfMem, hfVis⟩ := List.mem_map.mp hEvMem
  rcases f with ⟨fc, fans, fown, fprog⟩
  dsimp only [ShaFrame.visible] at hfVis
  subst hfVis
  cases fc with
  | direct ix infos => simp at hOpt
  | terminal c =>
    dsimp only at hOpt
    split at hOpt
    · rename_i hCond
      cases hOpt
      obtain ⟨hPool, hMagic, hSucc⟩ := hCond
      unfold terminalCallSucceeded at hSucc
      obtain ⟨hInst, hPoolEq, hInit, hAns⟩ := of_decide_eq_true hSucc
      cases hOptAns : answer fans with
      | none => rw [hOptAns] at hAns; cases hAns
      | some p =>
        rw [hOptAns] at hAns
        rcases p with ⟨⟨res, rt, host⟩, out⟩
        cases res with
        | Err _ => cases hAns
        | Ok u =>
          cases u; cases rt; cases host
          have hFansEq : fans = Result.ok ((core.result.Result.Ok (), (), ()), out) :=
            (answer_eq fans ((.Ok (), (), ()), out)).mp hOptAns
          rcases c with ⟨inst, pid, accounts, data, slot, rent, ⟨⟩, ⟨⟩, initial⟩
          dsimp only at hInst hPoolEq hInit hMagic
          subst inst; subst pid; subst initial
          refine ⟨rfl, hMagic, slot, rent, out, fown, fprog, ?_⟩
          subst hFansEq
          exact hfMem
    · cases hOpt

/-! ## 2. One unified adversary compiled to both F2 (`OwnDriver`) and F1 (`canonicalShaCampaign`) -/

/-- Convert a `HonestCall.Program` into an `AspisV8R19.MemoizedProgramLaw.Program` preserving every
SHA-256 query in exact order. -/
def toV8Prog {α : Type} :
    HonestCall.Program Bytes State α → AspisV8R19.MemoizedProgramLaw.Program Bytes State α
  | .done r => .done r
  | .ask q k => .ask q (fun a => toV8Prog (k a))

/-- Convert an `AspisV8R19.MemoizedProgramLaw.Program` into a `HonestCall.Program` preserving every
SHA-256 query in exact order. -/
def toHonestProg {α : Type} :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State α → HonestCall.Program Bytes State α
  | .done r => .done r
  | .ask q k => .ask q (fun a => toHonestProg (k a))

/-- Extract the verifier `EntryContext` from a single `ShaCall Unit` and its answer. -/
def callReceiptContext (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (c : ShaCall Unit) (ans : c.Answer) : EntryContext :=
  match (ShaFrame.mk c ans [] []).returnedRecords with
  | [] => padding
  | rec0 :: _ => recordContext dc lc padding rec0

/-- Whether a `ShaCall Unit` accepted its Pool terminal execution (matching `terminalCallSucceeded`). -/
def callSucceededBool (pool : solana_pubkey.Pubkey) : (c : ShaCall Unit) → c.Answer → Bool
  | .terminal c, ans => terminalCallSucceeded pool c ans
  | .direct _ _, _ => false

/-- **One unified interactive adversary** for the composed F1+F2 experiment:
interleaves direct SHA-256 queries (`.ask`), KDF queries (`.derive`), honest wallet calls (`.call`),
own-prover invocations (`.prove`), and Pool/validator call submissions (`.submitPool`), compiling
deterministically to BOTH F2's `OwnDriver W EntryContext Unit` and F1's `canonicalShaCampaign`. -/
inductive UnifiedAdversary (W : Type) where
  | stop : Bool → UnifiedAdversary W
  | ask : Bytes → (State → UnifiedAdversary W) → UnifiedAdversary W
  | call : ManySpend.Request → Bool →
      (Option (Reply WireI) → UnifiedAdversary W) → UnifiedAdversary W
  | prove : AspisRR.Public → W → (Reply WireI → UnifiedAdversary W) → UnifiedAdversary W
  | submitPool : AspisE2E.F2Morning.Driver.Script Bytes State (ShaCall Unit) →
      (Bool → UnifiedAdversary W) → UnifiedAdversary W
  | derive : AspisE2E.F2Count.Point → (Key → UnifiedAdversary W) → UnifiedAdversary W

namespace UnifiedAdversary

/-- Monadic bind on `F2Morning.Driver.Script`. -/
def scriptBind {Q A R1 R2 : Type}
    (p : AspisE2E.F2Morning.Driver.Script Q A R1)
    (f : R1 → AspisE2E.F2Morning.Driver.Script Q A R2) :
    AspisE2E.F2Morning.Driver.Script Q A R2 :=
  match p with
  | .done r => f r
  | .ask q k => .ask q (fun a => scriptBind (k a) f)
  | .derive pt k => .derive pt (fun y => scriptBind (k y) f)

/-- Deterministic F2 projection: compiles ONE `UnifiedAdversary W` to `OwnDriver W EntryContext Unit`,
running each submitted `ShaCall Unit`'s canonical SHA-256 program and extracting its exact verifier
`EntryContext` for `fnLog`. -/
def toOwnDriver {W : Type} (dc : DataCells) (lc : LamportCells) (padding : EntryContext) :
    UnifiedAdversary W → OwnDriver W EntryContext Unit
  | .stop b => .stop b
  | .ask q k => .ask q (fun a => toOwnDriver dc lc padding (k a))
  | .call r del k => .call r del (fun a => toOwnDriver dc lc padding (k a))
  | .prove x w k => .prove x w (fun a => toOwnDriver dc lc padding (k a))
  | .submitPool p k =>
    .submit
      (scriptBind p fun sc =>
        AspisE2E.F2Morning.Driver.Script.ofProgram
          (toHonestProg (bind (sc.canonicalProgram dc lc)
            (fun ans => .done (callReceiptContext dc lc padding sc ans)))))
      (fun ok => toOwnDriver dc lc padding (k ok))
  | .derive pt k => .derive pt (fun y => toOwnDriver dc lc padding (k y))

/-- Step ONE `UnifiedAdversary W` forward through `.ask`, `.derive`, `.prove`, and `.call` until
the next `.submitPool` (or `.stop`), producing a `MemoizedProgramLaw.Program` for F1's
`canonicalShaCampaign`. -/
def stepToNextPoolCall {W : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (honestCall : Nat → ManySpend.Request → HonestCall.Program Bytes State (Reply WireI))
    (noopCall : ShaCall Unit)
    (a : UnifiedAdversary W) (callIdx ownIdx : Nat) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State
      (ShaCall Unit × (Bool → UnifiedAdversary W) × Nat × Nat) :=
  match a with
  | .stop b => .done (noopCall, fun _ => .stop b, callIdx, ownIdx)
  | .ask q k => .ask q (fun st => stepToNextPoolCall own honestCall noopCall (k st) callIdx ownIdx)
  | .derive pt k => stepToNextPoolCall own honestCall noopCall (k (realKDF pt)) callIdx ownIdx
  | .prove x w k =>
    bind (toV8Prog (own ownIdx () x w)) fun rep =>
      stepToNextPoolCall own honestCall noopCall (k rep) callIdx (ownIdx + 1)
  | .call req del k =>
    bind (toV8Prog (honestCall callIdx req)) fun rep =>
      stepToNextPoolCall own honestCall noopCall (k (if del then some rep else none)) (callIdx + 1) ownIdx
  | .submitPool p k =>
    bind (toV8Prog (p.sha realKDF)) fun sc =>
      .done (sc, k, callIdx, ownIdx)

/-- Campaign state for F1's `canonicalShaCampaign` driven by ONE `UnifiedAdversary W`. -/
structure CampState (W : Type) where
  adv : UnifiedAdversary W
  callIdx : Nat
  ownIdx : Nat

/-- Deterministic F1 selector compiled from ONE `UnifiedAdversary W`. -/
def toShaSelect {W : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (honestCall : Nat → ManySpend.Request → HonestCall.Program Bytes State (Reply WireI))
    (noopCall : ShaCall Unit)
    (st : CampState W) (_hist : ShaHistory) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
  bind (stepToNextPoolCall own honestCall noopCall st.adv st.callIdx st.ownIdx)
    (fun r => .done r.1)

/-- Look up a previously queried SHA-256 input in `hist` so replaying prior rounds never repeats
SHA-256 queries. -/
def lookupShaHist (hist : ShaHistory) (q : Bytes) : Option State :=
  (hist.find? (fun p => decide (p.1 = q))).map Prod.snd

/-- Replay a `HonestCall.Program` using cached answers in `hist` before querying the oracle. -/
def replayHonestProg {α : Type} (hist : ShaHistory) :
    HonestCall.Program Bytes State α → AspisV8R19.MemoizedProgramLaw.Program Bytes State α
  | .done r => .done r
  | .ask q k =>
    match lookupShaHist hist q with
    | some st => replayHonestProg hist (k st)
    | none => .ask q (fun st => replayHonestProg hist (k st))

/-- Deterministically advance ONE `UnifiedAdversary W` through completed campaign outcomes
`outcomes : List Bool` (replaying past queries from `hist`) and emit the next round's `ShaCall Unit`.
Structurally recursive on `a`. -/
def replayUnifiedToNext {W : Type} (hist : ShaHistory)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (honestCall : Nat → ManySpend.Request → HonestCall.Program Bytes State (Reply WireI))
    (noopCall : ShaCall Unit)
    (a : UnifiedAdversary W) (outcomes : List Bool) (callIdx ownIdx : Nat) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
  match outcomes with
  | [] =>
    bind (stepToNextPoolCall own honestCall noopCall a callIdx ownIdx) (fun r => .done r.1)
  | b0 :: rest =>
    match a with
    | .stop _ => .done noopCall
    | .ask q k =>
      match lookupShaHist hist q with
      | some st => replayUnifiedToNext hist own honestCall noopCall (k st) (b0 :: rest) callIdx ownIdx
      | none => .ask q (fun st => replayUnifiedToNext hist own honestCall noopCall (k st) (b0 :: rest) callIdx ownIdx)
    | .derive pt k =>
      replayUnifiedToNext hist own honestCall noopCall (k (realKDF pt)) (b0 :: rest) callIdx ownIdx
    | .prove x w k =>
      bind (replayHonestProg hist (own ownIdx () x w)) fun rep =>
        replayUnifiedToNext hist own honestCall noopCall (k rep) (b0 :: rest) callIdx (ownIdx + 1)
    | .call req del k =>
      bind (replayHonestProg hist (honestCall callIdx req)) fun rep =>
        replayUnifiedToNext hist own honestCall noopCall (k (if del then some rep else none)) (b0 :: rest) (callIdx + 1) ownIdx
    | .submitPool _ k =>
      replayUnifiedToNext hist own honestCall noopCall (k b0) rest callIdx ownIdx

/-- Combined campaign state for F-5 + F-3: `nPre` prior chain rounds from `deployState` to
`initialState`, followed by `nCamp` campaign rounds driven deterministically by ONE `UnifiedAdversary W`. -/
abbrev UnifiedCampState (S_pre : Type) := S_pre × Nat × List Bool

/-- Deterministic F1 selector for `nPre` prior rounds + `nCamp` campaign rounds driven by ONE `uadv`. -/
def unifiedSelect {S_pre W : Type} (nPre : Nat)
    (preSelect : S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (honestCall : Nat → ManySpend.Request → HonestCall.Program Bytes State (Reply WireI))
    (noopCall : ShaCall Unit)
    (uadv : UnifiedAdversary W)
    (st : UnifiedCampState S_pre) (hist : ShaHistory) :
    AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
  if st.2.1 < nPre then
    preSelect st.1 hist
  else
    replayUnifiedToNext hist own honestCall noopCall uadv st.2.2 0 0

/-- Deterministic F1 state transition for `nPre` prior rounds + `nCamp` campaign rounds. -/
def unifiedStep {S_pre : Type} (nPre : Nat) (pool : solana_pubkey.Pubkey)
    (preStep : S_pre → (c : ShaCall Unit) → c.Answer → S_pre)
    (st : UnifiedCampState S_pre) (c : ShaCall Unit) (ans : c.Answer) :
    UnifiedCampState S_pre :=
  if st.2.1 < nPre then
    (preStep st.1 c ans, st.2.1 + 1, st.2.2)
  else
    (st.1, st.2.1 + 1, st.2.2 ++ [callSucceededBool pool c ans])

/-- Concrete coherence witness: a single-submission `UnifiedAdversary` compiles to BOTH a `.submit`
node in F2 (`toOwnDriver`) AND the exact same `ShaCall Unit` in F1 (`unifiedSelect` at round `nPre`). -/
theorem unified_submitPool_coherence {S_pre W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (nPre : Nat)
    (preSelect : S_pre → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (honestCall : Nat → ManySpend.Request → HonestCall.Program Bytes State (Reply WireI))
    (noopCall sc : ShaCall Unit) (sPre : S_pre) (hist : ShaHistory) :
    let uadv : UnifiedAdversary W := .submitPool (.done sc) (fun _ => .stop true)
    (unifiedSelect nPre preSelect own honestCall noopCall uadv (sPre, nPre, []) hist = .done sc) ∧
    (uadv.toOwnDriver dc lc padding =
      .submit
        (AspisE2E.F2Morning.Driver.Script.ofProgram
          (toHonestProg (bind (sc.canonicalProgram dc lc)
            (fun ans => .done (callReceiptContext dc lc padding sc ans)))))
        (fun _ => .stop true)) := by
  refine ⟨?_, rfl⟩
  simp [unifiedSelect, replayUnifiedToNext, stepToNextPoolCall, AspisE2E.F2Morning.Driver.Script.sha,
    toV8Prog, AspisV8R19.OracleProgramOps.bind]

end UnifiedAdversary

/-! ## 3. Unspent honest-note theft and deterministic extraction reduction (F-4) -/

/-- The unspent-honest-note disjunct of `E2EPoolHonestNoteTheft`: a committed Pool terminal call
`t ∈ calls` whose statement `s ∉ honestBook L` spends a nullifier `R0P.nullifierHash key salt`
belonging to some honest user's key `key ∈ keys` (even if that note was NEVER referenced in
`honestBook`). -/
def E2EPoolUnspentHonestNoteTheft {R Ctx : Type}
    (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (H : Bytes → State)
    (keys : List Key)
    (calls : List (PoolTerminalCall R))
    (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request WireI Bytes State Ctx)) :
    Prop :=
  ∃ t ∈ calls, ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (c : EntryContext) (k : Nat),
    PoolTerminalCommitted inst dc lc H t ∧
    AspisX2.pair_forest.load_terminal_inputs_v1 t.program_id t.accounts t.data = .ok (.Ok inputs) ∧
    OracleTerminalVerifierCall H t.program_id t.accounts t.data c ∧
    (HonestCall.visible L)[k]? =
      some (HonestCall.Seen.verdict (pubOfIdx d0 c) (rustVerdict H c)) ∧
    (∀ s, AspisRREnv.realSourceParser.parse (AspisRRIdxGame.wireIStatement (pubOfIdx d0 c)) = some s →
      s ∉ AspisRR.RealStatement.honestBook AspisRREnv.realSourceParser L) ∧
    ∃ key ∈ keys, ∃ salt : Key,
      R0P.nullifierHash key salt = absDigest (poolRequestNullifier inputs.request)

/-- Run-level Poseidon2 nullifier collision extracted directly from accepted F1 campaign runs
against the honest key list `keys`. -/
def ExtractedHonestNullifierCollision
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (keys : List Key)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ r ∈ runs, ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
    r.reply = true ∧
    SemanticPublicWire.parsePublic (callerImage d0 r.context).statement.pubBytes = some decoded ∧
    AspisRR.RoundKS83.extractWords (view (rustRunView d0 r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d0 r)))
      coins = some w ∧
    SpendRelation.Rspend decoded w ∧
    ∃ key ∈ keys, ∃ salt : Key,
      w.sk ≠ key ∧ R0P.nullifierHash w.sk w.salt = R0P.nullifierHash key salt

/-- Exact honest secret-key recovery extracted directly from accepted F1 campaign runs. -/
def ExtractedHonestKeyHit
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (keys : List Key)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ r ∈ runs, ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
    r.reply = true ∧
    SemanticPublicWire.parsePublic (callerImage d0 r.context).statement.pubBytes = some decoded ∧
    AspisRR.RoundKS83.extractWords (view (rustRunView d0 r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d0 r)))
      coins = some w ∧
    SpendRelation.Rspend decoded w ∧
    w.sk ∈ keys

/-- **Deterministic F-4 extraction reduction for unspent honest notes**:
On the single campaign's own `extractedPoolCalls`, ANY committed Pool terminal spend of an unspent
honest note implies EITHER:
1. `BadExtractV` (a verifier soundness forgery already bounded by F1), OR
2. `ExtractedHonestNullifierCollision` (an explicit Poseidon2 nullifier collision), OR
3. `ExtractedHonestKeyHit` (the extractor recovers an honest user's secret spending key `w.sk ∈ keys`). -/
theorem unspent_honest_note_theft_imp_badExtract_or_key_or_coll {S Ctx : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (select : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (kV : Nat) (pool : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (keys : List Key)
    (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request WireI Bytes State Ctx))
    (hCalls : ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map
      (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV)
    (hUnspent : E2EPoolUnspentHonestNoteTheft solana dc lc d0 H keys
      (extractedPoolCalls pool ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible))
      L) :
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    BadExtractV D d0 adv kV H coins ∨
    ExtractedHonestNullifierCollision D d0 keys (campaignRunsV D d0 adv kV H) coins ∨
    ExtractedHonestKeyHit D d0 keys (campaignRunsV D d0 adv kV H) coins := by
  intro driver contexts adv
  by_cases hBad : BadExtractV D d0 adv kV H coins
  · exact Or.inl hBad
  · right
    obtain ⟨t, htMem, inputs, c, _k, _hCom, hLoad, _hCall, _hk, _hFresh, key, hKeyMem, salt, hNfEq⟩ := hUnspent
    obtain ⟨hProg, _hMagic, hFrame⟩ :=
      extractedPoolCalls_committed_and_frame dc lc pool select step n state H t htMem
    have hSub : ∃ r ∈ campaignRunsV D d0 adv kV H,
        OracleTerminalVerifierCall H pool t.accounts t.data r.context :=
      successful_frame_receipt (dc := dc) (lc := lc) (H := H)
        (pool := pool) (accounts := t.accounts) (data := t.data) metas clone
        select step n state padding D d0 kV hCalls hFrame
    obtain ⟨r, hrMem, hrCall⟩ := hSub
    have hShadow : r.reply = rustVerdict H r.context :=
      AspisE2E.AsmGlue.Custody.shadow_reply_eq'
        (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d0)
        (rustVerdict H) adv H kV [] [] [] r hrMem
    obtain ⟨inputs', s, hLoad', hV, hParse, hImage⟩ :=
      verifier_call_statement D d0 ContractAny H pool t.accounts t.data r.context hrCall
    rw [hProg] at hLoad
    have hInEq : inputs' = inputs :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
    subst hInEq
    have hrTrue : r.reply = true := hShadow.trans hV
    have hNotNode : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d0 r) coins :=
      fun hf => hBad ⟨r, hrMem, hf⟩
    have hExtNe : AspisRR.RoundKS83.extractWords (view (rustRunView d0 r)).2.1.1
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d0 r)))
        coins ≠ none := by
      intro hNone
      exact hNotNode ⟨hrTrue, hNone⟩
    cases hExt : AspisRR.RoundKS83.extractWords (view (rustRunView d0 r)).2.1.1
        (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d0 r)))
        coins with
    | none => exact absurd hExt hExtNe
    | some w =>
      obtain ⟨decoded, hDecParse, hRspend⟩ := extractWords_some_valid _ _ coins w hExt
      have hDecEq : decoded.nullifier = absDigest (poolRequestNullifier inputs'.request) := by
        have hImgNf := image_nullifier inputs'.request s hImage
        have hSame : s = decoded := by
          have hP1 : AspisRREnv.realSourceParser.parse
              (AspisRRIdxGame.wireIStatement (pubOfIdx d0 r.context)) = some s := hParse
          have hP2 : SemanticPublicWire.parsePublic
              (callerImage d0 r.context).statement.pubBytes = some decoded := hDecParse
          have hWire : (AspisRRIdxGame.wireIStatement (pubOfIdx d0 r.context)).pubBytes =
              (callerImage d0 r.context).statement.pubBytes := rfl
          unfold AspisRREnv.realSourceParser at hP1
          dsimp only at hP1
          rw [hWire, hP2] at hP1
          exact Option.some.inj hP1.symm
        rw [← hSame, hImgNf]
      have hNfMatch : R0P.nullifierHash w.sk w.salt = R0P.nullifierHash key salt := by
        rw [← hRspend.2.1.nullifier, hDecEq, ← hNfEq]
      by_cases hSk : w.sk = key
      · exact Or.inr ⟨r, hrMem, decoded, w, hrTrue, hDecParse, hExt, hRspend, hSk ▸ hKeyMem⟩
      · exact Or.inl ⟨r, hrMem, decoded, w, hrTrue, hDecParse, hExt, hRspend,
          key, hKeyMem, salt, hSk, hNfMatch⟩

/-- **Unified F1 + unspent-note reduction step**:
From the decomposed Theorem A3 premises (running `nPre + nCamp` rounds from `deployState` through
reachable `initialState`, with `Q := Q_own + 2 * kP + 1585 * kV`), proves:
1. Full deployment-to-end nullifier uniqueness across `fullTs H`,
2. Campaign native-vault shape and rent preservation from `initialState H` to `after H`,
3. Verifier program-ID snapshot binding across all committed roots of `fullTs H`,
4. Pointwise for every `(H, coins)` and ANY F2 log `L`:
   `TheoremA3Bad ... H coins ∨ (E2EPoolUnspentHonestNoteTheft ... (extractedPoolCalls ...) L ∧ ¬ ExtractedHonestKeyHit ...) → BadExtractV ... H coins ∨ collFound (H, coins)`,
5. Uniform `BadExtractV` bound `∀ g, campaignMass (domV ...) g (BadExtractV ...) ≤ (Q + kV) / 2^100`. -/
theorem theoremA3_and_unspent_imp_badExtract_or_coll {S Ctx : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q_own kP kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (keys : List Key)
    (collFound : CampaignSample → Prop)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hkV : 1 ≤ kV)
    (hCaps : ∀ H,
      let fs := (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2
      (fs.map (fun f => f.own.length)).sum ≤ Q_own ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV)
    (adoptedTx : ∀ H, ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t)
    (hFeePayer : ∀ H, ∀ t ∈ visibleTransactions (fun stream => (campaignTxLog pool runner deployState stream).drop nPre)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → PreprocessFeePayerOwnerRow system t.1)
    (hPoolExec : ∀ H, ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r)
    (hRetAttr : ∀ H, ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyVis : ∀ H, ∀ t ∈ visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H,
      let initSt := campaignFinalState pool runner deployState
        (((eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2.map ShaFrame.visible).take nPre)
      AspisRefine.NativeSol.NativeVaultShape pool (initSt nv.vaultKey) ∧
      nv.rentMin ≤ (initSt nv.vaultKey).copied_lamports.val)
    (hReduceColl : ∀ H coins
      (L : Reached.PathLedger D d0
        (replayAdversary (project (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])
          (receiptContexts (R := Unit) dc lc padding)) padding)
        kV dc lc cellBytes1 pool token system (cellBytes1 ∘ dc) cellLamports H),
      (∃ pre, visibleTransactions (campaignTxLog pool runner deployState)
        (eval H (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])).2 =
        pre ++ (L.initTx :: L.rest)) →
      SeqPoseidon2Collision (L.events ContractAny borrow deref H)
        (extWOf D d0
          (replayAdversary (project (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])
            (receiptContexts (R := Unit) dc lc padding)) padding)
          kV (L.events ContractAny borrow deref) H coins) →
      collFound (H, coins))
    (hReduceUnspentColl : ∀ H coins,
      ExtractedHonestNullifierCollision D d0 keys
        (campaignRunsV D d0
          (replayAdversary (project (canonicalShaCampaign dc lc select step (nPre + nCamp) state [])
            (receiptContexts (R := Unit) dc lc padding)) padding)
          kV H) coins →
      collFound (H, coins)) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullProject := campaignTxLog pool runner deployState
    let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
    let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
    let campTxs := fun H => visibleTransactions campProject (eval H driver).2
    let after := fun H =>
      campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    let Q := Q_own + 2 * kP + 1585 * kV
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    (∀ H coins (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request WireI Bytes State Ctx)),
      (TheoremA3Bad D d0 ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives H coins ∨
       (E2EPoolUnspentHonestNoteTheft solana dc lc d0 H keys
          (extractedPoolCalls pool ((eval H driver).2.map ShaFrame.visible)) L ∧
        ¬ ExtractedHonestKeyHit D d0 keys (campaignRunsV D d0 adv kV H) coins)) →
      BadExtractV D d0 adv kV H coins ∨ collFound (H, coins)) ∧
    (∀ g : Bytes → State,
      campaignMass (domV D d0 adv kV) g (BadExtractV D d0 adv kV) ≤
        ((Q : ℚ) + (kV : ℚ)) / (2 : ℚ) ^ 100) := by
  intro driver contexts adv fullProject campProject fullTs campTxs after Q
  have hSha : ∀ H, (eval H driver).1.length ≤ Q :=
    shared_sha_budget_of_decomposed dc lc select step (nPre + nCamp) state Q_own kP kV hCaps
  have hCalls : ∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV :=
    fun H => (hCaps H).2.2
  let g0 : Bytes → State := fun _ => 0
  obtain ⟨hNodup, hVaults, hIds, _, _⟩ :=
    theoremA3_core dc lc D d0 ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q kV pool token system cellLamports
      rows deployState runner rootEnv natives g0
      ContractReserve hkV hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  have hCampSeq : ∀ H, Transactions13 (campTxs H) (initialState H) (after H) := by
    intro H
    have hDrop := campaignTxLog_drop pool runner deployState ((eval H driver).2.map ShaFrame.visible) nPre
    have hAfter : after H = campaignFinalState pool runner (initialState H)
        (((eval H driver).2.map ShaFrame.visible).drop nPre) := by
      dsimp only [after, initialState]
      conv_lhs => rw [← List.take_append_drop nPre ((eval H driver).2.map ShaFrame.visible)]
      exact campaignFinalState_append pool runner deployState _ _
    dsimp only [campTxs, visibleTransactions, campProject]
    rw [hDrop, hAfter]
    exact campaignTxLog_transactions13 pool runner (initialState H)
      (((eval H driver).2.map ShaFrame.visible).drop nPre)
  have hCampCov : ∀ H, receiptCoverage pool (campTxs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    receiptCoverage_drop pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) nPre
      (campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible))
  have hCampSource : ∀ H, ∀ t ∈ campTxs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed
      (adoptedTx H t (List.mem_of_mem_drop ht))
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t (List.mem_of_mem_drop ht))
      (hPoolExec H t (List.mem_of_mem_drop ht))
      (hRetAttr H t (List.mem_of_mem_drop ht))
      (hCopyVis H t (List.mem_of_mem_drop ht))
  have hCampBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ campTxs H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  refine ⟨hNodup, hVaults, hIds, ?_, ?_⟩
  · intro H coins L hEv
    rcases hEv with hA3 | ⟨hUnsp, hNoKey⟩
    · rcases hA3 with hCore | hSame
      · left
        rcases hCore with hUnearned | hRootHist | hDup
        · exact unearned_native_payout_imp_badExtract dc lc D d0 ContractAny cellBytes1
            select step (nPre + nCamp) state padding campProject kV pool token system cellLamports rows
            initialState after natives H coins (hCalls H) (hCampSeq H) (hCampSource H) (hCampCov H)
            (hCampBal H) (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
        · exact unauthenticated_root_history_imp_badExtract D d0 ContractAny adv kV dc lc
            cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
            fullTs H coins hRootHist
        · obtain ⟨m, hm⟩ := hDup
          exact False.elim (hm (hNodup H m))
      · by_cases hB : BadExtractV D d0 adv kV H coins
        · exact Or.inl hB
        · right
          obtain ⟨Lp, hPre, hColl⟩ := same_note_double_spend_imp_p2coll D d0 ContractAny adv kV
            dc lc cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
            fullTs H coins (hNodup H) hB hSame
          exact hReduceColl H coins Lp hPre hColl
    · rcases unspent_honest_note_theft_imp_badExtract_or_key_or_coll dc lc D d0 ContractAny
          select step (nPre + nCamp) state padding kV pool rows.metas rows.clone H coins keys L
          (hCalls H) hUnsp with hB | hColl | hKey
      · exact Or.inl hB
      · exact Or.inr (hReduceUnspentColl H coins hColl)
      · exact False.elim (hNoKey hKey)
  · intro g
    exact badExtract_bound_d4_of_shared_sha dc lc D d0 ContractAny ContractReserve
      select step (nPre + nCamp) state padding Q kV hkV hSha g

#print axioms extractedPoolCalls_nonempty_of_committed_terminal
#print axioms extractedPoolCalls_committed_and_frame
#print axioms UnifiedAdversary.toOwnDriver
#print axioms UnifiedAdversary.toShaSelect
#print axioms UnifiedAdversary.unifiedSelect
#print axioms UnifiedAdversary.unifiedStep
#print axioms UnifiedAdversary.unified_submitPool_coherence
#print axioms unspent_honest_note_theft_imp_badExtract_or_key_or_coll
#print axioms theoremA3_and_unspent_imp_badExtract_or_coll

end AspisE2E.TheoremB3
