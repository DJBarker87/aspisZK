import E2ETheoremB5
import NativeGuardedReservationProvenance
import E2EExactAllocWallet

/-!
# E2ETheoremB6AbortCapped — V7 Fuel-Capped `loadedProgram`, Redundant Prover Row Discharges, and Explicit `HonestProverAllocSucceeds` Premise

Constructive V7 fuel cap, redundant prover-binder discharges, and the explicit named
honest-device allocation premise `HonestProverAllocSucceeds` on top of the frozen `.olean` base
(zero edits to `E2EPortHNightCanonicalCall`, `E2ETheoremB4*`, or `E2ETheoremB5*`):

1. **V7 (`capProg`, `ShaCall.cappedCanonicalProgram`, `UnifiedAdversary4.toOwnDriver6`)**:
   Constructively fuel-caps `sc.canonicalProgram dc lc` at `1587` SHA-256 reads (`2` pool +
   `1585` verifier), proving BOTH:
   - `ProgReadsBounded 1587 (toHonestProg (sc.cappedCanonicalProgram dc lc))` unconditionally for
     every `sc : ShaCall R` (and `ProgReadsBounded 0` whenever `sc` does not load);
   - `eval H (sc.cappedCanonicalProgram dc lc) = eval H (sc.canonicalProgram dc lc)` (exact equality
     of both query trace `.1` and return answer `.2`) for every oracle `H`.
   Defines `UnifiedAdversary4.toOwnDriver6`, identical to `toOwnDriver4` except `.submitPool` uses
   `sc.cappedCanonicalProgram dc lc`, and proves `driver4_sha_budget_le_of_toOwnDriver6`.

2. **Redundant Prover Binders Discharged (`AUDIT-B14.md` §1)**:
   - `stdTryFromSliceArrayRow_of_aeneas` and `stdVecIntoIterU16_of_aeneas` prove
     `StdTryFromSliceArrayRow` and `StdVecIntoIterU16` unconditionally from `Aeneas.Std` alone.
   - `hrev_of_revBits_b6`, `hRevSpec_of_revBits_b6`, and `mkGuardLibraryRows2_b6` derive
     `StdU32ReverseBitsRow`, `PTOP.QuickPin3.StdU32ReverseBits`, and `GuardLibraryRows2` from the
     single owner-adopted row `revBits : PTOP.R2L.C.StdU32ReverseBits` (together with already-bound
     `contents_exact`, `sortAdopted`, `dedupAdopted`, and proved `platformWord_holds`).

3. **V3–V6 (`HonestProverAllocSucceeds`, explicit premise, not adopted — owner 19 Dec 2026)**:
   After the proved per-call allocation-abort obstruction on the frozen `1b85fbcc301` pin
   (`E2ETheoremB6AllocObstruction.lean` / `SOUND-LEDGER.md` §24), the hidden global branch
   (`FwalletAllocAbort` / `rngCapAllocAbort` / `ProverAllocAvailable`) is deleted completely.
   `theoremB6_unified` and `theoremB6_inMemory` invoke `Fwallet` and `rngCapOf5` directly under
   the single explicit named premise `HonestProverAllocSucceeds` (not an adopted soundness row;
   the owner's 16 Dec 2026 rule that allocation-success rows are never adopted soundness rows
   stands), narrowed strictly to the exact discrete `try_reserve_exact` sizes requested by the
   frozen `1b85fbcc301` client prover (from `816 B` for V3 up to `16,777,216 B` = `16 MiB` for
   `1,048,576 × 16 B` `QM31`, with no interval over-approximations or unused sizes).
   `honestProverAllocSucceeds_joint_sat` and `honestProverAllocSucceeds_refutable` prove joint
   satisfiability with `StdVecTryReserveExactContents` in an exact-size-only allocator model
   (which also strictly refutes the prior interval-bounded `Stage57AllocationRequirements` and
   `Stage8AllocationRequirements`) and refutability under an OOM/panic allocator.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB6AbortCapped

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open ProverAspis PVQM31
open V1Close
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation AspisWideTower CompPoly
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open AspisE2E.PortH AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha (ShaCall ShaHistory ShaFrame TerminalCall canonicalShaCampaign)
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toV8Prog toHonestProg callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.Bounded
open AspisE2E.WitnessHardnessN1 (Key KeyUniformIndep epsB4 epsB4_le_mult epsP2Coll_le_mult)
open AspisE2E.F2WitnessIdeal (QAlg KDFRandomOracle realKDF)
open AspisE2E.F2Keyed AspisE2E.F2KeyedE2EConstructed AspisE2E.F2Count AspisE2E.F2Law
open AspisE2E.F2Fac (typed)
open AspisE2E.F2Night (traceInputKey traceInputSalt compileReturn32_trace_nullifier typed_parse_nullifier)
open AspisE2E.F2Morning AspisE2E.F2Average
open AspisE2E.F2Morning.Driver AspisE2E.F2Morning.Probe
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf idealKeyProduct pushLaw
  push_idealKeyProduct_keyUniformIndep epsHKDFKeyIndepSha256 hkdfKeyIndependence_mass_le)
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure PTOP.R2L.FixWrap
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM ManySpend.RrFinalM2 ManySpend.RrFix ManySpend.Quick.AllSlots
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.BlitzEvent AspisRR.BlitzBoundary AspisRR.BlitzLevelBridge
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open AspisRRAvgDom (AvgDominates ind_nonneg ind_true ind_false)
open AspisRRPageOut AspisRRPageOut2Call
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit Klevel_split_kLive)
open AspisRRPageOut3Call (Fwallet walletPostReply Fwallet_fresh_nz_step
  fnLog_wallet_logsMatch_allSlots_of_keysFresh_nz)
open AspisRRPageOut3FreshSim (callerFreshLiveBelow_pageOutMaskWrap2)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Sim7 (ksbridge_level_callerFreshLive_with_pf)
open AspisRRPageOut3Sim7Inv (walletPostProg7_freshNonDead_le_42 callerFreshLive_pageOutMaskWrap2_7_of_no_pf)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisRRPageOut3Final7 (walletExplicitError7 walletPostProg7Map)
open AspisRRPageOut3Contract
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzB2a AspisRR.BlitzB2aW2 AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzB2d AspisRR.BlitzB3fix AspisRR.BlitzAll4 AspisRR.BlitzGlue
open AspisRR.RoundKS14 (decision separatedNode)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open AspisRRPageOut2FreshSim (callerFreshLive CallerFreshLiveBelow)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21
  compactProofVecOfPublication Finset.univ Fintype.card
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw

/-! ## 1. V7: Constructive Fuel-Cap for Frozen `loadedProgram` & `UnifiedAdversary4.toOwnDriver6` -/

/-- Pure structural fuel-cap on `MemoizedProgramLaw.Program Bytes State α`:
- Guarantees syntactic depth `ProgReadsBounded fuel (toHonestProg (capProg fallback fuel p))`
  unconditionally;
- Preserves BOTH the exact query trace `(eval H p).1` and exact return value `(eval H p).2`
  whenever `(eval H p).1.length ≤ fuel`;
- Leaves `.done r` unchanged (`capProg fallback fuel (.done r) = .done r`). -/
def capProg {α : Type} (fallback : α) :
    Nat → AspisV8R19.MemoizedProgramLaw.Program Bytes State α →
    AspisV8R19.MemoizedProgramLaw.Program Bytes State α
  | _, .done r => .done r
  | 0, .ask _ _ => .done fallback
  | fuel + 1, .ask q k => .ask q (fun a => capProg fallback fuel (k a))

theorem capProg_progReadsBounded {α : Type} (fallback : α) :
    ∀ (fuel : Nat) (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α),
      ProgReadsBounded fuel (toHonestProg (capProg fallback fuel p))
  | _, .done _ => by simp [capProg, toHonestProg, ProgReadsBounded]
  | 0, .ask _ _ => by simp [capProg, toHonestProg, ProgReadsBounded]
  | fuel + 1, .ask q k => fun a => capProg_progReadsBounded fallback fuel (k a)

theorem capProg_eval_eq {α : Type} (fallback : α) (H : Bytes → State) :
    ∀ (fuel : Nat) (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α),
      (eval H p).1.length ≤ fuel →
      eval H (capProg fallback fuel p) = eval H p
  | _, .done r, _ => by simp [capProg]
  | 0, .ask q k, hlen => by
      simp only [eval, List.length_cons] at hlen
      omega
  | fuel + 1, .ask q k, hlen => by
      simp only [eval, List.length_cons] at hlen
      have hsub : (eval H (k (H q))).1.length ≤ fuel := by omega
      have ih := capProg_eval_eq fallback H fuel (k (H q)) hsub
      simp only [capProg, eval, ih]

/-- Fuel-capped canonical program for any `ShaCall R`, wrapping the frozen `sc.canonicalProgram dc lc`
at fuel `1587` (`2` pool + `1585` verifier). -/
def cappedCanonicalProgram {R : Type} (dc : DataCells) (lc : LamportCells)
    (sc : ShaCall R) : AspisV8R19.MemoizedProgramLaw.Program Bytes State sc.Answer :=
  capProg (sc.run dc lc (fun _ => fun _ => 0)) 1587 (sc.canonicalProgram dc lc)

/-- **V7 Discharge (1/2)**: `ProgReadsBounded 1587` holds unconditionally for EVERY `sc : ShaCall R`
(including every loaded `TerminalCall` passing through frozen `loadedProgram`). -/
theorem cappedCanonicalProgram_progReadsBounded {R : Type}
    (dc : DataCells) (lc : LamportCells) (sc : ShaCall R) :
    ProgReadsBounded 1587 (toHonestProg (cappedCanonicalProgram dc lc sc)) :=
  capProg_progReadsBounded _ 1587 (sc.canonicalProgram dc lc)

/-- **V7 Discharge (2/2)**: `cappedCanonicalProgram dc lc sc` has the EXACT SAME evaluation
(both SHA-256 query history `.1` and return answer `.2`) as the frozen `sc.canonicalProgram dc lc`
for every oracle `H`. -/
theorem cappedCanonicalProgram_eval_eq {R : Type}
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State) (sc : ShaCall R) :
    eval H (cappedCanonicalProgram dc lc sc) = eval H (sc.canonicalProgram dc lc) := by
  apply capProg_eval_eq
  obtain ⟨_, ver, hEq, hPool, hVer⟩ := sc.canonicalProgram_spec dc lc H
  rw [hEq, List.length_append]
  have hB : sc.isPool.toNat ≤ 1 := by cases sc.isPool <;> decide
  omega

/-- Unloaded `TerminalCall` (where `load_terminal_inputs_v1` does not return `.ok (.Ok _)`)
retains syntactic depth `ProgReadsBounded 0` after fuel-capping. -/
theorem terminalCall_cappedCanonicalProgram_progReadsBounded_zero {R : Type}
    (dc : DataCells) (lc : LamportCells) (c : TerminalCall R)
    (hNoLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data = .ok (.Ok inputs)) :
    ProgReadsBounded 0 (toHonestProg (cappedCanonicalProgram dc lc (ShaCall.terminal c))) := by
  have hDone : (ShaCall.terminal c).canonicalProgram dc lc =
      .done (do
        let loaded ← pair_forest.load_terminal_inputs_v1 c.pool c.accounts c.data
        match loaded with
        | .Err err => .ok ((.Err err, c.runtime, c.host), c.initial)
        | .Ok _ => .div) := by
    change TerminalCall.canonicalProgram c dc lc = _
    unfold TerminalCall.canonicalProgram
    exact dite_eq_right hNoLoad
  unfold cappedCanonicalProgram
  rw [hDone]
  simp [capProg, toHonestProg, ProgReadsBounded]

/-- Direct call whose `canonicalProgram` is `.done _` retains `ProgReadsBounded 0`. -/
theorem cappedCanonicalProgram_progReadsBounded_of_done {R : Type}
    (dc : DataCells) (lc : LamportCells) (sc : ShaCall R) (r : sc.Answer)
    (hDone : sc.canonicalProgram dc lc = .done r) :
    ProgReadsBounded 0 (toHonestProg (cappedCanonicalProgram dc lc sc)) := by
  unfold cappedCanonicalProgram
  rw [hDone]
  simp [capProg, toHonestProg, ProgReadsBounded]

/-- **Deterministic F2 projection (`toOwnDriver6`)** with V7 discharged: identical to
`UnifiedAdversary4.toOwnDriver4` except `.submitPool` runs `cappedCanonicalProgram dc lc sc`
(which has identical `eval H` on every oracle `H` and unconditional `ProgReadsBounded 1587`). -/
def toOwnDriver6 {W : Type} (dc : DataCells) (lc : LamportCells) (padding : EntryContext) :
    UnifiedAdversary4 W → OwnDriver W EntryContext Unit
  | .stop b => .stop b
  | .ask q k => .ask q (fun a => toOwnDriver6 dc lc padding (k a))
  | .call r del k => .call r del (fun a => toOwnDriver6 dc lc padding (k a))
  | .prove x w k => .prove x w (fun a => toOwnDriver6 dc lc padding (k a))
  | .submitPool p k =>
    UnifiedAdversary4.scriptBindDriver p fun sc =>
      UnifiedAdversary4.progBindDriver (cappedCanonicalProgram dc lc sc) fun ans =>
        .submit (.done (callReceiptContext dc lc padding sc ans))
          (fun _ => toOwnDriver6 dc lc padding (k sc ans))
  | .derive pt k => .derive pt (fun y => toOwnDriver6 dc lc padding (k y))

private theorem ownCampBounded_scriptBindDriver6 {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State) :
    ∀ (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
      (k : α → OwnDriver W EntryContext Unit) (q ks n : Nat),
      OwnCampBounded own q ks n ((UnifiedAdversary4.scriptBindDriver p k).project realKDF) →
      (eval H (toV8Prog (p.sha realKDF))).1.length ≤ q ∧
      OwnCampBounded own (q - (eval H (toV8Prog (p.sha realKDF))).1.length) ks n
        ((k (eval H (toV8Prog (p.sha realKDF))).2).project realKDF)
  | .done r, k, q, ks, n, hB => by
      simpa [UnifiedAdversary4.scriptBindDriver, AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval] using hB
  | .ask qry f, k, q, ks, n, hB => by
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        obtain ⟨h1, h2⟩ := ownCampBounded_scriptBindDriver6 own H (f (H qry)) k q' ks n (hB (H qry))
        simp only [AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval, List.length_cons]
        refine ⟨Nat.succ_le_succ h1, ?_⟩
        simpa [Nat.succ_sub_succ] using h2
  | .derive pt f, k, q, ks, n, hB =>
      ownCampBounded_scriptBindDriver6 own H (f (realKDF pt)) k q ks n hB

private theorem ownCampBounded_progBindDriver6 {W α : Type}
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State) :
    ∀ (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
      (k : α → OwnDriver W EntryContext Unit) (q ks n : Nat),
      OwnCampBounded own q ks n ((UnifiedAdversary4.progBindDriver p k).project realKDF) →
      (eval H p).1.length ≤ q ∧
      OwnCampBounded own (q - (eval H p).1.length) ks n ((k (eval H p).2).project realKDF)
  | .done r, k, q, ks, n, hB => by
      simpa [UnifiedAdversary4.progBindDriver, eval] using hB
  | .ask qry f, k, q, ks, n, hB => by
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        obtain ⟨h1, h2⟩ := ownCampBounded_progBindDriver6 own H (f (H qry)) k q' ks n (hB (H qry))
        simp only [eval, List.length_cons]
        refine ⟨Nat.succ_le_succ h1, ?_⟩
        simpa [Nat.succ_sub_succ] using h2

private theorem eval_consistent6 {α : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α) :
    ∀ qa ∈ (eval H p).1, qa.2 = H qa.1 := by
  induction p with
  | done _ => intro _ h; exact False.elim (List.not_mem_nil h)
  | ask qry k ih =>
    intro qa hqa
    rcases List.mem_cons.mp hqa with rfl | htail
    · rfl
    · exact ih (H qry) qa htail

private theorem replayToNextPoolCall4_cached_prefix6 {UA W : Type} {nCalls : Nat}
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
        let seg := UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM u
        let ev := eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)
        ev.1.length ≤ seg.1.length ∧
        (∀ qa ∈ seg.1, qa ∈ hist ∨ qa ∈ ev.1) ∧
        (match seg.2 with
         | none => ev.2 = idleNoopCall otherProgId
         | some tup => ev.2 = tup.1)
      | ⟨c0, ans0⟩ :: rest =>
        let seg := UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM u
        (∀ qa ∈ seg.1, qa ∈ hist) →
        match seg.2 with
        | none =>
          eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist a (⟨c0, ans0⟩ :: rest) callIdx idx ownIdx stM u) =
          ([], idleNoopCall otherProgId)
        | some (_, cont, ci', i', oi', sm', u') =>
          eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist a (⟨c0, ans0⟩ :: rest) callIdx idx ownIdx stM u) =
          eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId hist (cont c0 ans0) rest ci' i' oi' sm' u') := by
  induction a with
  | stop _ =>
    intro _ _ _ _ _ prior
    cases prior with
    | nil => exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    | cons _ _ => intro _; dsimp only [UnifiedAdversary4.stepSeg4, UnifiedAdversary4.replayToNextPoolCall4]; rfl
  | ask qry cont ih =>
    intro callIdx idx ownIdx stM u prior
    cases prior with
    | nil =>
      dsimp only
      unfold UnifiedAdversary4.replayToNextPoolCall4 UnifiedAdversary4.stepSeg4
      cases hLook : AspisE2E.TheoremB3.UnifiedAdversary.lookupShaHist hist qry with
      | some st =>
        have hst : st = H qry := lookupShaHist_eq_oracle H hist hCons qry st hLook
        subst hst
        have hRec := ih (H qry) callIdx idx ownIdx stM u []
        dsimp only at hRec ⊢
        refine ⟨Nat.le_trans hRec.1 (Nat.le_succ _), fun qa hqa => ?_, hRec.2.2⟩
        rcases List.mem_cons.mp hqa with rfl | htail
        · left
          unfold AspisE2E.TheoremB3.UnifiedAdversary.lookupShaHist at hLook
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
      dsimp only [UnifiedAdversary4.stepSeg4] at hCached ⊢
      have hHead : (qry, H qry) ∈ hist := hCached (qry, H qry) List.mem_cons_self
      obtain ⟨st, hLook⟩ := lookupShaHist_isSome_of_mem hist qry (H qry) hHead
      have hst : st = H qry := lookupShaHist_eq_oracle H hist hCons qry st hLook
      subst hst
      simp only [UnifiedAdversary4.replayToNextPoolCall4, hLook]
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
      unfold UnifiedAdversary4.replayToNextPoolCall4 UnifiedAdversary4.stepSeg4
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
      dsimp only [UnifiedAdversary4.stepSeg4] at hCached ⊢
      have hNil := eval_replayV8Prog_nil_of_cached H hist hCons (toV8Prog (own ownIdx () x w))
        (fun qa hqa => hCached qa (List.mem_append_left _ hqa))
      simp only [UnifiedAdversary4.replayToNextPoolCall4, eval_bind, hNil, hRep.1, List.nil_append, Prod.mk.eta]
      exact ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u (hd :: rest)
        (fun qa hqa => hCached qa (List.mem_append_right _ hqa))
  | call req del cont ih =>
    intro callIdx idx ownIdx stM u prior
    have hRep := eval_replayV8Prog_val_and_le H hist hCons
      (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext base program seeds rc callIdx idx stM u req)
    cases prior with
    | nil =>
      dsimp only
      unfold UnifiedAdversary4.replayToNextPoolCall4 UnifiedAdversary4.stepSeg4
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
      dsimp only [UnifiedAdversary4.stepSeg4] at hCached ⊢
      have hNil := eval_replayV8Prog_nil_of_cached H hist hCons
        (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext base program seeds rc callIdx idx stM u req)
        (fun qa hqa => hCached qa (List.mem_append_left _ hqa))
      simp only [UnifiedAdversary4.replayToNextPoolCall4, eval_bind, hNil, hRep.1, List.nil_append, Prod.mk.eta]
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
      rfl

private def PrefixAligned6 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (fullAdv : UnifiedAdversary4 W) (u0 : UA)
    (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory)
    (target : Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA)) : Prop :=
  (∀ p ∈ hist, p.2 = H p.1) ∧
  ∀ hist' : ShaHistory, (∀ p ∈ hist', p.2 = H p.1) → (∀ p ∈ hist, p ∈ hist') →
    ∀ extra : List ((c : ShaCall Unit) × c.Answer),
      eval H (UnifiedAdversary4.select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId u0 fullAdv (prior ++ extra) hist') =
      match target with
      | none => ([], idleNoopCall otherProgId)
      | some (a, callIdx, idx, ownIdx, stM, u) =>
        eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist' a extra callIdx idx ownIdx stM u)

private theorem prefixAligned6_init {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (fullAdv : UnifiedAdversary4 W) (u0 : UA) :
    PrefixAligned6 dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId H fullAdv u0 [] [] (some (fullAdv, 0, 0, 0, [], u0)) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ _ _ => rfl⟩

/-- Budget tracking along `stepSeg4` under `OwnCampBounded` on `toOwnDriver6`. -/
theorem stepSeg4_budget_toOwnDriver6 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State) (a : UnifiedAdversary4 W) :
    ∀ (callIdx idx ownIdx : Nat) (stM : NonceStore) (u : UA) (q k n : Nat),
      OwnCampBounded own q k n ((toOwnDriver6 dc lc padding a).project realKDF) →
      let seg := UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
        a callIdx idx ownIdx stM u
      match seg.2 with
      | none => seg.1.length ≤ q + honestCallShaCap * n
      | some (sc, cont, _, _, _, _, _) =>
        ∃ qRem k' nRem,
          k = k' + 1 ∧
          nRem ≤ n ∧
          seg.1.length + (eval H (sc.canonicalProgram dc lc)).1.length + qRem ≤
            q + honestCallShaCap * (n - nRem) ∧
          OwnCampBounded own qRem k' nRem
            ((toOwnDriver6 dc lc padding (cont sc (sc.run dc lc H))).project realKDF) := by
  induction a with
  | stop _ =>
    intro _ _ _ _ _ q _ n _
    exact Nat.zero_le _
  | ask qry cont ih =>
    intro callIdx idx ownIdx stM u q k n hB
    cases q with
    | zero => exact False.elim hB
    | succ q' =>
      have hRec := ih (H qry) callIdx idx ownIdx stM u q' k n (hB (H qry))
      dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
      cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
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
    rcases hB with ⟨q1, q2, hq12, hOwnB, hNextB⟩
    have hOwnLen : (eval H (toV8Prog (own ownIdx () x w))).1.length ≤ q1 :=
      eval_toV8Prog_reads_le_of_bounded H q1 (own ownIdx () x w) (hOwnB ownIdx ())
    have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) stM u q2 k n
      (hNextB _)
    dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
    cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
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
      have hCallLen : (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req)).1.length ≤ honestCallShaCap :=
        honestWalletModelProg_reads_le schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc callIdx idx stM u req H
      have hRec := ih
        (if del then some (eval H (honestWalletModelProg schedule hnonempty rngCap aC ioOk ioNext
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
      dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
      cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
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
    dsimp only [UnifiedAdversary4.stepSeg4, toOwnDriver6] at hB ⊢
    obtain ⟨hpLen, hAfterP⟩ := ownCampBounded_scriptBindDriver6 own H p _ q k n hB
    let sc0 := (eval H (toV8Prog (p.sha realKDF))).2
    obtain ⟨hcLen, hAfterC⟩ := ownCampBounded_progBindDriver6 own H
      (cappedCanonicalProgram dc lc sc0) _
      (q - (eval H (toV8Prog (p.sha realKDF))).1.length) k n hAfterP
    have hCapEq := cappedCanonicalProgram_eval_eq dc lc H sc0
    rw [hCapEq] at hcLen hAfterC
    cases k with
    | zero => exact False.elim hAfterC
    | succ k' =>
      rcases hAfterC with ⟨q1, q2, hq12, _, hAfterSub⟩
      have hSpec := (ShaCall.canonicalProgram_spec dc lc H sc0).1
      refine ⟨q2, k', n, rfl, le_refl n, ?_, ?_⟩
      · rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
        have h1 : (eval H (toV8Prog (p.sha realKDF))).1.length ≤ q := hpLen
        have h2 : (eval H (sc0.canonicalProgram dc lc)).1.length ≤
            q - (eval H (toV8Prog (p.sha realKDF))).1.length := hcLen
        have h3 : q1 + q2 ≤ q - (eval H (toV8Prog (p.sha realKDF))).1.length -
            (eval H (sc0.canonicalProgram dc lc)).1.length := hq12
        change (eval H (toV8Prog (p.sha realKDF))).1.length +
            (eval H (sc0.canonicalProgram dc lc)).1.length + q2 ≤ q
        omega
      · have hSub0 := hAfterSub (rustVerdict H (callReceiptContext dc lc padding sc0
          (eval H (sc0.canonicalProgram dc lc)).2))
        rw [hSpec] at hSub0
        exact hSub0

/-- Exact SHA-256 and verifier-call budget for `driver4` under `OwnInClass` on `toOwnDriver6`. -/
theorem driver4_sha_budget_le_of_toOwnDriver6 {UA W : Type} {nCalls : Nat}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (u0 : UA) (b : HonestCall.Budget) (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((toOwnDriver6 dc lc padding fullAdv).project realKDF))
    (H : Bytes → State) :
    let drv := UnifiedAdversary4.driver4 dc lc schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId u0 b.submissions fullAdv
    (eval H drv).1.length ≤ b.work + honestCallShaCap * b.calls ∧
    ((eval H drv).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ b.submissions := by
  have hGen : ∀ (rem : Nat) (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory)
      (target : Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA))
      (q k n : Nat),
      PrefixAligned6 dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
        own otherProgId H fullAdv u0 prior hist target →
      (match target with
       | none => True
       | some (a, _, _, _, _, _) =>
         OwnCampBounded own q k n ((toOwnDriver6 dc lc padding a).project realKDF)) →
      let run := eval H (canonicalShaCampaign dc lc
        (UnifiedAdversary4.select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own otherProgId u0 fullAdv)
        UnifiedAdversary4.step4 rem prior hist)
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
        have hSel0 : eval H (UnifiedAdversary4.select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
              own otherProgId u0 fullAdv prior hist) = ([], idleNoopCall otherProgId) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        generalize hRecSel : eval H (OracleProgramRecording.record (UnifiedAdversary4.select4 schedule hnonempty rngCap aC ioOk ioNext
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
        have hAlignNext : PrefixAligned6 dc lc schedule hnonempty rngCap aC ioOk ioNext
            base program seeds rc own otherProgId H fullAdv u0
            (UnifiedAdversary4.step4 prior (idleNoopCall otherProgId)
              (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
            (hist ++ []) none := by
          refine ⟨by simpa using hAlign.1, fun hist' hC' hSub extra => ?_⟩
          have := hAlign.2 hist' hC' (by simpa using hSub)
            (⟨idleNoopCall otherProgId, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
          simpa [UnifiedAdversary4.step4, List.append_assoc] using this
        have hTail := ih _ _ none q k n hAlignNext trivial
        have hNoopLen : (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).1.length = 0 := by
          rw [hNoop.1]; rfl
        dsimp only [List.length_nil] at hTail ⊢
        refine ⟨by omega, ?_⟩
        omega
      | some tup =>
        rcases tup with ⟨a, callIdx, idx, ownIdx, stM, u⟩
        have hSel0 : eval H (UnifiedAdversary4.select4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
              own otherProgId u0 fullAdv prior hist) =
            eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        generalize hRecSel : eval H (OracleProgramRecording.record (UnifiedAdversary4.select4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId u0 fullAdv prior hist)) = recSel
        have hRecEq : recSel =
            ((eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)).1,
             eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)) := by
          rw [← hRecSel, OracleProgramRecording.eval_record, hSel0]
        subst hRecEq
        simp only [hSel0]
        have hStepB := stepSeg4_budget_toOwnDriver6 dc lc padding schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own H a callIdx idx ownIdx stM u q k n hB
        have hRep := replayToNextPoolCall4_cached_prefix6 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId H hist hAlign.1 a callIdx idx ownIdx stM u []
        dsimp only at hStepB hRep ⊢
        generalize hEvSel : eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
          base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) = evSel
        rw [hEvSel] at hRep
        rcases evSel with ⟨evReads, evCall⟩
        dsimp only at hRep ⊢
        cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap aC ioOk ioNext base program seeds rc own H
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
            · have h2' : p ∈ (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
                  base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)).1 := by
                rw [hEvSel]; exact h2
              exact eval_consistent6 H _ p h2'
          have hAlignNext : PrefixAligned6 dc lc schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId H fullAdv u0
              (UnifiedAdversary4.step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
              (hist ++ evReads)
              none := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨idleNoopCall otherProgId, (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            rw [show UnifiedAdversary4.step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨idleNoopCall otherProgId,
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra) by
              simp [UnifiedAdversary4.step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix6 schedule hnonempty rngCap aC ioOk ioNext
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
            · have h2' : p ∈ (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
                  base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u)).1 := by
                rw [hEvSel]; exact h2
              exact eval_consistent6 H _ p h2'
          have hAlignNext : PrefixAligned6 dc lc schedule hnonempty rngCap aC ioOk ioNext
              base program seeds rc own otherProgId H fullAdv u0
              (UnifiedAdversary4.step4 prior sc (eval H (sc.canonicalProgram dc lc)).2)
              (hist ++ evReads)
              (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u')) := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            rw [show UnifiedAdversary4.step4 prior sc (eval H (sc.canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra) by
              simp [UnifiedAdversary4.step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix6 schedule hnonempty rngCap aC ioOk ioNext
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
    (prefixAligned6_init dc lc schedule hnonempty rngCap aC ioOk ioNext base program seeds rc
      own otherProgId H fullAdv u0) hC

/-! ## 2. V3–V6: Explicit Named Premise `HonestProverAllocSucceeds` (Not Adopted, Owner 19 Dec 2026) -/

/-- Explicit premise, not adopted (owner 19 Dec 2026); B6 covers honest client devices whose
exact finite prover allocations succeed (from `816 B` for V3 up to `16,777,216 B` = `16 MiB` for
`1,048,576 × 16 B` `QM31`, with no interval over-approximations or unused sizes). Per the
16 Dec 2026 owner rule, allocation-success rows are never adopted soundness rows.

Bundles the exact four finite `alloc.vec.Vec.try_reserve_exact` success facts (V3–V6) required by
the frozen `1b85fbcc301` client prover (`Fwallet_fresh_nz_step_exact`), quantifying ONLY over the
exact discrete sizes requested at each prover call site (Variant S2 fixes every size statically):
- `reserve72` (V3, `I2.StdVecTryReserveExactRows72Success`):
  `crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:170` (`links.try_reserve_exact(72)` on
  64-element `Vec<PoolV1PairCopyRowLinkV1>`, total `136 × 6 B = 816 B`);
- `stage57` (V4, `NativeAllocationSuccess AspisE2E.ExactAlloc.Stage57ExactAllocRequirements`):
  empty `Vec` with `Global` at:
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:279,287` (via `crates/aspis-core/src/r0/heap.rs:7`):
    `Usize` at `n ∈ {2, 27}` (`16 B`, `216 B`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:138`:
    `host_commitment.Word` at `n ∈ {2, 27}` (`48–64 B`, `648–864 B`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:142`:
    `Array WideExact 1024` at `n ∈ {2, 27}` (`65,536 B = 64 KiB`, `884,736 B = 864 KiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:145` (via `heap.rs:7`):
    `Array U8 32` at `n = 262,144` (`8,388,608 B = 8 MiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:38`:
    `Vec M31` and `Vec QM31` at `n = 4` (`96 B` each);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29,44` (via `heap.rs:7`):
    `M31` (up to `4,194,304 B = 4 MiB`) and `QM31` (up to `16,777,216 B = 16 MiB` — largest single
    buffer) ONLY at the 18 discrete sizes in `AspisE2E.ExactAlloc.EncodeExactSize`
    (`{2^k | k < 8} ∪ {2^(18 - d) | d < 9} ∪ {2^20}` =
    `{1, 2, 4, 8, 16, 32, 64, 128, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 1048576}`);
- `stage4` (V5, `PTOP.R2L.FixClosure.Stage4AllocSuccess`): empty `Vec` with `Global` at:
  - `crates/aspis-r1-cost-probe/src/prover.rs:435` (called at `prover.rs:344`):
    `Array U8 32` at `n = 262,144` (`8,388,608 B = 8 MiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:196` (via `heap.rs:7`):
    `Point M31` at `n = 262,144` (`2,097,152 B = 2 MiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:13`:
    `Vec M31` at `n = 9` (`216 B`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:215,224` (via `heap.rs:7`):
    `M31` at `n = 2^(18 - d)` for `d < 9` (`4,096 B` to `1,048,576 B = 1 MiB`);
- `stage8` (V6, `NativeAllocationSuccess AspisE2E.ExactAlloc.Stage8ExactAllocRequirements`):
  empty `Vec` with `Global` at:
  - `crates/aspis-r1-cost-probe/src/weights.rs:352` (`1024 = 2^10`, `32,768 B`) and
    `crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29` (via `heap.rs:7`, called from
    `prover.rs:477`): `WideExact` (up to `8,388,608 B = 8 MiB`) ONLY at the 17 discrete sizes in
    `AspisE2E.ExactAlloc.EvalExactSize` (`{2^k | k < 8} ∪ {2^(18 - d) | d < 9}`);
  - `crates/aspis-r1-cost-probe/src/prover.rs:435` (called at `prover.rs:479`):
    `Array U8 32` at `n = 262,144` (`8,388,608 B = 8 MiB`). -/
structure HonestProverAllocSucceeds : Prop where
  reserve72 : I2.StdVecTryReserveExactRows72Success
  stage57 : NativeAllocationSuccess AspisE2E.ExactAlloc.Stage57ExactAllocRequirements
  stage4 : PTOP.R2L.FixClosure.Stage4AllocSuccess
  stage8 : NativeAllocationSuccess AspisE2E.ExactAlloc.Stage8ExactAllocRequirements

/-- Parametric form of `HonestProverAllocSucceeds` over an arbitrary interpretation `tryReserve`
of `alloc.vec.Vec.try_reserve_exact`, used for the joint non-trivial consistency model and
refutation proofs. -/
structure HonestProverAllocSucceedsParam
    (tryReserve : {T : Type} → Type → alloc.vec.Vec T → Usize →
      Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T)) : Prop where
  reserve72 : I2.StdVecTryReserveExactRows72Success (@tryReserve _)
  stage57 : ∀ (T A : Type) (v : alloc.vec.Vec T) (n : Usize),
    AspisE2E.ExactAlloc.Stage57ExactAllocRequirements.tryReserveExact T A v n →
    ∃ out, tryReserve A v n = ok (.Ok (), out)
  stage4_salts : ∃ v : alloc.vec.Vec (Array U8 32#usize),
    tryReserve alloc.alloc.Global (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize =
      ok (core.result.Result.Ok (), v)
  stage4_points : ∃ v : alloc.vec.Vec (aspis_core.r0.domain.Point ProverAspis.aspis_core.field.M31),
    tryReserve alloc.alloc.Global
      (alloc.vec.Vec.new (aspis_core.r0.domain.Point ProverAspis.aspis_core.field.M31)) 262144#usize =
      ok (core.result.Result.Ok (), v)
  stage4_levels : ∃ v : alloc.vec.Vec (alloc.vec.Vec ProverAspis.aspis_core.field.M31),
    tryReserve alloc.alloc.Global
      (alloc.vec.Vec.new (alloc.vec.Vec ProverAspis.aspis_core.field.M31)) 9#usize =
      ok (core.result.Result.Ok (), v)
  stage4_level_m31 : ∀ d : Nat, d < 9 → ∀ n : Usize, n.val = 2 ^ (18 - d) →
    ∃ v : alloc.vec.Vec ProverAspis.aspis_core.field.M31,
      tryReserve alloc.alloc.Global (alloc.vec.Vec.new ProverAspis.aspis_core.field.M31) n =
        ok (core.result.Result.Ok (), v)
  stage8 : ∀ (T A : Type) (v : alloc.vec.Vec T) (n : Usize),
    AspisE2E.ExactAlloc.Stage8ExactAllocRequirements.tryReserveExact T A v n →
    ∃ out, tryReserve A v n = ok (core.result.Result.Ok (), out)

/-- Exact equivalence between `HonestProverAllocSucceeds` and `HonestProverAllocSucceedsParam`
instantiated at the frozen external `@alloc.vec.Vec.try_reserve_exact`. -/
theorem honestProverAllocSucceeds_iff_param :
    HonestProverAllocSucceeds ↔
      HonestProverAllocSucceedsParam (fun {T} A v n => @alloc.vec.Vec.try_reserve_exact T A v n) := by
  constructor
  · intro h
    exact
      { reserve72 := h.reserve72
        stage57 := h.stage57.tryReserveExact
        stage4_salts := h.stage4.salts_reserve
        stage4_points := h.stage4.domain_points_reserve
        stage4_levels := h.stage4.domain_levels_reserve
        stage4_level_m31 := h.stage4.domain_level_m31_reserve
        stage8 := h.stage8.tryReserveExact }
  · intro h
    exact
      { reserve72 := h.reserve72
        stage57 := ⟨h.stage57, fun _ _ _ hFalse => False.elim hFalse⟩
        stage4 :=
          { salts_reserve := h.stage4_salts
            domain_points_reserve := h.stage4_points
            domain_levels_reserve := h.stage4_levels
            domain_level_m31_reserve := h.stage4_level_m31 }
        stage8 := ⟨h.stage8, fun _ _ _ hFalse => False.elim hFalse⟩ }

/-- Exact-size-only allocator model: succeeds preserving contents ONLY on the exact discrete
element counts requested by V3–V6 of the frozen `1b85fbcc301` client prover
(`{2, 4, 9, 27, 72} ∪ EncodeExactSize`, 21 discrete sizes in total), and fails with `.fail .panic`
on every other size (including unused in-range sizes `0, 3, 256, 512, 524,288` as well as oversized
requests `1,048,577`). -/
def exactOnlyTryReserveModel {T : Type} (_A : Type) (v : alloc.vec.Vec T) (n : Usize) :
    Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) :=
  if n = 2#usize ∨ n = 4#usize ∨ n = 9#usize ∨ n = 27#usize ∨ n = 72#usize ∨
      AspisE2E.ExactAlloc.EncodeExactSize n then
    ok (core.result.Result.Ok (), v)
  else
    .fail .panic

private theorem not_exactOnly_of_val {n : Usize}
    (h2 : n.val ≠ 2) (h4 : n.val ≠ 4) (h9 : n.val ≠ 9) (h27 : n.val ≠ 27) (h72 : n.val ≠ 72)
    (hPowK : ∀ k < 8, n.val ≠ 2 ^ k) (hPowD : ∀ d < 9, n.val ≠ 2 ^ (18 - d))
    (h1M : n.val ≠ 1048576) :
    ¬ (n = 2#usize ∨ n = 4#usize ∨ n = 9#usize ∨ n = 27#usize ∨ n = 72#usize ∨
        AspisE2E.ExactAlloc.EncodeExactSize n) := by
  intro h
  rcases h with rfl | rfl | rfl | rfl | rfl | (⟨k, hk, hEq⟩ | ⟨d, hd, hEq⟩) | rfl
  · exact h2 rfl
  · exact h4 rfl
  · exact h9 rfl
  · exact h27 rfl
  · exact h72 rfl
  · exact hPowK k hk hEq
  · exact hPowD d hd hEq
  · exact h1M (by decide)

/-- **Non-trivial exact-size joint consistency and strict-narrowing witness**:
`exactOnlyTryReserveModel` simultaneously:
1. satisfies `HonestProverAllocSucceedsParam` (all four V3–V6 fields);
2. satisfies `I2.StdVecTryReserveExactContents` (adopted 7 Dec 2026);
3. succeeds on concrete V3/V4/V5/V6 requests (`262,144 × 32 B` salts);
4. fails on unused in-range sizes (`0`, `3`, `256`, `512`, `524,288`) and oversized `1,048,577`;
5. **strictly refutes** the old interval-bounded `Stage57AllocationRequirements` (at `3` `QM31`)
   and `Stage8AllocationRequirements` (at `512` `WideExact`), proving that the narrowed
   `HonestProverAllocSucceeds` is strictly weaker than the prior interval premise. -/
theorem honestProverAllocSucceeds_joint_sat :
    HonestProverAllocSucceedsParam (@exactOnlyTryReserveModel) ∧
    I2.StdVecTryReserveExactContents (@exactOnlyTryReserveModel) ∧
    (∃ out, exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (core.result.Result.Ok (), out)) ∧
    exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new ProverAspis.aspis_core.field.QM31) 0#usize = .fail .panic ∧
    exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new ProverAspis.aspis_core.field.QM31) 3#usize = .fail .panic ∧
    exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new ProverAspis.aspis_core.field.M31) 256#usize = .fail .panic ∧
    exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new ProverAspis.aspis_core.field.wide_exact.WideExact) 512#usize = .fail .panic ∧
    exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new ProverAspis.aspis_core.field.QM31) 524288#usize = .fail .panic ∧
    exactOnlyTryReserveModel alloc.alloc.Global
      (alloc.vec.Vec.new ProverAspis.aspis_core.field.QM31) 1048577#usize = .fail .panic ∧
    ¬ (∀ (T A : Type) (v : alloc.vec.Vec T) (n : Usize),
        Stage57AllocationRequirements.tryReserveExact T A v n →
        ∃ out, exactOnlyTryReserveModel A v n = ok (.Ok (), out)) ∧
    ¬ (∀ (T A : Type) (v : alloc.vec.Vec T) (n : Usize),
        Stage8AllocationRequirements.tryReserveExact T A v n →
        ∃ out, exactOnlyTryReserveModel A v n = ok (.Ok (), out)) := by
  have hOk : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize),
      (n = 2#usize ∨ n = 4#usize ∨ n = 9#usize ∨ n = 27#usize ∨ n = 72#usize ∨
        AspisE2E.ExactAlloc.EncodeExactSize n) →
      exactOnlyTryReserveModel A v n = ok (core.result.Result.Ok (), v) := by
    intro T A v n hn
    unfold exactOnlyTryReserveModel
    rw [ite_eq_left hn]
  have hFail0 : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T),
      exactOnlyTryReserveModel A v 0#usize = .fail .panic := by
    intro T A v
    unfold exactOnlyTryReserveModel
    rw [ite_eq_right (not_exactOnly_of_val (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by interval_cases k <;> decide)
      (fun d hd => by interval_cases d <;> decide) (by decide))]
  have hFail3 : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T),
      exactOnlyTryReserveModel A v 3#usize = .fail .panic := by
    intro T A v
    unfold exactOnlyTryReserveModel
    rw [ite_eq_right (not_exactOnly_of_val (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by interval_cases k <;> decide)
      (fun d hd => by interval_cases d <;> decide) (by decide))]
  have hFail256 : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T),
      exactOnlyTryReserveModel A v 256#usize = .fail .panic := by
    intro T A v
    unfold exactOnlyTryReserveModel
    rw [ite_eq_right (not_exactOnly_of_val (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by interval_cases k <;> decide)
      (fun d hd => by interval_cases d <;> decide) (by decide))]
  have hFail512 : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T),
      exactOnlyTryReserveModel A v 512#usize = .fail .panic := by
    intro T A v
    unfold exactOnlyTryReserveModel
    rw [ite_eq_right (not_exactOnly_of_val (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by interval_cases k <;> decide)
      (fun d hd => by interval_cases d <;> decide) (by decide))]
  have hFail524288 : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T),
      exactOnlyTryReserveModel A v 524288#usize = .fail .panic := by
    intro T A v
    unfold exactOnlyTryReserveModel
    rw [ite_eq_right (not_exactOnly_of_val (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by interval_cases k <;> decide)
      (fun d hd => by interval_cases d <;> decide) (by decide))]
  have hFail1M1 : ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T),
      exactOnlyTryReserveModel A v 1048577#usize = .fail .panic := by
    intro T A v
    unfold exactOnlyTryReserveModel
    rw [ite_eq_right (not_exactOnly_of_val (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by interval_cases k <;> decide)
      (fun d hd => by interval_cases d <;> decide) (by decide))]
  have h262 : AspisE2E.ExactAlloc.EncodeExactSize 262144#usize :=
    Or.inl (Or.inr ⟨0, by omega, by decide⟩)
  refine ⟨?_, ?_, ?_, hFail0 _ _, hFail3 _ _, hFail256 _ _, hFail512 _ _, hFail524288 _ _, hFail1M1 _ _, ?_, ?_⟩
  · refine
      { reserve72 := fun v _ => ⟨v, hOk alloc.alloc.Global v 72#usize (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
        stage57 := fun T A v n hReq => by
          rcases hReq with ⟨_, hCases⟩
          have hn : n = 2#usize ∨ n = 4#usize ∨ n = 9#usize ∨ n = 27#usize ∨ n = 72#usize ∨
              AspisE2E.ExactAlloc.EncodeExactSize n := by
            rcases hCases with
              ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ |
              ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hEnc⟩ | ⟨_, _, hEnc⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h262))))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEnc))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEnc))))
          exact ⟨v, hOk A v n hn⟩
        stage4_salts := ⟨_, hOk _ _ 262144#usize (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h262)))))⟩
        stage4_points := ⟨_, hOk _ _ 262144#usize (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h262)))))⟩
        stage4_levels := ⟨_, hOk _ _ 9#usize (Or.inr (Or.inr (Or.inl rfl)))⟩
        stage4_level_m31 := fun d hd n hn =>
          ⟨_, hOk _ _ n (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨d, hd, hn⟩)))))))⟩
        stage8 := fun T A v n hReq => by
          rcases hReq with ⟨_, ⟨_, _, hEv⟩ | ⟨_, _, rfl⟩⟩
          · exact ⟨v, hOk A v n (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))⟩
          · exact ⟨v, hOk A v 262144#usize (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h262)))))⟩ }
  · intro T A v v' n r hEq
    unfold exactOnlyTryReserveModel at hEq
    by_cases hn : n = 2#usize ∨ n = 4#usize ∨ n = 9#usize ∨ n = 27#usize ∨ n = 72#usize ∨
        AspisE2E.ExactAlloc.EncodeExactSize n
    · rw [ite_eq_left hn] at hEq
      exact (Prod.mk.inj (Result.ok_injective hEq)).2.symm ▸ rfl
    · rw [ite_eq_right hn] at hEq
      have hm := congrArg Result.match hEq
      simp at hm
  · exact ⟨_, hOk _ _ 262144#usize (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h262)))))⟩
  · intro hOld57
    have hReq : Stage57AllocationRequirements.tryReserveExact ProverAspis.aspis_core.field.QM31
        alloc.alloc.Global (alloc.vec.Vec.new ProverAspis.aspis_core.field.QM31) 3#usize :=
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, HEq.rfl, by decide⟩))))))⟩
    obtain ⟨_, hEq⟩ := hOld57 _ _ _ _ hReq
    rw [hFail3] at hEq
    have hm := congrArg Result.match hEq
    simp at hm
  · intro hOld8
    have hReq : Stage8AllocationRequirements.tryReserveExact
        ProverAspis.aspis_core.field.wide_exact.WideExact alloc.alloc.Global
        (alloc.vec.Vec.new ProverAspis.aspis_core.field.wide_exact.WideExact) 512#usize :=
      ⟨rfl, Or.inl ⟨rfl, HEq.rfl, by decide⟩⟩
    obtain ⟨_, hEq⟩ := hOld8 _ _ _ _ hReq
    rw [hFail512] at hEq
    have hm := congrArg Result.match hEq
    simp at hm

/-- **Refutation of `HonestProverAllocSucceeds` (non-vacuity of the explicit premise)**:
a panicking allocator satisfies adopted `I2.StdVecTryReserveExactContents` while refuting
`HonestProverAllocSucceedsParam`; likewise, given any `err : TryReserveError`, an OOM allocator
returning `ok (.Err err, v)` satisfies `I2.StdVecTryReserveExactContents` while refuting
`HonestProverAllocSucceedsParam`. -/
theorem honestProverAllocSucceeds_refutable :
    (I2.StdVecTryReserveExactContents (fun {_T} _ _ _ => .fail .panic) ∧
      ¬ HonestProverAllocSucceedsParam (fun {_T} _ _ _ => .fail .panic)) ∧
    (∀ err : alloc.collections.TryReserveError,
      I2.StdVecTryReserveExactContents (fun {_T} _ v _ => ok (.Err err, v)) ∧
      ¬ HonestProverAllocSucceedsParam (fun {_T} _ v _ => ok (.Err err, v))) := by
  constructor
  · constructor
    · intro _ _ _ _ _ _ h
      have hm := congrArg Result.match h
      simp at hm
    · intro h
      obtain ⟨_, hEq⟩ := h.stage4_salts
      have hm := congrArg Result.match hEq
      simp at hm
  · intro err
    constructor
    · intro _ _ _ _ _ _ hEq
      exact (Prod.mk.inj (Result.ok_injective hEq)).2.symm ▸ rfl
    · intro h
      obtain ⟨_, hEq⟩ := h.stage4_salts
      have hRes := (Prod.mk.inj (Result.ok_injective hEq)).1
      cases hRes

/-- Generic per-call step contract for an honest wallet (`Fwallet` under `HonestProverAllocSucceeds`). -/
def HonestWalletStepContract {S UA : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (seen : S → Finset State) (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (Fwal : ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S)) : Prop :=
  ∀ (idx : Nat) (r : ManySpend.Request),
    Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r →
    ∀ (H : Bytes → State) (pc : PC50) (s : S) (stM : NonceStore),
      BatchFresh (seen s ∪ pairStoreSeen stM) pc →
      BatchNonZeroTape0 pc →
      let rows := compiledRows schedule
      let j := Multi.lookup rows fallback r.publicInput
      let c := schedule[j.val]'j.isLt
      let rC := min (rngCap idx) (aCap A)
      let sC := storeCapFrom ioOk ioNext 8 (availState s)
      let resP := Fwal r H pc (idx, s)
      let resM := FmodelAllSlots rows fallback entry
        (payloadSerializer compactProofVecOfPublication) r H pc stM
      let visCore := truncateReply (min rC sC) resM.1
      resP.1 = (match visCore with | none => none | some w => walletPostReply c.payment c.compiled w H) ∧
      resP.2.1 = idx + 1 ∧
      availState resP.2.2 = nextAvailState ioNext rC sC resM.1 (availState s) ∧
      seen resP.2.2 ⊆ seen s ∪ batchNonces pc ∧
      pairStoreSeen resM.2 ⊆ pairStoreSeen stM ∪ batchNonces pc

/-- Unconditional nonce-store provenance for the pure model `FmodelAllSlots` (ZERO allocation
premises; proved directly from `ManySpend.NativeProvenance.guarded_entry`). -/
theorem pairStoreSeen_FmodelAllSlots_subset
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (r : ManySpend.Request) (H : Bytes → State) (pc : PC50) (stM : NonceStore) :
    pairStoreSeen (FmodelAllSlots (compiledRows schedule) fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM).2 ⊆
      pairStoreSeen stM ∪ batchNonces pc := by
  intro x hx
  unfold pairStoreSeen at hx ⊢
  have hxMap := List.mem_toFinset.mp hx
  obtain ⟨e, heList, hxEq⟩ := List.mem_map.mp hxMap
  dsimp only [FmodelAllSlots] at heList
  rcases ManySpend.NativeProvenance.guarded_entry _ pc stM H e heList with hOld | hSel
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, hOld, hxEq⟩))
  · refine Finset.mem_union_right _ ?_
    obtain ⟨a, haEq⟩ := hSel
    unfold batchNonces
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
    rw [← hxEq]
    simp only [publicCoins, coinsOf50]
    have hFin : (⟨a.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [hFin]
    exact haEq

/-! ## 2b. Unconditional & Single-Row Discharges for Five Redundant Prover Binders (`AUDIT-B14.md`) -/

/-- `StdTryFromSliceArrayRow` (former `htry_arr`) is unconditionally provable from `Aeneas.Std`. -/
theorem stdTryFromSliceArrayRow_of_aeneas : StdTryFromSliceArrayRow := by
  intro T n s a h
  unfold core.array.TryFromSharedArraySlice.try_from at h
  split at h
  · cases Result.ok_injective h
    exact Array.from_val _ _
  · cases Result.ok_injective h

/-- `StdVecIntoIterU16` (former `intoIter`) is unconditionally provable from `Aeneas.Std`. -/
theorem stdVecIntoIterU16_of_aeneas : StdVecIntoIterU16 := by
  refine ⟨fun it => it.val, ?_, ?_⟩
  · intro v
    exact ⟨v, rfl, rfl⟩
  · intro it
    dsimp only
    cases hit : it.val with
    | nil =>
      refine ⟨it, ?_⟩
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all
    | cons x rest =>
      have hlen : rest.length ≤ Usize.max := by
        have hb := alloc.vec.Vec.property it
        rw [hit] at hb
        simp only [List.length_cons] at hb
        omega
      let it' : alloc.vec.into_iter.IntoIter U16 := alloc.vec.Vec.from rest hlen
      refine ⟨it', ?_, by simp [it']⟩
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all [it']

private theorem nat_eq_sum_testBit_b6 (k x : Nat) (hx : x < 2 ^ k) :
    (∑ i : Fin k, if x.testBit i.val then 2 ^ i.val else 0) = x := by
  induction k generalizing x with
  | zero => simp; omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ]
    have hshift : ∀ i : Fin m,
        (if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      intro i
      rw [Nat.testBit_succ, Nat.pow_succ]
      split_ifs <;> ring
    have hsum : (∑ i : Fin m, if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (∑ i : Fin m, if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hshift i
    rw [hsum, ih (x / 2) (by rw [Nat.pow_succ] at hx; omega)]
    by_cases hmod : x % 2 = 1
    · have htb : x.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
      simp [htb]; omega
    · have htb : x.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
      simp [htb]; omega

private theorem reverseWord32_testBit_b6 (x : U32) (b : Fin 32) :
    (reverseWord32 x).val.testBit b.val = x.val.testBit (31 - b.val) := by
  change x.bv.reverse.toNat.testBit b.val = x.bv.toNat.testBit (31 - b.val)
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [b.isLt]

/-- Derives `StdU32ReverseBitsRow` (former `hrev`) from the single owner-adopted row
`PTOP.R2L.C.StdU32ReverseBits`. -/
theorem hrev_of_revBits_b6 (revBits : PTOP.R2L.C.StdU32ReverseBits) :
    StdU32ReverseBitsRow :=
  fun x => ⟨reverseWord32 x, revBits x, reverseWord32_testBit_b6 x⟩

/-- Derives `PTOP.QuickPin3.StdU32ReverseBits` (former `hRevSpec`) from the single owner-adopted row
`PTOP.R2L.C.StdU32ReverseBits`. -/
theorem hRevSpec_of_revBits_b6 (revBits : PTOP.R2L.C.StdU32ReverseBits) :
    PTOP.QuickPin3.StdU32ReverseBits := by
  intro x
  refine ⟨reverseWord32 x, revBits x, ?_⟩
  have hlt : (reverseWord32 x).val < 2 ^ 32 := x.bv.reverse.isLt
  rw [← nat_eq_sum_testBit_b6 32 (reverseWord32 x).val hlt]
  unfold PTOP.QuickPin3.rev32
  let e : _root_.Equiv (Fin 32) (Fin 32) :=
    { toFun := fun i => ⟨31 - i.val, by omega⟩
      invFun := fun i => ⟨31 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  dsimp only [e, _root_.Equiv.coe_fn_mk]
  rw [reverseWord32_testBit_b6 x i]
  have hi : 31 - (31 - i.val) = i.val := by omega
  rw [hi]

/-- Derives `GuardLibraryRows2` (former `guard2`) from `platformWord_holds`, `contents_exact`,
`sortAdopted`, `dedupAdopted`, and `revBits`. -/
theorem mkGuardLibraryRows2_b6
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits) :
    GuardLibraryRows2 where
  platform := platformWord_holds
  tryReserveContents := contents_exact
  sortRow := sortAdopted
  dedupRow := dedupAdopted
  revBits := revBits

/-- Step contract for the unmodified emitted Rust client wallet `Fwallet` and `rngCapOf5`
under the single explicit named premise `hAlloc : HonestProverAllocSucceeds` (not adopted,
owner 19 Dec 2026). Five redundant prover binders (`intoIter`, `htry_arr`, `guard2`, `hrev`,
`hRevSpec`) remain discharged from `Aeneas.Std` and the single adopted row
`revBits : PTOP.R2L.C.StdU32ReverseBits`. -/
theorem honestWalletStepContract_of_allocSucceeds {S UA : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc : HonestProverAllocSucceeds)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = fullAttemptAvail5 k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool) :
    HonestWalletStepContract schedule fallback entry seen availState ioOk ioNext
      fullAttemptAvail5 (rngCapOf5 avail)
      (Fwallet schedule fallback stStore avail failure dupAbort) := by
  intro idx r hallow H pc s stM hfresh hnz
  exact AspisE2E.ExactAlloc.Fwallet_fresh_nz_step_exact schedule fallback entry distinct stStore seen availState ioOk ioNext wc
    contents_exact hAlloc.reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
    stdVecIntoIterU16_of_aeneas zRow (hrev_of_revBits_b6 revBits) stdTryFromSliceArrayRow_of_aeneas
    (mkGuardLibraryRows2_b6 contents_exact sortAdopted dedupAdopted revBits)
    (hRevSpec_of_revBits_b6 revBits) wrap32 wrap64 row32 row64 hasref32
    hAlloc.stage57 hAlloc.stage4 hAlloc.stage8
    fullAttemptAvail5 hA haw hae returned htg hg4 side
    (rngCapOf5 avail) avail (havBelow_rngCapOf5 avail) (havFail_rngCapOf5 avail) failure dupAbort
    idx r hallow H pc s stM hfresh hnz

/-! ## 4. Abort-Capable + Capped `toOwnDriver6` F1↔F2 Sync (Zero Allocation Premises) -/

private theorem fnGame_scriptBindDriver_sublist6 {Secrets Store Seed Coins W α : Type}
    (publicOf : Secrets → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : Draw Secrets Bytes State Seed) :
    ∀ (p : AspisE2E.F2Morning.Driver.Script Bytes State α)
      (k : α → OwnDriver W EntryContext Unit) (st : Store) (i j o : Nat),
      (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
        ((k (eval d.oracle (toV8Prog (p.sha realKDF))).2).project realKDF) () st i j o).run d.oracle).2).Sublist
      (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
        ((UnifiedAdversary4.scriptBindDriver p k).project realKDF) () st i j o).run d.oracle).2)
  | .done r, _, _, _, _, _ => List.Sublist.refl _
  | .ask qry f, k, st, i, j, o => by
      simp only [UnifiedAdversary4.scriptBindDriver, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
        HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
        AspisE2E.F2Morning.Driver.Script.sha, toV8Prog, eval]
      exact List.Sublist.cons _ (fnGame_scriptBindDriver_sublist6 publicOf allowed allowedDec realCoins F
        pubOf verdict own d (f (d.oracle qry)) k st i j o)
  | .derive pt f, k, st, i, j, o =>
      fnGame_scriptBindDriver_sublist6 publicOf allowed allowedDec realCoins F pubOf verdict own d
        (f (realKDF pt)) k st i j o

private theorem fnGame_progBindDriver_sublist6 {Secrets Store Seed Coins W α : Type}
    (publicOf : Secrets → Unit → ManySpend.Request → AspisRR.Public)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store → Reply WireI × Store)
    (pubOf : EntryContext → WireI)
    (verdict : (Bytes → State) → EntryContext → Bool)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d : Draw Secrets Bytes State Seed) :
    ∀ (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
      (k : α → OwnDriver W EntryContext Unit) (st : Store) (i j o : Nat),
      (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
        ((k (eval d.oracle p).2).project realKDF) () st i j o).run d.oracle).2).Sublist
      (visible ((fnGame publicOf allowed allowedDec realCoins F (fun _ _ => ()) pubOf verdict own d
        ((UnifiedAdversary4.progBindDriver p k).project realKDF) () st i j o).run d.oracle).2)
  | .done r, _, _, _, _, _ => List.Sublist.refl _
  | .ask qry f, k, st, i, j, o => by
      simp only [UnifiedAdversary4.progBindDriver, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
        HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry, eval]
      exact List.Sublist.cons _ (fnGame_progBindDriver_sublist6 publicOf allowed allowedDec realCoins F
        pubOf verdict own d (f (d.oracle qry)) k st i j o)

private theorem fnGame_lift_visible_sublist6 {Store : Type}
    (origin : HonestCall.Origin) (p : HonestCall.Program Bytes State (Reply WireI))
    (H : Bytes → State)
    (cont : Reply WireI → HonestCall.Trace AspisRR.Public ManySpend.Request WireI Bytes State Unit (Bool × Store)) :
    (visible ((cont (eval H (toV8Prog p)).2).run H).2).Sublist
    (visible (((HonestCall.lift origin p).bind cont).run H).2) := by
  induction p with
  | done r => exact List.Sublist.refl _
  | ask qry f ih =>
    have hRec := ih (H qry)
    change (visible ((cont (eval H (toV8Prog (f (H qry)))).2).run H).2).Sublist
      (visible (HonestCall.Entry.read origin qry (H qry) ::
        (((HonestCall.lift origin (f (H qry))).bind cont).run H).2))
    unfold visible
    rw [List.filterMap_cons]
    cases HonestCall.visibleEntry (HonestCall.Entry.read origin qry (H qry)) with
    | none => exact hRec
    | some _ => exact List.Sublist.cons _ hRec

/-- Per-call exact sync between `honestWalletModelProg` and ANY honest wallet satisfying
`HonestWalletStepContract` (ZERO allocation premises!). -/
theorem honestWalletModelProg_sync_stepContract {S UA : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (seen : S → Finset State) (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (Fwal : ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S))
    (hStepC : HonestWalletStepContract schedule (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) seen availState ioOk ioNext A rngCap Fwal)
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
    let resWal := Fwal r H pc (idx, s)
    resProg.1 = resWal.1 ∧
    resProg.2.1 = resWal.2.1 ∧
    resProg.2.2.2 = availState resWal.2.2 ∧
    seen resWal.2.2 ⊆ seen s ∪ batchNonces pc ∧
    pairStoreSeen resProg.2.2.1 ⊆ pairStoreSeen stM ∪ batchNonces pc := by
  intro pc resProg resWal
  have hStep := hStepC idx r hAllow H pc s stM hFresh hNz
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
  exact ⟨hStep.1.symm, hStep.2.1.symm, hStep.2.2.1.symm, hStep.2.2.2.1, hStep.2.2.2.2⟩

/-- Ordered receipt-list sync between `driver4` and `fnLog` on `toOwnDriver6` + `Fwal`
satisfying `HonestWalletStepContract` (ZERO allocation premises!). -/
theorem driver6_sync_sublist_of_fresh_nz {S UA W : Type}
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (padding : EntryContext)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (seen : S → Finset State) (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (Fwal : ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S))
    (hStepC : HonestWalletStepContract schedule (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) seen availState ioOk ioNext A rngCap Fwal)
    (side : Multi.ScheduleSide (compiledRows schedule) (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (base program : Fin b.calls → State)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((toOwnDriver6 dc lc padding fullAdv).project realKDF))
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
    let frames := (eval H (UnifiedAdversary4.driver4 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc own otherProgId (availState s0) b.submissions fullAdv)).2
    let f2Log := fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) ()
      ((toOwnDriver6 dc lc padding fullAdv).project realKDF) d
    (f1ReceiptVerdicts dc lc d0 padding otherProgId H frames).Sublist (visible f2Log) := by
  intro rows fb en serialize RP K d frames f2Log
  have hHoracle : d.oracle = H := rfl
  have hSegSync : ∀ (a : UnifiedAdversary4 W) (callIdx idx ownIdx j : Nat) (s : S) (stM : NonceStore)
      (q k n : Nat),
      callIdx + n ≤ b.calls →
      (∀ t : Fin b.calls, callIdx ≤ t.val →
        BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t))) →
      OwnCampBounded own q k n ((toOwnDriver6 dc lc padding a).project realKDF) →
      match (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
          a callIdx idx ownIdx stM (availState s)).2 with
      | none => True
      | some (sc, cont, ci', i', oi', sm', u') =>
        ∃ (s' : S) (qRem k' nRem : Nat),
          k = k' + 1 ∧
          ci' + nRem ≤ b.calls ∧
          u' = availState s' ∧
          (∀ t : Fin b.calls, ci' ≤ t.val →
            BatchFresh (seen s' ∪ pairStoreSeen sm') (setNonces (rc t) (K t))) ∧
          OwnCampBounded own qRem k' nRem
            ((toOwnDriver6 dc lc padding (cont sc (sc.run dc lc H))).project realKDF) ∧
          (HonestCall.Seen.verdict (pubOfIdx d0 (callReceiptContext dc lc padding sc (sc.run dc lc H)))
            (rustVerdict H (callReceiptContext dc lc padding sc (sc.run dc lc H))) ::
           visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
             (fun sd : MultiTable.Seed rows => sd.realCoins)
             Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
             ((toOwnDriver6 dc lc padding (cont sc (sc.run dc lc H))).project realKDF)
             () (i', s') ci' (j + 1) oi').run H).2).Sublist
          (visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            ((toOwnDriver6 dc lc padding a).project realKDF) () (idx, s) callIdx j ownIdx).run H).2) := by
    intro a
    induction a with
    | stop _ => intro _ _ _ _ _ _ _ _ _ _ _ _; trivial
    | ask qry cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
        have hRec := ih (H qry) callIdx idx ownIdx j s stM q' k n hcn hFr (hB (H qry))
        dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
        cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
            (cont (H qry)) callIdx idx ownIdx stM (availState s)).2 with
        | none => trivial
        | some tup =>
          rw [hSeg] at hRec
          rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
          obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
          refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
          simp only [toOwnDriver6, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame,
            HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
          exact List.Sublist.cons _ hSub
    | derive pt cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      exact ih (realKDF pt) callIdx idx ownIdx j s stM q k n hcn hFr hB
    | prove x w cont ih =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      rcases hB with ⟨q1, q2, _, _, hNextB⟩
      have hRec := ih (eval H (toV8Prog (own ownIdx () x w))).2 callIdx idx (ownIdx + 1) j s stM q2 k n
        hcn hFr (hNextB _)
      dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
      cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
          (cont (eval H (toV8Prog (own ownIdx () x w))).2) callIdx idx (ownIdx + 1) stM (availState s)).2 with
      | none => trivial
      | some tup =>
        rw [hSeg] at hRec
        rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
        obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
        refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
        simp only [toOwnDriver6, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame]
        apply List.Sublist.trans _ (fnGame_lift_visible_sublist6 _ _ H _)
        simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry]
        exact List.Sublist.cons _ hSub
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
          have hSync := honestWalletModelProg_sync_stepContract schedule hnonempty
            seen availState ioOk ioNext A rngCap Fwal hStepC
            base program seeds rc H callIdx hlt idx s stM req hAllow
            (hFr ⟨callIdx, hlt⟩ (le_refl _)) (hNz ⟨callIdx, hlt⟩)
          let cRes := (eval H (honestWalletModelProg schedule hnonempty rngCap (aCap A) ioOk ioNext
            base program seeds rc callIdx idx stM (availState s) req)).2
          let wRes := Fwal req H (setNonces (rc ⟨callIdx, hlt⟩) (K ⟨callIdx, hlt⟩)) (idx, s)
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
              exact hFresh.2 t ⟨callIdx, hlt⟩ a b8 (fun h => hTNe (congrArg Prod.fst h)) hbEq.symm
          have hRec := ih (if del then some cRes.1 else none)
            (callIdx + 1) wRes.2.1 ownIdx j wRes.2.2 cRes.2.2.1 q k n' (by omega) hFrNext (hB _)
          dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
          rw [← hSync.2.1, ← hSync.2.2.1] at hRec
          cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
              (cont (if del then some cRes.1 else none))
              (callIdx + 1) cRes.2.1 ownIdx cRes.2.2.1 cRes.2.2.2).2 with
          | none => trivial
          | some tup =>
            rw [hSeg] at hRec
            rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
            obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
            refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
            simp only [toOwnDriver6, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, hDec, ↓reduceIte,
              hHoracle, hCoinEq]
            have hEq1 : cRes.1 = wRes.1 := hSync.1
            have hEq2 : cRes.2.1 = wRes.2.1 := hSync.2.1
            rw [hEq1, hEq2] at hSub
            change List.Sublist _ (visible (HonestCall.Entry.event (.request callIdx req _) ::
              HonestCall.Entry.event (.checked callIdx _ true) ::
              HonestCall.Entry.event (.replyReturned callIdx wRes.1 del) :: _))
            cases del with
            | false =>
              simp only [visible, List.filterMap_cons, visibleEntry, Bool.false_eq_true, ↓reduceIte]
              exact List.Sublist.cons _ hSub
            | true =>
              simp only [visible, List.filterMap_cons, visibleEntry, ↓reduceIte]
              exact List.Sublist.cons _ (List.Sublist.cons _ hSub)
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
          dsimp only [UnifiedAdversary4.stepSeg4] at hRec ⊢
          rw [hProgDis]
          cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
              (cont (if del then some none else none))
              (callIdx + 1) idx ownIdx stM (availState s)).2 with
          | none => trivial
          | some tup =>
            rw [hSeg] at hRec
            rcases tup with ⟨sc, cont', ci', i', oi', sm', u'⟩
            obtain ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', hSub⟩ := hRec
            refine ⟨s', qRem, k', nRem, hk, hcn', hu', hFr', hNB', ?_⟩
            simp only [toOwnDriver6, AspisE2E.F2Morning.Driver.OwnDriver.project, fnGame, hDec,
              Bool.false_eq_true, ↓reduceIte]
            cases del with
            | false =>
              simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry,
                Bool.false_eq_true, ↓reduceIte]
              exact List.Sublist.cons _ hSub
            | true =>
              simp only [HonestCall.Trace.run, visible, List.filterMap_cons, visibleEntry, ↓reduceIte]
              exact List.Sublist.cons _ (List.Sublist.cons _ hSub)
    | submitPool p cont =>
      intro callIdx idx ownIdx j s stM q k n hcn hFr hB
      dsimp only [UnifiedAdversary4.stepSeg4, toOwnDriver6] at hB ⊢
      obtain ⟨_, hAfterP⟩ := ownCampBounded_scriptBindDriver6 own H p _ q k n hB
      let sc := (eval H (toV8Prog (p.sha realKDF))).2
      obtain ⟨_, hAfterC⟩ := ownCampBounded_progBindDriver6 own H (cappedCanonicalProgram dc lc sc) _ _ k n hAfterP
      have hCapEq := cappedCanonicalProgram_eval_eq dc lc H sc
      rw [hCapEq] at hAfterC
      cases k with
      | zero => exact False.elim hAfterC
      | succ k' =>
        rcases hAfterC with ⟨_, q2, _, _, hAfterSub⟩
        have hSpec := (ShaCall.canonicalProgram_spec dc lc H sc).1
        have hSub0 := hAfterSub (rustVerdict H (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
        rw [hSpec] at hSub0
        refine ⟨s, q2, k', n, rfl, hcn, rfl, hFr, hSub0, ?_⟩
        have hSub1 := fnGame_scriptBindDriver_sublist6 RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins) Fwal (pubOfIdx d0) rustVerdict own d p
          (fun sc' => UnifiedAdversary4.progBindDriver (cappedCanonicalProgram dc lc sc') fun ans' =>
            OwnDriver.submit (.done (callReceiptContext dc lc padding sc' ans'))
              (fun _ => toOwnDriver6 dc lc padding (cont sc' ans')))
          (idx, s) callIdx j ownIdx
        have hSub2 := fnGame_progBindDriver_sublist6 RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun sd : MultiTable.Seed rows => sd.realCoins) Fwal (pubOfIdx d0) rustVerdict own d
          (cappedCanonicalProgram dc lc sc)
          (fun ans' => OwnDriver.submit (.done (callReceiptContext dc lc padding sc ans'))
            (fun _ => toOwnDriver6 dc lc padding (cont sc ans')))
          (idx, s) callIdx j ownIdx
        have hSub12 := hSub2.trans hSub1
        rw [hHoracle, hCapEq] at hSub12
        have hBase :
            (HonestCall.Seen.verdict (pubOfIdx d0 (callReceiptContext dc lc padding sc (sc.run dc lc H)))
              (rustVerdict H (callReceiptContext dc lc padding sc (sc.run dc lc H))) ::
             visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
               (fun sd : MultiTable.Seed rows => sd.realCoins) Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
               ((toOwnDriver6 dc lc padding (cont sc (sc.run dc lc H))).project realKDF)
               () (idx, s) callIdx (j + 1) ownIdx).run H).2) =
            visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
              (fun sd : MultiTable.Seed rows => sd.realCoins) Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
              ((OwnDriver.submit (.done (callReceiptContext dc lc padding sc (eval H (sc.canonicalProgram dc lc)).2))
                (fun _ => toOwnDriver6 dc lc padding (cont sc (eval H (sc.canonicalProgram dc lc)).2))).project realKDF)
              () (idx, s) callIdx j ownIdx).run H).2 := by
          rw [hSpec]; rfl
        rw [hBase]
        exact hSub12
  -- Step 2: Induct over `rem` rounds of `canonicalShaCampaign` to lift to `List.Sublist`.
  have hRounds : ∀ (rem : Nat) (prior : List ((c : ShaCall Unit) × c.Answer)) (hist : ShaHistory)
      (target : Option (UnifiedAdversary4 W × Nat × Nat × Nat × NonceStore × UA)),
      PrefixAligned6 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
        own otherProgId H fullAdv (availState s0) prior hist target →
      ∀ (j : Nat) (s : S) (q k n : Nat),
      (match target with
       | none => True
       | some (a, callIdx, idx, ownIdx, stM, u) =>
         u = availState s ∧
         callIdx + n ≤ b.calls ∧
         (∀ t : Fin b.calls, callIdx ≤ t.val →
           BatchFresh (seen s ∪ pairStoreSeen stM) (setNonces (rc t) (K t))) ∧
         OwnCampBounded own q k n ((toOwnDriver6 dc lc padding a).project realKDF)) →
      let fs := (eval H (canonicalShaCampaign dc lc
        (UnifiedAdversary4.select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own otherProgId (availState s0) fullAdv)
        UnifiedAdversary4.step4 rem prior hist)).2
      match target with
      | none => f1ReceiptVerdicts dc lc d0 padding otherProgId H fs = []
      | some (a, callIdx, idx, ownIdx, _, _) =>
        (f1ReceiptVerdicts dc lc d0 padding otherProgId H fs).Sublist
          (visible ((fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own d
            ((toOwnDriver6 dc lc padding a).project realKDF) () (idx, s) callIdx j ownIdx).run H).2) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ target _ _ _ _ _ _ _
      cases target with
      | none => rfl
      | some _ =>
        change ([] : List _).Sublist _
        exact List.nil_sublist _
    | succ rem' ih =>
      intro prior hist target hAlign j s q k n hInv
      dsimp only
      rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
      simp only [eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]
      cases target with
      | none =>
        have hSel0 : eval H (UnifiedAdversary4.select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
              own otherProgId (availState s0) fullAdv prior hist) = ([], idleNoopCall otherProgId) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        rw [hSel0]
        dsimp only [f1ReceiptVerdicts]
        rw [List.filter_cons]
        have hDecFalse : decide (idleNoopCall otherProgId ≠ idleNoopCall otherProgId) = false :=
          decide_eq_false (not_not.mpr rfl)
        rw [hDecFalse]
        have hAlignNext : PrefixAligned6 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
            base program seeds rc own otherProgId H fullAdv (availState s0)
            (UnifiedAdversary4.step4 prior (idleNoopCall otherProgId)
              (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
            (hist ++ []) none := by
          refine ⟨by simpa using hAlign.1, fun hist' hC' hSub extra => ?_⟩
          have := hAlign.2 hist' hC' (by simpa using hSub)
            (⟨idleNoopCall otherProgId,
              (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
          simpa [UnifiedAdversary4.step4, List.append_assoc] using this
        exact ih _ _ none hAlignNext j s q k n trivial
      | some tup =>
        rcases tup with ⟨a, callIdx, idx, ownIdx, stM, u⟩
        have hSel0 : eval H (UnifiedAdversary4.select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
              own otherProgId (availState s0) fullAdv prior hist) =
            eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM u) := by
          have h0 := hAlign.2 hist hAlign.1 (fun _ h => h) []
          rw [List.append_nil] at h0
          exact h0
        rw [hSel0]
        obtain ⟨huEq, hcn, hFr, hB⟩ := hInv
        subst huEq
        have hRep := replayToNextPoolCall4_cached_prefix6 schedule hnonempty rngCap (aCap A) ioOk ioNext
          base program seeds rc own otherProgId H hist hAlign.1 a callIdx idx ownIdx stM (availState s) []
        have hSync := hSegSync a callIdx idx ownIdx j s stM q k n hcn hFr hB
        dsimp only at hRep hSync ⊢
        cases hSeg : (UnifiedAdversary4.stepSeg4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc own H
            a callIdx idx ownIdx stM (availState s)).2 with
        | none =>
          rw [hSeg] at hRep
          have hCallEq : (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).2 =
              idleNoopCall otherProgId := hRep.2.2
          rw [hCallEq]
          have hConsNew : ∀ p ∈ hist ++ (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A)
                ioOk ioNext base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1,
                p.2 = H p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hAlign.1 p h1
            · exact eval_consistent6 H _ p h2
          have hAlignNext : PrefixAligned6 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H fullAdv (availState s0)
              (UnifiedAdversary4.step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2)
              (hist ++ (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1)
              none := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨idleNoopCall otherProgId,
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            rw [show UnifiedAdversary4.step4 prior (idleNoopCall otherProgId)
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨idleNoopCall otherProgId,
                  (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra) by
              simp [UnifiedAdversary4.step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix6 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM (availState s)
              (⟨idleNoopCall otherProgId,
                (eval H ((idleNoopCall otherProgId).canonicalProgram dc lc)).2⟩ :: extra)
            dsimp only at h2
            rw [hSeg] at h2
            exact h2 (fun qa hqa => by
              rcases hRep.2.1 qa hqa with hm | hr
              · exact hSub qa (List.mem_append_left _ hm)
              · exact hSub qa (List.mem_append_right _ hr))
          have hTailNil := ih _ _ none hAlignNext j s 0 0 0 trivial
          have hDecFalse : decide (idleNoopCall otherProgId ≠ idleNoopCall otherProgId) = false :=
            decide_eq_false (not_not.mpr rfl)
          unfold f1ReceiptVerdicts
          rw [List.filter_cons, hDecFalse]
          change f1ReceiptVerdicts dc lc d0 padding otherProgId H _ |>.Sublist _
          rw [hTailNil]
          exact List.nil_sublist _
        | some nextTup =>
          rw [hSeg] at hRep hSync
          rcases nextTup with ⟨sc, cont, ci', i', oi', sm', u'⟩
          obtain ⟨s', qRem, k', nRem, _, hcn', hu', hFr', hNB', hSubVis⟩ := hSync
          have hCallEq : (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).2 = sc := hRep.2.2
          rw [hCallEq]
          have hAnsEq : (eval H (sc.canonicalProgram dc lc)).2 = sc.run dc lc H :=
            (ShaCall.canonicalProgram_spec dc lc H sc).1
          have hConsNew : ∀ p ∈ hist ++ (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A)
                ioOk ioNext base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1,
                p.2 = H p.1 := by
            intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hAlign.1 p h1
            · exact eval_consistent6 H _ p h2
          have hAlignNext : PrefixAligned6 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H fullAdv (availState s0)
              (UnifiedAdversary4.step4 prior sc (eval H (sc.canonicalProgram dc lc)).2)
              (hist ++ (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap (aCap A) ioOk ioNext
                base program seeds rc own otherProgId hist a [] callIdx idx ownIdx stM (availState s))).1)
              (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u')) := by
            refine ⟨hConsNew, fun hist' hC' hSub extra => ?_⟩
            have h1 := hAlign.2 hist' hC' (fun qa hqa => hSub qa (List.mem_append_left _ hqa))
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            rw [show UnifiedAdversary4.step4 prior sc (eval H (sc.canonicalProgram dc lc)).2 ++ extra =
                prior ++ (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra) by
              simp [UnifiedAdversary4.step4, List.append_assoc]]
            rw [h1]
            have h2 := replayToNextPoolCall4_cached_prefix6 schedule hnonempty rngCap (aCap A) ioOk ioNext
              base program seeds rc own otherProgId H hist' hC' a callIdx idx ownIdx stM (availState s)
              (⟨sc, (eval H (sc.canonicalProgram dc lc)).2⟩ :: extra)
            dsimp only at h2
            rw [hSeg] at h2
            exact h2 (fun qa hqa => by
              rcases hRep.2.1 qa hqa with hm | hr
              · exact hSub qa (List.mem_append_left _ hm)
              · exact hSub qa (List.mem_append_right _ hr))
          have hTailSub := ih _ _ (some (cont sc (eval H (sc.canonicalProgram dc lc)).2, ci', i', oi', sm', u'))
            hAlignNext (j + 1) s' qRem k' nRem ⟨hu', hcn', hFr', by rw [hAnsEq]; exact hNB'⟩
          rw [hAnsEq] at hTailSub
          unfold f1ReceiptVerdicts
          rw [List.filter_cons]
          by_cases hIdle : sc = idleNoopCall otherProgId
          · have hDecFalse : decide (sc ≠ idleNoopCall otherProgId) = false :=
              decide_eq_false (not_not.mpr hIdle)
            simp only [hDecFalse, Bool.false_eq_true, ↓reduceIte]
            rw [hAnsEq]
            exact hTailSub.trans ((List.Sublist.cons _ (List.Sublist.refl _)).trans hSubVis)
          · have hDecTrue : decide (sc ≠ idleNoopCall otherProgId) = true := decide_eq_true hIdle
            simp only [hDecTrue, ↓reduceIte, List.map_cons]
            rw [hAnsEq]
            exact (List.Sublist.cons_cons _ hTailSub).trans hSubVis
  -- Step 3: Specialize to `(0, s0)`.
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
  have hSub := hRounds b.submissions [] [] (some (fullAdv, 0, 0, 0, [], availState s0))
    (prefixAligned6_init dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
      own otherProgId H fullAdv (availState s0))
    0 s0 b.work b.submissions b.calls ⟨rfl, by omega, hInitFr, hC⟩
  dsimp only [f2Log, fnLog, fnExecution]
  rw [hHoracle]
  exact hSub

/-- End-to-end Pool theft transfer for `toOwnDriver6` and any honest wallet satisfying
`HonestWalletStepContract` (instantiated directly with `Fwallet` and `rngCapOf5` under
`HonestProverAllocSucceeds`). -/
theorem e2e_pool_honest_note_theft6_imp_contract {S UA W : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 : Input) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (pool : solana_pubkey.Pubkey)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (seen : S → Finset State) (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (Fwal : ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S))
    (hStepC : HonestWalletStepContract schedule (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) seen availState ioOk ioNext A rngCap Fwal)
    (side : Multi.ScheduleSide (compiledRows schedule) (fixedFallback schedule.length hnonempty)
      (fixedEntry schedule.length hnonempty) walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (dom : Finset Bytes) (b : HonestCall.Budget)
    (base program : Fin b.calls → State)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (fullAdv : UnifiedAdversary4 W)
    (hC : OwnInClass own b ((toOwnDriver6 dc lc padding fullAdv).project realKDF))
    (keys : List Key × List (Key × Key))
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
    let frames := (eval H (UnifiedAdversary4.driver4 dc lc schedule hnonempty rngCap (aCap A) ioOk ioNext
      base program seeds rc own otherProgId (availState s0) b.submissions fullAdv)).2
    let f2Log := fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
      (fun sd : MultiTable.Seed rows => sd.realCoins)
      Fwal (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) ()
      ((toOwnDriver6 dc lc padding fullAdv).project realKDF) d
    E2EPoolHonestNoteTheft5 keys (extractedPoolCalls pool (frames.map ShaFrame.visible)) f2Log →
      HonestNoteTheftContractFor wireIStatement keys f2Log := by
  intro rows fb en serialize RP K d frames f2Log hTheft
  have hSub := driver6_sync_sublist_of_fresh_nz dc lc d0 padding schedule hnonempty
    seen availState ioOk ioNext s0 A rngCap Fwal hStepC side initial simInitial cost charges exposed
    rest dom b base program own otherProgId fullAdv hC H seeds rc hFresh hNz
  exact receipt_sublist_suffices_for_theft_transfer dc lc D d0 padding ContractAny pool otherProgId
    metas clone
    (UnifiedAdversary4.select4 schedule hnonempty rngCap (aCap A) ioOk ioNext base program seeds rc
      own otherProgId (availState s0) fullAdv)
    UnifiedAdversary4.step4 b.submissions [] H keys f2Log hSub hTheft

#print axioms stdTryFromSliceArrayRow_of_aeneas
#print axioms stdVecIntoIterU16_of_aeneas
#print axioms hrev_of_revBits_b6
#print axioms hRevSpec_of_revBits_b6
#print axioms mkGuardLibraryRows2_b6
#print axioms cappedCanonicalProgram_progReadsBounded
#print axioms cappedCanonicalProgram_eval_eq
#print axioms driver4_sha_budget_le_of_toOwnDriver6
#print axioms honestProverAllocSucceeds_iff_param
#print axioms honestProverAllocSucceeds_joint_sat
#print axioms honestProverAllocSucceeds_refutable
#print axioms honestWalletStepContract_of_allocSucceeds
#print axioms e2e_pool_honest_note_theft6_imp_contract

end AspisE2E.TheoremB6AbortCapped
