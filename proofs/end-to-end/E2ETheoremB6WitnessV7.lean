import E2ETheoremB6
import E2ETheoremB5WitnessV6
import E2EPreGenesisWitnessV7

/-!
# Historical V7 example

The V7 history does not establish a committed withdrawal (audit B7).
The B6 application assumes `HonestProverAllocSucceeds`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB6WitnessV7

open AspisE2E.Adopted20261219
open AspisE2E.TheoremB6AbortCapped

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open ProverAspis PVQM31
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisRefine.BorrowFix12 (Lane12)
open AspisRefine.State.Log5 AspisRefine.State.MarkerFold33.PortS
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisR1 OraclePortStoredExperimentC4 SpendRelation AspisWideTower CompPoly
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.ForestBase (HasNonzeroByte)
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4
open AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.TheoremA
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toHonestProg toV8Prog callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB3.UnifiedAdversary (lookupShaHist)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.TheoremB6
open AspisE2E.TheoremB5.RealCompile
open AspisE2E.PoolExecWitness
open AspisE2E.TheoremA4WitnessV6
open AspisE2E.TheoremB5WitnessV6
open AspisE2E.PreGenesisWitnessV7
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (KDFRandomOracle realKDF)
open AspisE2E.F2Keyed
open AspisE2E.F2Fac (wordsOf typed erase mask)
open AspisE2E.F2Night (traceInputKey traceInputSalt)
open AspisE2E.F2Morning (traceMaskSalts PreparedWalletPlan)
open AspisE2E.F2Morning.Driver (OwnDriver)
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsHKDFKeyIndep epsSha256Prf idealKeyProduct pushLaw)
open AspisE2E.F2Average AspisE2E.F2Morning.Probe
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure PTOP.R2L.FixWrap
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.R2L.Inhab3 (StdRows3)
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P (PC50)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal
open AspisRRPage AspisRRFastDec AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Call AspisRRPageOut3Final7

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  compactProofVecOfPublication Finset.univ Fintype.card Finset.biUnion idxTableCarrier
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw
  realisticOwnQ7 realisticB6Work7 realisticB6T7 realisticB6QHkdf7

/-! ## 1. Symbolic `UnifiedAdversary4` Combinators (`uadvAskN`, `uadvDeriveN`, `witnessUadv7`) -/

/-- Symbolic `m`-query SHA-256 prefix on a `UnifiedAdversary4` (zero kernel evaluation of `m`). -/
def uadvAskN {W : Type} : Nat → UnifiedAdversary4 W → UnifiedAdversary4 W
  | 0, k => k
  | m + 1, k => .ask (attQuery7 m) (fun _ => uadvAskN m k)

/-- Symbolic `d`-query KDF-oracle prefix on a `UnifiedAdversary4` (zero kernel evaluation of `d`). -/
def uadvDeriveN {W : Type} : Nat → UnifiedAdversary4 W → UnifiedAdversary4 W
  | 0, k => k
  | d + 1, k => .derive attKdfPoint6 (fun _ => uadvDeriveN d k)

/-- Parametric realistic `UnifiedAdversary4` with free query counts `(ownQ, qa)` so that
no proof step can ever trigger kernel or interpreter reduction of `uadvAskN ownQ`. -/
def witnessUadv7Of (ownQ qa : Nat) (req0 : ManySpend.Request) (cWdr cRej : TerminalCall Unit) :
    UnifiedAdversary4 Unit :=
  .call req0 true (fun _ =>
    uadvAskN ownQ
      (uadvDeriveN qa
        (.submitPool (.done (.terminal cWdr)) (fun _ _ =>
          .submitPool (.done (.terminal cRej)) (fun _ _ => .stop true)))))

/-- **Realistic pre-genesis `UnifiedAdversary4` (`witnessUadv7`)**:
1. Executes 1 honest wallet call (`req0`, `realCompiledPayment` with col 8 length = `1,024`);
2. Issues `realisticOwnQ7 = honestCallShaCap = 28,424,750` distinct attacker SHA-256 queries
   **before** `cWdr`;
3. Issues `realisticB6QA7 = 16` attacker KDF-oracle queries **before** `cWdr`;
4. Submits withdrawal `cWdr` (`"ASQ8"`);
5. Submits rejected instruction `cRej` (`[0, 0, 0, 0]`) and stops. -/
def witnessUadv7 (req0 : ManySpend.Request) (cWdr cRej : TerminalCall Unit) : UnifiedAdversary4 Unit :=
  witnessUadv7Of realisticOwnQ7 realisticB6QA7 req0 cWdr cRej

/-! ## 2. Symbolic Induction Lemmas for `uadvAskN` and `uadvDeriveN` (Zero Evaluation) -/

theorem ownCampBounded_uadvAskN {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (m q2 sub calls : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnCampBounded own q2 sub calls ((k.toOwnDriver4 dc lc padding).project realKDF)) :
    OwnCampBounded own (m + q2) sub calls (((uadvAskN m k).toOwnDriver4 dc lc padding).project realKDF) := by
  induction m with
  | zero => simpa [uadvAskN] using hk
  | succ m ih =>
    rw [Nat.succ_add]
    intro _
    exact ih

theorem not_ownCampBounded_uadvAskN_lt {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (m q sub calls : Nat) (k : UnifiedAdversary4 W) (hlt : q < m) :
    ¬ OwnCampBounded own q sub calls (((uadvAskN m k).toOwnDriver4 dc lc padding).project realKDF) := by
  induction m generalizing q with
  | zero => omega
  | succ m ih =>
    cases q with
    | zero => exact fun h => h
    | succ q' =>
      intro h
      exact ih q' (by omega) (h defaultState6)

theorem capProg_progReadsBounded_zero {α : Type} (fallback : α) (fuel : Nat)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State α)
    (h0 : ProgReadsBounded 0 (toHonestProg p)) :
    ProgReadsBounded 0 (toHonestProg (capProg fallback fuel p)) := by
  cases p with
  | done r => simp [capProg, toHonestProg, ProgReadsBounded]
  | ask _ _ => exact False.elim h0

theorem ownCampBounded_uadvAskN6 {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (m q2 sub calls : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnCampBounded own q2 sub calls ((toOwnDriver6 dc lc padding k).project realKDF)) :
    OwnCampBounded own (m + q2) sub calls ((toOwnDriver6 dc lc padding (uadvAskN m k)).project realKDF) := by
  induction m with
  | zero => simpa [uadvAskN] using hk
  | succ m ih =>
    rw [Nat.succ_add]
    intro _
    exact ih

theorem ownDriver_within_uadvAskN6 {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (m QA : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnDriver.Within own (toOwnDriver6 dc lc padding k) QA) :
    OwnDriver.Within own (toOwnDriver6 dc lc padding (uadvAskN m k)) QA := by
  induction m with
  | zero => exact hk
  | succ m ih => intro _; exact ih

theorem ownCampBounded_uadvDeriveN {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d q sub calls : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnCampBounded own q sub calls ((toOwnDriver6 dc lc padding k).project realKDF)) :
    OwnCampBounded own q sub calls ((toOwnDriver6 dc lc padding (uadvDeriveN d k)).project realKDF) := by
  induction d with
  | zero => exact hk
  | succ d ih => exact ih

theorem ownDriver_within_uadvAskN {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (m QA : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnDriver.Within own (k.toOwnDriver4 dc lc padding) QA) :
    OwnDriver.Within own ((uadvAskN m k).toOwnDriver4 dc lc padding) QA := by
  induction m with
  | zero => exact hk
  | succ m ih => intro _; exact ih

theorem ownDriver_within_uadvDeriveN {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (d QA : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnDriver.Within own (toOwnDriver6 dc lc padding k) QA) :
    OwnDriver.Within own (toOwnDriver6 dc lc padding (uadvDeriveN d k)) (d + QA) := by
  induction d with
  | zero => simpa [uadvDeriveN] using hk
  | succ d ih =>
    refine ⟨by omega, fun _ => ?_⟩
    simpa [Nat.succ_add] using ih

theorem not_ownDriver_within_uadvDeriveN_lt {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (d QA : Nat) (k : UnifiedAdversary4 W) (hlt : QA < d) :
    ¬ OwnDriver.Within own ((uadvDeriveN d k).toOwnDriver4 dc lc padding) QA := by
  induction d generalizing QA with
  | zero => omega
  | succ d ih =>
    cases QA with
    | zero => intro h; exact absurd h.1 (by omega)
    | succ QA' =>
      intro h
      exact ih QA' (by omega) (h.2 0)

theorem not_ownDriver_within_uadvAskN_of_not {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (m QA : Nat) (k : UnifiedAdversary4 W)
    (hNot : ¬ OwnDriver.Within own (k.toOwnDriver4 dc lc padding) QA) :
    ¬ OwnDriver.Within own ((uadvAskN m k).toOwnDriver4 dc lc padding) QA := by
  induction m with
  | zero => exact hNot
  | succ m ih => intro h; exact ih (h defaultState6)

/-- Parametric `OwnCampBounded` proof for `witnessUadv7Of ownQ qa` (free variables `ownQ`, `qa`,
`work` ensure zero unfolding of `uadvAskN`). -/
theorem witnessUadv7Of_ownCampBounded
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (ownQ qa work : Nat) (req0 : ManySpend.Request) (cInit cDep cWdr cRej : TerminalCall Unit)
    (hInit0 : ProgReadsBounded 0 (toHonestProg (cInit.canonicalProgram dc lc)))
    (hDep0 : ProgReadsBounded 0 (toHonestProg (cDep.canonicalProgram dc lc)))
    (hRej0 : ProgReadsBounded 0 (toHonestProg (cRej.canonicalProgram dc lc)))
    (hWorkLe : ownQ + 1587 ≤ work) :
    let preSelect : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => if s = 0 then .done (.terminal cInit) else .done (.terminal cDep)
    let preStep : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSelect preStep 2 0 []
      (witnessUadv7Of ownQ qa req0 cWdr cRej)
    OwnCampBounded own work 4 1 ((toOwnDriver6 dc lc padding fullAdv).project realKDF) := by
  intro preSelect preStep fullAdv
  refine ownCampBounded_mono6 own hWorkLe _ ?_
  dsimp only [fullAdv, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
    OracleProgramRecording.record, toOwnDriver6, UnifiedAdversary4.scriptBindDriver,
    preSelect, preStep, witnessUadv7Of]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
    toOwnDriver6, UnifiedAdversary4.scriptBindDriver]
  rw [← Nat.zero_add (ownQ + 1587)]
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cInit)) _ 0 (ownQ + 1587) 4 1
    (capProg_progReadsBounded_zero _ 1587 _ hInit0) fun _ => ?_
  refine ⟨0, ownQ + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587)]
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cDep)) _ 0 (ownQ + 1587) 3 1
    (capProg_progReadsBounded_zero _ 1587 _ hDep0) fun _ => ?_
  refine ⟨0, ownQ + 1587, by omega, trivial, fun _ => ?_⟩
  intro _rep0
  refine ownCampBounded_uadvAskN6 dc lc padding own ownQ 1587 2 0 _ ?_
  refine ownCampBounded_uadvDeriveN dc lc padding own qa 1587 2 0 _ ?_
  change OwnCampBounded own (1587 + 0) 2 0 _
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cWdr)) _ 1587 0 2 0
    (cappedCanonicalProgram_progReadsBounded dc lc (.terminal cWdr)) fun _ => ?_
  refine ⟨0, 0, by omega, trivial, fun _ => ?_⟩
  change OwnCampBounded own (0 + 0) 1 0 _
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cRej)) _ 0 0 1 0
    (capProg_progReadsBounded_zero _ 1587 _ hRej0) fun _ => ?_
  exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩

/-- Parametric `OwnDriver.Within` proof for `witnessUadv7Of ownQ qa` (zero unfolding of `uadvAskN`). -/
theorem witnessUadv7Of_within
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (ownDrv : Nat → Unit → AspisRR.Public → Unit → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (ownQ qa : Nat) (req0 : ManySpend.Request) (cInit cDep cWdr cRej : TerminalCall Unit) :
    let preSelect : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => if s = 0 then .done (.terminal cInit) else .done (.terminal cDep)
    let preStep : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSelect preStep 2 0 []
      (witnessUadv7Of ownQ qa req0 cWdr cRej)
    OwnDriver.Within ownDrv (toOwnDriver6 dc lc padding fullAdv) qa := by
  intro preSelect preStep fullAdv
  dsimp only [fullAdv, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
    OracleProgramRecording.record, toOwnDriver6, UnifiedAdversary4.scriptBindDriver,
    preSelect, preStep, witnessUadv7Of]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
    toOwnDriver6, UnifiedAdversary4.scriptBindDriver]
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ _ => ?_⟩
  apply ownDriver_within_uadvAskN6 dc lc padding _ ownQ qa
  have hD := ownDriver_within_uadvDeriveN dc lc padding ownDrv qa 0
    (.submitPool (.done (.terminal cWdr)) (fun _ _ => .submitPool (.done (.terminal cRej)) (fun _ _ => .stop true)))
    (by
      dsimp only [toOwnDriver6, UnifiedAdversary4.scriptBindDriver]
      apply ownDriver_within_progBindDriver6
      intro _
      refine ⟨0, 0, by omega, trivial, fun _ => ?_⟩
      apply ownDriver_within_progBindDriver6
      intro _
      exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩)
  simpa [Nat.add_zero] using hD

/-- `witnessUadv7` genuinely exercises `realisticOwnQ7` SHA queries and `realisticB6QA7 = 16` KDF
queries: `OwnCampBounded` fails below `realisticOwnQ7` and `OwnDriver.Within` fails below `16`. -/
theorem witnessUadv7_strict_query_lower_bounds
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (ownDrv : Nat → Unit → AspisRR.Public → Unit → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (req0 : ManySpend.Request) (cWdr cRej : TerminalCall Unit) :
    let own := fun o c x w => (ownDrv o c x w).sha realKDF
    ¬ OwnCampBounded own (realisticOwnQ7 - 1) 4 1
        (((witnessUadv7 req0 cWdr cRej).toOwnDriver4 dc lc padding).project realKDF) ∧
    ¬ OwnDriver.Within ownDrv ((witnessUadv7 req0 cWdr cRej).toOwnDriver4 dc lc padding) 15 ∧
    ¬ OwnDriver.Within ownDrv ((witnessUadv7 req0 cWdr cRej).toOwnDriver4 dc lc padding) 0 := by
  intro own
  have hOwnPos : 0 < realisticOwnQ7 := by
    unfold realisticOwnQ7; rw [honestCallShaCap_eq]; decide
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hTail := h none
    exact not_ownCampBounded_uadvAskN_lt dc lc padding own realisticOwnQ7 (realisticOwnQ7 - 1) 4 0 _
      (by omega) hTail
  · intro h
    have hTail := h none
    exact not_ownDriver_within_uadvAskN_of_not dc lc padding ownDrv realisticOwnQ7 15 _
      (not_ownDriver_within_uadvDeriveN_lt dc lc padding ownDrv realisticB6QA7 15 _ (by unfold realisticB6QA7; decide))
      hTail
  · intro h
    have hTail := h none
    exact not_ownDriver_within_uadvAskN_of_not dc lc padding ownDrv realisticOwnQ7 0 _
      (not_ownDriver_within_uadvDeriveN_lt dc lc padding ownDrv realisticB6QA7 0 _ (by unfold realisticB6QA7; decide))
      hTail

private theorem replayToNextPoolCall4_uadvAskN_val {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (hist : ShaHistory)
    (m : Nat) (k : UnifiedAdversary4 W)
    (prior : List ((c : ShaCall Unit) × c.Answer)) (callIdx idx ownIdx : Nat) (stM : NonceStore) (u : UA) :
    (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId hist (uadvAskN m k) prior callIdx idx ownIdx stM u)).2 =
    (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId hist k prior callIdx idx ownIdx stM u)).2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [uadvAskN]
    rw [UnifiedAdversary4.replayToNextPoolCall4.eq_def]
    dsimp only
    cases lookupShaHist hist (attQuery7 m) with
    | some _ => exact ih
    | none => simpa [eval] using ih

private theorem replayToNextPoolCall4_uadvDeriveN_val {UA W : Type} {nCalls : Nat}
    (schedule : List CompiledPayment) (hnonempty : 0 < schedule.length)
    (rngCap : Nat → Nat) (aC : Nat) (ioOk : UA → Bool) (ioNext : UA → UA)
    (base program : Fin nCalls → State)
    (seeds : Fin nCalls → Fin 8 → Seed32) (rc : Fin nCalls → PC50)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (H : Bytes → State) (hist : ShaHistory)
    (d : Nat) (k : UnifiedAdversary4 W)
    (prior : List ((c : ShaCall Unit) × c.Answer)) (callIdx idx ownIdx : Nat) (stM : NonceStore) (u : UA) :
    (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId hist (uadvDeriveN d k) prior callIdx idx ownIdx stM u)).2 =
    (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId hist k prior callIdx idx ownIdx stM u)).2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [uadvDeriveN, UnifiedAdversary4.replayToNextPoolCall4]
    exact ih

private theorem canonicalShaCampaign_step_eval7 {S : Type} (dc : DataCells) (lc : LamportCells)
    (sel : S → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (H : Bytes → State) (k : Nat) (s : S) (own : ShaHistory)
    (c : ShaCall Unit)
    (hSel : (eval H (sel s own)).2 = c) :
    let own1 := (eval H (sel s own)).1
    (eval H (canonicalShaCampaign dc lc sel step (k + 1) s own)).2 =
    ⟨c, c.run dc lc H, own1, (eval H (c.canonicalProgram dc lc)).1⟩ ::
      (eval H (canonicalShaCampaign dc lc sel step k (step s c (c.run dc lc H)) (own ++ own1))).2 := by
  intro own1
  rw [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  have hPair : eval H (sel s own) = (own1, c) := Prod.ext rfl hSel
  rw [hPair]
  dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only
  rw [eval_bind]
  dsimp only
  simp only [eval]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

/-- Parametric visible-call trace for `witnessUadv7Of ownQ qa` (zero unfolding of `uadvAskN`). -/
theorem driver_fourRound7Of_visible (dc : DataCells) (lc : LamportCells)
    (sched : List CompiledPayment) (hpos : 0 < sched.length)
    (rngCap : Nat → Nat) (aC : Nat)
    (base program : Fin 1 → State) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (ownQ qa : Nat) (req0 : ManySpend.Request) (cInit cDep cWdr cRej : TerminalCall Unit)
    (H : Bytes → State) :
    let preSel : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => if s = 0 then .done (.terminal cInit) else .done (.terminal cDep)
    let preSt : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSel preSt 2 0 []
      (witnessUadv7Of ownQ qa req0 cWdr cRej)
    let sel := UnifiedAdversary4.select4 sched hpos rngCap aC (fun _ => true) (fun _ => ())
      base program seeds rc own otherProgId () fullAdv
    let drv := canonicalShaCampaign dc lc sel UnifiedAdversary4.step4 (2 + 2) [] []
    ∃ own0 own1 own2 own3,
      (eval H drv).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own2⟩,
        ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own3⟩ ] := by
  intro preSel preSt fullAdv sel drv
  have hS0 : ∀ hist, (eval H (sel [] hist)).2 = .terminal cInit := fun _ => rfl
  have hS1 : ∀ p0 hist, (eval H (sel [p0] hist)).2 = .terminal cDep := by
    intro p0 _; rcases p0 with ⟨c0, a0⟩; rfl
  have hS2 : ∀ p0 p1 hist, (eval H (sel [p0, p1] hist)).2 = .terminal cWdr := by
    intro p0 p1 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadv7Of]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4]
    rw [eval_bind]
    dsimp only
    rw [replayToNextPoolCall4_uadvAskN_val, replayToNextPoolCall4_uadvDeriveN_val]
    rfl
  have hS3 : ∀ p0 p1 p2 hist, (eval H (sel [p0, p1, p2] hist)).2 = .terminal cRej := by
    intro p0 p1 p2 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rcases p2 with ⟨c2, a2⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadv7Of]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4]
    rw [eval_bind]
    dsimp only
    rw [replayToNextPoolCall4_uadvAskN_val, replayToNextPoolCall4_uadvDeriveN_val]
    rfl
  dsimp only [drv]
  rw [canonicalShaCampaign_step_eval7 dc lc sel UnifiedAdversary4.step4 H 3 [] [] (.terminal cInit) (hS0 _)]
  dsimp only [UnifiedAdversary4.step4, List.nil_append]
  rw [canonicalShaCampaign_step_eval7 dc lc sel UnifiedAdversary4.step4 H 2 _ _ (.terminal cDep) (hS1 _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_eval7 dc lc sel UnifiedAdversary4.step4 H 1 _ _ (.terminal cWdr) (hS2 _ _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_eval7 dc lc sel UnifiedAdversary4.step4 H 0 _ _ (.terminal cRej) (hS3 _ _ _ _)]
  simp only [canonicalShaCampaign, eval, List.map_cons, List.map_nil, ShaFrame.visible]
  exact ⟨_, _, _, _, rfl⟩

/-- On the 4-round `UnifiedAdversary4` (`cInit`, `cDep`, `witnessUadv7 req0 cWdr cRej`), `driver`
emits EXACTLY the 4 visible calls `[cInit, cDep, cWdr, cRej]` for EVERY `(i, seeds, rc, H)`
(zero kernel evaluation of `realisticOwnQ7`). -/
theorem driver_fourRound7_visible (dc : DataCells) (lc : LamportCells)
    (sched : List CompiledPayment) (hpos : 0 < sched.length)
    (rngCap : Nat → Nat) (aC : Nat)
    (base program : Fin 1 → State) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (req0 : ManySpend.Request) (cInit cDep cWdr cRej : TerminalCall Unit)
    (H : Bytes → State) :
    let preSel : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => if s = 0 then .done (.terminal cInit) else .done (.terminal cDep)
    let preSt : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSel preSt 2 0 [] (witnessUadv7 req0 cWdr cRej)
    let sel := UnifiedAdversary4.select4 sched hpos rngCap aC (fun _ => true) (fun _ => ())
      base program seeds rc own otherProgId () fullAdv
    let drv := canonicalShaCampaign dc lc sel UnifiedAdversary4.step4 (2 + 2) [] []
    ∃ own0 own1 own2 own3,
      (eval H drv).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own2⟩,
        ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own3⟩ ] :=
  driver_fourRound7Of_visible dc lc sched hpos rngCap aC base program seeds rc own otherProgId
    realisticOwnQ7 realisticB6QA7 req0 cInit cDep cWdr cRej H

/-! ## 3. Relative Non-Vacuity for `HKDFKeyIndependence` (Ideal Law at `ε = 0`) -/

/-- Under the ideal key-generation law (`Phi_real := Phi_ideal`), `HKDFKeyIndependence` holds
unconditionally at `ε = 0` for **every** distinguisher `E` and every `(NU, t, Q_hkdf)`
(defeating `AuditB6Indep.realWalletPhi6_breaks_hkdf_distinguisher`; see Rule 4 in
`SOUND-LEDGER.md` Section 15 on relative non-vacuity). -/
theorem hkdf_ideal_holds_all_E {α : Type} (L : Law α) (NU t Q_hkdf : Nat) (E : α → Prop) :
    HKDFKeyIndependence L L epsSha256Prf NU t Q_hkdf E := by
  unfold HKDFKeyIndependence epsHKDFKeyIndep epsSha256Prf
  rw [sub_self, abs_zero]
  positivity

/-! ## 4. Non-Vacuous Pre-Genesis Witness for `theoremB6_inMemory` (and `theoremB6_unified`) -/

/-- **Pre-genesis, derived-trace, realistic-budget witness instantiating EVERY hypothesis of
`theoremB6_inMemory` (and hence `theoremB6_unified`)**:
- Starts at `deployState := s0_preGenesis ks` (`PreInitClean` proved unconditionally);
- Runs `cInit` (`"AS8I"`), `cDep` (`"AS8D"`), honest wallet call (`realCompiledPayment`, col 8
  length = `1,024`) + `28,424,750` attacker SHA-256 queries + `16` attacker KDF queries +
  `cWdr` (`"ASQ8"`), and `cRej` (`[0, 0, 0, 0]`) inside the 4-round history (`nPre = 2`, `nCamp = 2`);
- Takes **ZERO** free trace/load/nullifier/acceptance hypotheses (`hInitTrace`, `hDepTrace`,
  `hWdrTrace`, `hWdrLoad`, `hWdrNull`, `hWdrAcceptH0` are all absent);
- Derives `logInit`, `logDep` (`≥ 2` entries), and (whenever `txWdr.1.committed = true`) `logWdr`
  (`≥ 4` entries, `verifierRecords ≠ []`), `inputsWdr`, `nWdr`, `txWdr.1.after = fold32 ... logWdr`,
  and `nWdr ∈ committedNullifiersForMaster` from adopted `AgaveExecutesPoolEntrypointRow` +
  `processAt7_success_loggedS` + adopted `rows.metas`;
- Constructs `SourceStartClean` directly from `s0_preGenesis_preInitClean`;
- Uses realistic symbolic budgets (`b.work = 2^25`, `Q = 2^25 + honestCallShaCap = 61,979,182`,
  `t = 2^30`, `Q_hkdf = 2^20`, `QA = 16`, `Q_P_adv = 10000`, `Q_P_hon = 10000`);
- Discharges `HKDFKeyIndependence` at `ε = 0` via the ideal law `Phi_real := Phi_ideal`
  (relative non-vacuity, Rule 4);
- Derives `Reached.PathLedger`, nullifier `Nodup`, vault solvency, and the full `theoremB6_inMemory`
  soundness bound. -/
theorem nonvacuity_theoremB6_preGenesis_v7
    (std : StdRows3) (salt0 salt1 : Key)
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve AspisRefine.BorrowFix12.Lane12)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (padding : EntryContext)
    (cInit cDep cWdr cRej : TerminalCall Unit)
    (mInitAcc mWdrAcc : solana_account_info.AccountInfo)
    (req0 : ManySpend.Request)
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
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : WitnessI6 → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (rest : ∀ i : WitnessI6, MultiCampaign.Rest (MultiTable.protocols (compiledRows (witnessSched6 std salt0 i))))
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes ks.master = .ok masterBytes)
    (hInitPool : cInit.pool = ks.pool)
    (hInitMagic : cInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitIdx0 : Slice.index_usize cInit.accounts 0#usize = .ok mInitAcc)
    (hInitMaster : mInitAcc.key = ks.master)
    (hDepPool : cDep.pool = ks.pool)
    (hDepMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hWdrPool : cWdr.pool = ks.pool)
    (hWdrMagic : hasTerminalMagic cWdr.data)
    (hWdrIdx0 : Slice.index_usize cWdr.accounts 0#usize = .ok mWdrAcc)
    (hWdrMaster : mWdrAcc.key = ks.master)
    (hRejData : cRej.data = rejectedPayload)
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st ks.payer).copied_owner = ks.system →
      tc.pool = ks.pool →
      processTraceAt7S solanaSpec (envOf tc.data) ks.pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) log ks.payer).copied_owner = ks.system) :
    let b : Budget := { work := realisticB6Work7, submissions := 4, calls := 1,
                        total := realisticB6Work7 + 5, total_eq := rfl }
    let sched := witnessSched6 std salt0
    let preSelect : WitnessI6 → Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun _ s _ => if s = 0 then .done (.terminal cInit) else .done (.terminal cDep)
    let preStep : WitnessI6 → Nat → (c : ShaCall Unit) → c.Answer → Nat := fun _ s _ _ => s + 1
    let ownDrv : List TypedPublic → Unit → Nat → Unit → AspisRR.Public → Unit →
        AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI) := fun _ _ _ _ _ _ => .done none
    let uadv : List TypedPublic → Unit → UnifiedAdversary4 Unit := fun _ _ => witnessUadv7 req0 cWdr cRej
    let fullAdv0 : UnifiedAdversary4 Unit :=
      UnifiedAdversary4.withPreHistory (preSelect ((), fun _ => 0)) (preStep ((), fun _ => 0)) 2 0 []
        (witnessUadv7 req0 cWdr cRej)
    let fullDrvFn : List TypedPublic → Unit → OwnDriver Unit EntryContext Unit :=
      fun _ _ => toOwnDriver6 dc lc padding fullAdv0
    let rngCap := rngCapOf5 avail
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let base : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let program : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let select := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      UnifiedAdversary4.select4 (sched i) (witnessSched6_pos std salt0 i) rngCap (aCap fullAttemptAvail5)
        (fun _ => true) (fun _ => ()) (base i) (program i) seeds rc
        (own (publicSchedule (sched i)) ()) ks.system ()
        (UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) 2 0 []
          (uadv (publicSchedule (sched i)) ()))
    let driver := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (2 + 2) [] []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      replayAdversary (project (driver i seeds rc) contexts) padding
    let runner0 := preGenesisExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let runner : WitnessI6 → CampaignValidatorRunner ks.pool := fun _ => runner0
    let rootEnv : WitnessI6 → (Bytes → State) → Execution21 → InvocationSyscalls7 :=
      fun _ _ => rootEnvOf6 envOf
    let deployState := s0_preGenesis ks
    let natives := [trackedVault ks.vault]
    let fullTs := fun i seeds rc H =>
      visibleTransactions (campaignTxLog ks.pool (runner i) deployState) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H =>
      visibleTransactions (fun str => (campaignTxLog ks.pool (runner i) deployState str).drop 2) (eval H (driver i seeds rc)).2
    let after := fun i seeds rc H =>
      campaignFinalState ks.pool (runner i) deployState ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let calls := fun i seeds rc H =>
      extractedPoolCalls ks.pool ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let protectedKeys := fun i => ((List.finRange 2).map (witnessKey6 i), protectedInputs (sched i) (witnessExtra6 salt1 i))
    let Q : Nat := b.work + honestCallShaCap * b.calls
    let Q_P_f1 : Nat := poseidonBudgetF1B5 realisticB6QPAdv7 realisticB6QPHon7 2 2
    let Q_P_theft : Nat := poseidonBudgetTheftB5 realisticB6QPAdv7 realisticB6QPHon7 2 2 b.submissions
    let serialize := payloadSerializer compactProofVecOfPublication
    let initial := emptyModelStore5 initHist
    let simInitial := emptyModelStore5 simInitHist
    let domCarrier : Finset Bytes :=
      Finset.univ.biUnion fun i : WitnessI6 =>
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
          (own (publicSchedule (sched i)) ()) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap fullAttemptAvail5) (fun _ => true) (fun _ => ())
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) 0 ())
    let rcSupp : Finset (Fin 1 → PC50) :=
      ((tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) 1).weights.map Prod.fst).toFinset
    let domF1 : Finset Bytes :=
      Finset.univ.biUnion fun i : WitnessI6 =>
        Finset.univ.biUnion fun seeds : Fin 1 → Fin 8 → Seed32 =>
          rcSupp.biUnion fun rc =>
            domV D d0 (adv i seeds rc) 4
    let dom : Finset Bytes := domCarrier ∪ domF1
    let outside : Bytes → State := fun _ => defaultState6
    let lawPage := fun i : WitnessI6 =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom 1 (rest i) (base i) (program i)
    let lawSeed := fun i : WitnessI6 =>
      uploadSeedLaw (MultiTable.protocols (compiledRows (sched i))) dom 1 (rest i) (base i) (program i)
    let f1Strat : WitnessI6 × ((Fin 1 → Fin 8 → Seed32) × (Fin 1 → PC50) × CampaignSample) →
        Bounded.Queries NotePreimage :=
      fun z => f1CollisionStrategy D d0 ContractAny (adv z.1 z.2.1 z.2.2.1) 4 dc lc
        cellBytes1 refBytes borrow deref ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports
        (fullTs z.1 z.2.1 z.2.2.1) 2 2 z.2.2.2
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    -- Adopted headline runtime & toolchain rows of `theoremB6_inMemory`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AdoptedRootRows ks.pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H r) r) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow ks.pool (rootEnv i H r) r) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = ks.pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted cryptographic assumptions at realistic budgets (HKDF discharged at `ε = 0` via `Phi_ideal`):
    Bounded.CollisionBound
      (fun E => unifiedSeedMass 1 Phi_ideal lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 (realisticB6QPAdv7 + realisticB6QPHon7 + 64 * (2 + 2) + 8000 * (2 + 2))
      (f1CollisionAllowance 2 2) f1Strat →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => witnessKey6 z.1 u)
        (fun z => ((witnessView6 u z.1, ()), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0)
          (fun _ : List (State × State) => ()) (fun _ => true) (fun _ => ()) []
          fullAttemptAvail5 rngCap initial simInitial D d0 x0
          AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 ownDrv fullDrvFn b (Nat.le_refl 1)
          dom outside s c' realisticB6QA7)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 (realisticB6QPAdv7 + realisticB6QPHon7 + 8000 * b.submissions)
        (theftCollisionAllowance 2 2 b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched (witnessSched6_pos std salt0) witnessKey6
          (witnessExtra6 salt1) (fun _ => ()) (fun _ : List (State × State) => ()) (fun _ => true)
          (fun _ => ()) [] contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges
          exposed D d0 x0 AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 rest ownDrv fullDrvFn
          b dom outside
          (fun i _ => witnessSched6_distinct std salt0 i)
          (fun i _ => witnessSched6_returned std salt0 i)
          (fun i _ => witnessSched6_wt std salt0 i)
          (fun i _ => witnessSched6_et std salt0 i)
          (fun i _ => witnessSched6_mu std salt0 i)
          (fun i _ => witnessSched6_nu std salt0 i) s c')) →
    let inSupp := fun i : WitnessI6 => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_ideal.weights.map Prod.fst
    let poolTheftWin := fun (i : WitnessI6)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        E2EPoolHonestNoteTheft5 (protectedKeys i) (calls i x.1 x.2.1 x.2.2.oracle)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb inMemoryPairKeyStore avail (failure i) true)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) ()) (0, ([] : List (State × State))) ()
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) x.2.2)
      else False
    let unifiedBad5 := fun (i : WitnessI6)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3Bad D d0 ContractAny (adv i x.1 x.2.1) b.submissions dc lc cellBytes1 refBytes borrow deref
        ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) natives x.2.2.oracle coins ∨
      poolTheftWin i x
    let badMass5 : ℚ := unifiedSeedMass b.calls Phi_ideal lawSeed unifiedBad5
    -- Conclusions (full `theoremB6_inMemory` conclusions including vault solvency and both bounds):
    PreInitClean ks.pool masterBytes deployState ∧
    (∀ E, HKDFKeyIndependence (Law.sigmaD Phi_ideal lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf 2 realisticB6T7 realisticB6QHkdf7 E) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ txInit txDep txWdr txRej,
        fullTs i seeds rc H = [txInit, txDep, txWdr, txRej] ∧
        txInit.1.committed = true ∧
        (∃ logInit, processTraceAt7S solanaSpec (envOf cInit.data) ks.pool cInit.accounts cInit.data [] =
            .ok (.Ok (), logInit) ∧
          txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee deployState ks.payer 5000) logInit) ∧
        txDep.1.committed = true ∧
        (∃ logDep, processTraceAt7S solanaSpec (envOf cDep.data) ks.pool cDep.accounts cDep.data [] =
            .ok (.Ok (), logDep) ∧
          2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
          txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txInit.1.after ks.payer 5000) logDep) ∧
        (txWdr.1.committed = true →
          ∃ logWdr inputsWdr nWdr,
            processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
              .ok (.Ok (), logWdr) ∧
            3 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧
            verifierRecords logWdr ≠ [] ∧ 4 ≤ logWdr.length ∧
            pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
            aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
              inputsWdr.request.public = .ok nWdr ∧
            txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
              (debitFee txDep.1.after ks.payer 5000) logWdr ∧
            nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master
              (fullTs i seeds rc H)) ∧
        txRej.1.committed = false) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) 4 dc lc cellBytes1
            ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports H //
          L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H m,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      NativeVaultShape ks.pool (after i seeds rc H nv.vaultKey) ∧
      nv.rentMin ≤ (after i seeds rc H nv.vaultKey).copied_lamports.val) ∧
    badMass5 ≤ b5ExactBound 2 Q 4 Q_P_f1 realisticB6QA7 Q_P_theft realisticB6T7 realisticB6QHkdf7
      (pairStoreSeen ([] : List (State × State))).card b ∧
    badMass5 ≤ b5D4Bound 2 Q 4 Q_P_f1 realisticB6QA7 Q_P_theft realisticB6T7 realisticB6QHkdf7 b := by
  intro b sched preSelect preStep ownDrv uadv fullAdv0 fullDrvFn rngCap own base program select driver
    contexts adv runner0 runner rootEnv deployState natives fullTs campTxs after calls protectedKeys
    Q Q_P_f1 Q_P_theft serialize initial simInitial
    domCarrier rcSupp domF1 dom outside lawPage lawSeed f1Strat Phi_ideal
    hRoots hPoolExec hRetAttr hCopyVis hInitCopyVis hF1CR hROM hCR inSupp poolTheftWin unifiedBad5 badMass5
  have hInitPayer : (deployState ks.payer).copied_owner = ks.system := by
    simp [deployState, s0_preGenesis]
  have hPreAll := fun i seeds rc H => preGenesisExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
    rows.systemId deployState hInitPayer hPayerPres ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
  have hAdoptedTx : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx := by
    intro i hi seeds rc H tx htx
    unfold AdoptedTxRows
    cases hCom : tx.1.committed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hPreAll i seeds rc H tx htx).2 hCom
    | true =>
      simp only [↓reduceIte]
      exact ⟨((hPreAll i seeds rc H tx htx).1 hCom).2, hRoots i hi seeds rc H tx htx hCom⟩
  have hFeePayer : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → PreprocessFeePayerOwnerRow ks.system tx.1 :=
    fun i _ seeds rc H tx htx hCom => ((hPreAll i seeds rc H tx (List.mem_of_mem_drop htx)).1 hCom).1
  have hVis4 : ∀ i seeds rc H, ∃ own0 own1 own2 own3,
      (eval H (driver i seeds rc)).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own2⟩,
        ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own3⟩ ] := fun i seeds rc H =>
    driver_fourRound7_visible dc lc (sched i) (witnessSched6_pos std salt0 i) rngCap
      (aCap fullAttemptAvail5) (base i) (program i) seeds rc
      (own (publicSchedule (sched i)) ()) ks.system req0 cInit cDep cWdr cRej H
  have hInitStart : ∀ H own0,
      SourceStartClean ks.pool ks.master masterBytes
        (stepTx ks.pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩).1 :=
    fun H own0 => preGenesisExecRunner_sourceStartClean dc lc cellBytes1 ks masterBytes cellLamports rows
      envOf metasOf bodyOf cInit ((ShaCall.terminal cInit).run dc lc H) own0 mInitAcc
      hMasterBytes hInitPool hInitMagic hInitIdx0 hInitMaster
  have hInitEx : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty (SourceStartClean ks.pool ks.master masterBytes initTx) := by
    intro i _ seeds rc H
    obtain ⟨own0, own1, own2, own3, hV⟩ := hVis4 i seeds rc H
    let step0 := stepTx ks.pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let step1 := stepTx ks.pool runner0 step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    let step2 := stepTx ks.pool runner0 step1.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own2⟩
    let step3 := stepTx ks.pool runner0 step2.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own3⟩
    have hFullEq : fullTs i seeds rc H = [] ++ step0.1 :: [step1.1, step2.1, step3.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    exact ⟨[], step0.1, [step1.1, step2.1, step3.1], hFullEq, ⟨hInitStart H own0⟩⟩
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
  have hNatInit : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      let initSt := campaignFinalState ks.pool (runner i) deployState
        (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take 2)
      NativeVaultShape ks.pool (initSt nv.vaultKey) ∧ nv.rentMin ≤ (initSt nv.vaultKey).copied_lamports.val := by
    intro i hi seeds rc nv hnv H
    simp only [natives, List.mem_singleton] at hnv; subst hnv
    obtain ⟨own0, own1, own2, own3, hV⟩ := hVis4 i seeds rc H
    let ev0 : VisibleCall := ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let ev1 : VisibleCall := ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    dsimp only
    rw [hV]
    let step0 := stepTx ks.pool runner0 deployState ev0
    let step1 := stepTx ks.pool runner0 step0.2 ev1
    have hMem0 : step0.1 ∈ fullTs i seeds rc H := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; exact List.mem_cons_self
    have hMem1 : step1.1 ∈ fullTs i seeds rc H := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hVault1 := preGenesisExecRunner_nonTerminal_step_preserves_vault_init dc lc cellBytes1 ks
      cellLamports rows envOf metasOf bodyOf H deployState cInit _ own0
      (not_hasTerminalMagic_of_init cInit.data hInitMagic) hInitPayer
      (s0_preGenesis_vault_init ks) hPayerPres (rootEnv i H)
      (hAdoptedTx i hi seeds rc H _ hMem0) (hPoolExec i hi seeds rc H _ hMem0)
      (hRetAttr i hi seeds rc H _ hMem0) (hCopyVis i hi seeds rc H _ hMem0)
    obtain ⟨_, _, logInit, _, hTrInit, _, _, _, _, hAfter0⟩ :=
      preGenesisExecRunner_init_derived ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf deployState cInit _ own0
        hInitPool hInitMagic (hPoolExec i hi seeds rc H _ hMem0)
    have hPayer1 : (step0.2 ks.payer).copied_owner = ks.system := by
      rw [hAfter0]
      exact hPayerPres deployState cInit logInit hInitPayer hInitPool hTrInit
    exact preGenesisExecRunner_nonTerminal_step_preserves_vault_init dc lc cellBytes1 ks
      cellLamports rows envOf metasOf bodyOf H step0.2 cDep _ own1
      (not_hasTerminalMagic_of_deposit cDep.data hDepMagic) hPayer1 hVault1 hPayerPres (rootEnv i H)
      (hAdoptedTx i hi seeds rc H _ hMem1) (hPoolExec i hi seeds rc H _ hMem1)
      (hRetAttr i hi seeds rc H _ hMem1) (hCopyVis i hi seeds rc H _ hMem1)
  have hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      (protectedInputs (sched i) (witnessExtra6 salt1 i)).length ≤ 2 := by
    intro i _; simp [protectedInputs, sched, witnessSched6, witnessExtra6]
  have hWorkLe : realisticOwnQ7 + 1587 ≤ realisticB6Work7 := by
    have h := realisticBudgets7_valid.2.2.2.1
    omega
  have hC : ∀ i, (i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_ideal.weights.map Prod.fst) →
      OwnInClass (own (publicSchedule (sched i)) ()) b
        ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) := fun i _ =>
    witnessUadv7Of_ownCampBounded dc lc padding (own (publicSchedule (sched i)) ())
      realisticOwnQ7 realisticB6QA7 realisticB6Work7 req0 cInit cDep cWdr cRej
      (terminalCall_noLoad_readsBounded_zero6 dc lc cInit (not_hasTerminalMagic_of_init cInit.data hInitMagic))
      (terminalCall_noLoad_readsBounded_zero6 dc lc cDep (not_hasTerminalMagic_of_deposit cDep.data hDepMagic))
      (terminalCall_noLoad_readsBounded_zero6 dc lc cRej (not_hasTerminalMagic_rejected cRej.data hRejData))
      hWorkLe
  have hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) ())
        (fullDrvFn (publicSchedule (sched i)) ()) realisticB6QA7 := fun i _ =>
    witnessUadv7Of_within dc lc padding (ownDrv (publicSchedule (sched i)) ())
      realisticOwnQ7 realisticB6QA7 req0 cInit cDep cWdr cRej
  have hDomV : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) 1).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) 4 ⊆ dom ∪ cwsSet (base i) (program i) seeds := by
    intro i _ seeds rc hrc x hx
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨seeds, Finset.mem_univ _, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨rc, List.mem_toFinset.mpr hrc, hx⟩
  have hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
      let rows_i := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
      let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
        walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
      idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) ()) (pageOutBudget b)
        (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap fullAttemptAvail5) (fun _ => true) (fun _ => ())
          ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) 0 ()) ⊆ dom := by
    intro i _ rows_i fb en side0 RP x hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have hB6 :=
    theoremB6_inMemory 2 dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
      ks.pool ks.token ks.system ks.master masterBytes cellLamports rows hBox8 deployState natives
      Phi_ideal witnessBaseLaw6 id sched (witnessSched6_pos std salt0)
      (witnessOwnerOf6 std salt0) witnessKey6 (witnessExtra6 salt1) 2
      witnessView6 (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0) (fun _ => ())
      preSelect preStep (fun _ => 0) 2 2 padding runner rootEnv
      contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
      zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
      avail failure true initHist simInitHist cost charges exposed x0
      AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 rest
      ownDrv uadv b dom outside base program
      realisticB6T7 realisticB6QHkdf7 realisticB6QA7 realisticB6QPAdv7 realisticB6QPHon7
      (by decide) (by decide) rfl
      realisticBudgets7_valid.2.2.2.2.1 (le_two_pow_100_of_le6 4 (by decide))
      (le_trans (by decide : 1 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))) (Nat.le_refl 1)
      hNotesCap fullDrvFn (fun _ _ => rfl) hDomV hAdoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hInitCopyVis
      hInitEx hNatRent hNatInit hF1CR
      (fun i _ => witnessSched6_avail std salt0 i)
      (fun i _ => witnessSched6_distinct std salt0 i)
      (fun i _ => witnessSched6_returned std salt0 i)
      (fun i _ => witnessSched6_wt std salt0 i)
      (fun i _ => witnessSched6_et std salt0 i)
      (fun i _ => witnessSched6_mu std salt0 i)
      (fun i _ => witnessSched6_nu std salt0 i)
      (fun i _ => witnessSched6_guards std salt0 i)
      hC hdom hWithin
      (fun _ _ _ => rfl)
      (fun i _ row => by
        rcases row with ⟨r, hr⟩
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
        subst hr0
        exact realCompiledPayment_traceInputKey std (i.2 0) salt0)
      witness6_hViewIndep
      (fun u i _ => witness6_hPlanOf std salt0 u i)
      (fun u i _ => witness6_hSaltsOf std salt0 u i)
      (hkdf_ideal_holds_all_E _ 2 realisticB6T7 realisticB6QHkdf7 _)
      hROM hCR
  have hDerivedTraces : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ txInit txDep txWdr txRej,
        fullTs i seeds rc H = [txInit, txDep, txWdr, txRej] ∧
        txInit.1.committed = true ∧
        (∃ logInit, processTraceAt7S solanaSpec (envOf cInit.data) ks.pool cInit.accounts cInit.data [] =
            .ok (.Ok (), logInit) ∧
          txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee deployState ks.payer 5000) logInit) ∧
        txDep.1.committed = true ∧
        (∃ logDep, processTraceAt7S solanaSpec (envOf cDep.data) ks.pool cDep.accounts cDep.data [] =
            .ok (.Ok (), logDep) ∧
          2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
          txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txInit.1.after ks.payer 5000) logDep) ∧
        (txWdr.1.committed = true →
          ∃ logWdr inputsWdr nWdr,
            processTraceAt7S solanaSpec (envOf cWdr.data) ks.pool cWdr.accounts cWdr.data [] =
              .ok (.Ok (), logWdr) ∧
            3 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧
            verifierRecords logWdr ≠ [] ∧ 4 ≤ logWdr.length ∧
            pair_forest.load_terminal_inputs_v1 ks.pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
            aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
              inputsWdr.request.public = .ok nWdr ∧
            txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
              (debitFee txDep.1.after ks.payer 5000) logWdr ∧
            nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master
              (fullTs i seeds rc H)) ∧
        txRej.1.committed = false := by
    intro i hi seeds rc H
    obtain ⟨own0, own1, own2, own3, hV⟩ := hVis4 i seeds rc H
    let step0 := stepTx ks.pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let step1 := stepTx ks.pool runner0 step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    let step2 := stepTx ks.pool runner0 step1.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own2⟩
    let step3 := stepTx ks.pool runner0 step2.2 ⟨.terminal cRej, (ShaCall.terminal cRej).run dc lc H, own3⟩
    have hFullEq : fullTs i seeds rc H = [step0.1, step1.1, step2.1, step3.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    have hMem0 : step0.1 ∈ fullTs i seeds rc H := by rw [hFullEq]; exact List.mem_cons_self
    have hMem1 : step1.1 ∈ fullTs i seeds rc H := by rw [hFullEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hMem2 : step2.1 ∈ fullTs i seeds rc H := by
      rw [hFullEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨_, hInitCom, logInit, _, hTrInit, _, _, _, _, hInitAfter⟩ :=
      preGenesisExecRunner_init_derived ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf deployState cInit _ own0
        hInitPool hInitMagic (hPoolExec i hi seeds rc H _ hMem0)
    obtain ⟨_, hDepCom, logDep, _, hTrDep, hDepGe2, hDepNeSing, _, _, _, _, hDepAfter⟩ :=
      preGenesisExecRunner_dep_derived ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf step0.2 cDep _ own1
        hDepPool hDepMagic (hPoolExec i hi seeds rc H _ hMem1)
    obtain ⟨_, hRejCom, _⟩ :=
      preGenesisExecRunner_rejected_rolls_back ks.pool ks.payer rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost envOf metasOf bodyOf step2.2 cRej _ own3 hRejData
    refine ⟨step0.1, step1.1, step2.1, step3.1, hFullEq,
      hInitCom, ⟨logInit, hTrInit, hInitAfter⟩,
      hDepCom, ⟨logDep, hTrDep, hDepGe2, hDepNeSing, hDepAfter⟩, ?_, hRejCom⟩
    intro hWdrCom
    obtain ⟨logWdr, _, inputsWdr, nWdr, hTrWdr, hGe3, hNeSing, hVerNe, hGe4, hLoadWdr, hNullWdr,
      _, _, _, _, hWdrAfter, _, hSingle⟩ :=
      preGenesisExecRunner_wdr_derived_of_committed rows.metas ks.pool ks.payer ks.master
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        envOf metasOf bodyOf step1.2 cWdr _ own2 mWdrAcc hWdrPool hWdrMagic hWdrIdx0 hWdrMaster
        hWdrCom (hPoolExec i hi seeds rc H _ hMem2)
    have hNullMem : nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster ks.pool ks.master
        (fullTs i seeds rc H) := by
      rw [hFullEq]
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      right; right; left
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti at hSingle
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hSingle
      rw [hSingle]
      exact List.mem_cons_self
    exact ⟨logWdr, inputsWdr, nWdr, hTrWdr, hGe3, hNeSing, hVerNe, hGe4, hLoadWdr, hNullWdr,
      hWdrAfter, hNullMem⟩
  have hBad1 : badMass5 ≤ b5ExactBound 2 Q 4 Q_P_f1 realisticB6QA7 Q_P_theft realisticB6T7 realisticB6QHkdf7
      (pairStoreSeen ([] : List (State × State))).card b := by
    refine le_trans (le_of_eq ?_) hB6.2.2.2.1
    dsimp only [badMass5]
    congr 1
    funext i x coins
    dsimp only [unifiedBad5, poolTheftWin]
    congr 1
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hBad2 : badMass5 ≤ b5D4Bound 2 Q 4 Q_P_f1 realisticB6QA7 Q_P_theft realisticB6T7 realisticB6QHkdf7 b := by
    refine le_trans (le_of_eq ?_) (hB6.2.2.2.2.1 (by decide) (by
      show poseidonBudgetTheftB5 realisticB6QPAdv7 realisticB6QPHon7 2 2 4 ≤ 2 ^ 114
      refine le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 20 ≤ 114))
      unfold poseidonBudgetTheftB5 theftCollisionAllowance realisticB6QPAdv7 realisticB6QPHon7
      decide))
    dsimp only [badMass5]
    congr 1
    funext i x coins
    dsimp only [unifiedBad5, poolTheftWin]
    congr 1
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  exact ⟨s0_preGenesis_preInitClean ks masterBytes,
    fun E => hkdf_ideal_holds_all_E _ 2 realisticB6T7 realisticB6QHkdf7 E,
    hDerivedTraces, hB6.2.2.2.2.2.1, hB6.1, hB6.2.1, hBad1, hBad2⟩

#print axioms witnessUadv7_strict_query_lower_bounds
#print axioms driver_fourRound7_visible
#print axioms hkdf_ideal_holds_all_E
#print axioms nonvacuity_theoremB6_preGenesis_v7

end AspisE2E.TheoremB6WitnessV7
