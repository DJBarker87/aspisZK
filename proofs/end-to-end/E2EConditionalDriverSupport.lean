import E2ETheoremB6
import E2ETheoremB5WitnessV6
import E2ETheoremB6WitnessV7
import E2ETheoremA5ConditionalNonVacuity

/-! Seven-round driver, seed support and library rows for the B5 and B6 conditional examples. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB6ConditionalNonVacuity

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
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustNV (nvData nvEmittedPub)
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
open AspisE2E.Adopted20261219
open AspisE2E.TheoremA
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toHonestProg toV8Prog callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB3.UnifiedAdversary (lookupShaHist)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.TheoremB6
open AspisE2E.TheoremB6AbortCapped
open AspisE2E.TheoremB5.RealCompile
open AspisE2E.PoolExecWitness
open AspisE2E.TheoremA4WitnessV6
open AspisE2E.TheoremB5WitnessV6
open AspisE2E.PreGenesisWitnessV7
open AspisE2E.TheoremB6WitnessV7
open AspisE2E.PayoutWitnessV9
open AspisE2E.ValidWithdrawal
open AspisE2E.ConditionalLayoutBridge
open AspisE2E.ConditionalDoubleSpend
open AspisE2E.ConditionalForgery
open AspisE2E.TheoremA5ConditionalNonVacuity
  (devnetExecRunner_nonTerminal_after_indep postUploadStateCond postWdrStateCond
   derived208DblCallCond devnetExecRunner_sourceStartClean_cond)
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
  realisticOwnQ9 realisticB6Work9 realisticB6T9 realisticB6QHkdf9

/-! ## 1. Symbolic 7-Round `UnifiedAdversary4` Combinators (`witnessUadvCond`) -/

/-- Symbolic `d`-query KDF-oracle prefix issuing pairwise-distinct points `attKdfPoint9 (d-1), ..., attKdfPoint9 0`. -/
def uadvDeriveNCond {W : Type} : Nat → UnifiedAdversary4 W → UnifiedAdversary4 W
  | 0, k => k
  | d + 1, k => .derive (attKdfPoint9 d) (fun _ => uadvDeriveNCond d k)

/-- Parametric 3-campaign-round `UnifiedAdversary4` (`cWdr`, `cDbl`, `cForged`) with free query
counts `(ownQ, qa)` so no proof step triggers kernel evaluation of `uadvAskN ownQ`. -/
def witnessUadvCondOf (ownQ qa : Nat) (req0 : ManySpend.Request)
    (cWdr cDbl cForged : TerminalCall Unit) : UnifiedAdversary4 Unit :=
  .call req0 true (fun _ =>
    uadvAskN ownQ
      (uadvDeriveNCond qa
        (.submitPool (.done (.terminal cWdr)) (fun _ _ =>
          .submitPool (.done (.terminal cDbl)) (fun _ _ =>
            .submitPool (.done (.terminal cForged)) (fun _ _ => .stop true))))))

/-- Realistic conditional B5/B6 `UnifiedAdversary4` (`1` honest wallet call + `28,424,750` SHA queries
+ `16` distinct KDF queries + `cWdr` + derived 208-byte `cDbl` + derived Round-6 `cForged`). -/
def witnessUadvCond (req0 : ManySpend.Request) (cWdr cDbl cForged : TerminalCall Unit) :
    UnifiedAdversary4 Unit :=
  witnessUadvCondOf realisticOwnQ9 realisticB6QA9 req0 cWdr cDbl cForged

/-! ## 2. Symbolic Induction Lemmas for 7-Round Devnet-Ordered `UnifiedAdversary4` -/

theorem ownCampBounded_uadvDeriveNCond {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d q sub calls : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnCampBounded own q sub calls ((k.toOwnDriver4 dc lc padding).project realKDF)) :
    OwnCampBounded own q sub calls (((uadvDeriveNCond d k).toOwnDriver4 dc lc padding).project realKDF) := by
  induction d with
  | zero => exact hk
  | succ d ih => exact ih

theorem ownDriver_within_uadvDeriveNCond {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (d QA : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnDriver.Within own (k.toOwnDriver4 dc lc padding) QA) :
    OwnDriver.Within own ((uadvDeriveNCond d k).toOwnDriver4 dc lc padding) (d + QA) := by
  induction d with
  | zero => simpa [uadvDeriveNCond] using hk
  | succ d ih =>
    refine ⟨by omega, fun _ => ?_⟩
    simpa [Nat.succ_add] using ih

theorem not_ownDriver_within_uadvDeriveNCond_lt {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (d QA : Nat) (k : UnifiedAdversary4 W) (hlt : QA < d) :
    ¬ OwnDriver.Within own ((uadvDeriveNCond d k).toOwnDriver4 dc lc padding) QA := by
  induction d generalizing QA with
  | zero => omega
  | succ d ih =>
    cases QA with
    | zero => intro h; exact absurd h.1 (by omega)
    | succ QA' =>
      intro h
      exact ih QA' (by omega) (h.2 0)

/-- 7-round `OwnCampBounded` (`nPre = 4`: `cInit`, `cDep`, `cCkpt`, `uploadProofsCall infra`,
all `ProgReadsBounded 0`; `nCamp = 3`: `cWdr`, `cDbl`, `cForged`, `ProgReadsBounded 1587`). -/
theorem witnessUadvCondOf_ownCampBounded {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (ownQ qa work : Nat) (req0 : ManySpend.Request) (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit)
    (hInit0 : ProgReadsBounded 0 (toHonestProg (cInit.canonicalProgram dc lc)))
    (hDep0 : ProgReadsBounded 0 (toHonestProg (cDep.canonicalProgram dc lc)))
    (hCkpt0 : ProgReadsBounded 0 (toHonestProg (cCkpt.canonicalProgram dc lc)))
    (hWdrDepth : ProgReadsBounded 1587 (toHonestProg (cWdr.canonicalProgram dc lc)))
    (hDblDepth : ProgReadsBounded 1587 (toHonestProg (cDbl.canonicalProgram dc lc)))
    (hForgedDepth : ProgReadsBounded 1587 (toHonestProg (cForged.canonicalProgram dc lc)))
    (hWorkLe : ownQ + 1587 + 1587 + 1587 ≤ work) :
    let preSelect : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preStep : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSelect preStep 4 0 []
      (witnessUadvCondOf ownQ qa req0 cWdr cDbl cForged)
    OwnCampBounded own work 7 1 ((fullAdv.toOwnDriver4 dc lc padding).project realKDF) := by
  intro preSelect preStep fullAdv
  refine ownCampBounded_mono6 own hWorkLe _ ?_
  dsimp only [fullAdv, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
    OracleProgramRecording.record, UnifiedAdversary4.toOwnDriver4, UnifiedAdversary4.scriptBindDriver,
    preSelect, preStep, witnessUadvCondOf]
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cInit.canonicalProgram dc lc) _ 0 (ownQ + 1587 + 1587 + 1587) 7 1 hInit0 fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cDep.canonicalProgram dc lc) _ 0 (ownQ + 1587 + 1587 + 1587) 6 1 hDep0 fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cCkpt.canonicalProgram dc lc) _ 0 (ownQ + 1587 + 1587 + 1587) 5 1 hCkpt0 fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own ((uploadProofsCall infra).canonicalProgram dc lc) _ 0
    (ownQ + 1587 + 1587 + 1587) 4 1 (uploadProofsCall_progReadsBounded_zero infra dc lc) fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  intro _rep0
  have hReassoc : ownQ + 1587 + 1587 + 1587 = ownQ + (1587 + (1587 + (1587 + 0))) := by omega
  rw [hReassoc]
  refine ownCampBounded_uadvAskN dc lc padding own ownQ (1587 + (1587 + (1587 + 0))) 3 0 _ ?_
  refine ownCampBounded_uadvDeriveNCond dc lc padding own qa (1587 + (1587 + (1587 + 0))) 3 0 _ ?_
  refine ownCampBounded_progBindDriver6 own (cWdr.canonicalProgram dc lc) _ 1587 (1587 + (1587 + 0)) 3 0 hWdrDepth fun _ => ?_
  refine ⟨0, 1587 + (1587 + 0), by omega, trivial, fun _ => ?_⟩
  refine ownCampBounded_progBindDriver6 own (cDbl.canonicalProgram dc lc) _ 1587 (1587 + 0) 2 0 hDblDepth fun _ => ?_
  refine ⟨0, 1587 + 0, by omega, trivial, fun _ => ?_⟩
  refine ownCampBounded_progBindDriver6 own (cForged.canonicalProgram dc lc) _ 1587 0 1 0 hForgedDepth fun _ => ?_
  exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩

theorem witnessUadvCondOf_within {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (ownDrv : Nat → Unit → AspisRR.Public → Unit → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (ownQ qa : Nat) (req0 : ManySpend.Request) (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit) :
    let preSelect : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preStep : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSelect preStep 4 0 []
      (witnessUadvCondOf ownQ qa req0 cWdr cDbl cForged)
    OwnDriver.Within ownDrv (fullAdv.toOwnDriver4 dc lc padding) qa := by
  intro preSelect preStep fullAdv
  dsimp only [fullAdv, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
    OracleProgramRecording.record, UnifiedAdversary4.toOwnDriver4, UnifiedAdversary4.scriptBindDriver,
    preSelect, preStep, witnessUadvCondOf]
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ _ => ?_⟩
  apply ownDriver_within_uadvAskN dc lc padding _ ownQ qa
  have hD := ownDriver_within_uadvDeriveNCond dc lc padding ownDrv qa 0
    (.submitPool (.done (.terminal cWdr)) (fun _ _ =>
      .submitPool (.done (.terminal cDbl)) (fun _ _ =>
        .submitPool (.done (.terminal cForged)) (fun _ _ => .stop true))))
    (by
      dsimp only [UnifiedAdversary4.toOwnDriver4, UnifiedAdversary4.scriptBindDriver]
      apply ownDriver_within_progBindDriver6
      intro _
      refine ⟨0, 0, by omega, trivial, fun _ => ?_⟩
      apply ownDriver_within_progBindDriver6
      intro _
      refine ⟨0, 0, by omega, trivial, fun _ => ?_⟩
      apply ownDriver_within_progBindDriver6
      intro _
      exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩)
  simpa [Nat.add_zero] using hD

private theorem ownCampBounded_uadvDeriveNCond6 {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (d q sub calls : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnCampBounded own q sub calls ((toOwnDriver6 dc lc padding k).project realKDF)) :
    OwnCampBounded own q sub calls ((toOwnDriver6 dc lc padding (uadvDeriveNCond d k)).project realKDF) := by
  induction d with
  | zero => exact hk
  | succ d ih => exact ih

private theorem ownDriver_within_uadvDeriveNCond6 {W : Type}
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → W → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (d QA : Nat) (k : UnifiedAdversary4 W)
    (hk : OwnDriver.Within own (toOwnDriver6 dc lc padding k) QA) :
    OwnDriver.Within own (toOwnDriver6 dc lc padding (uadvDeriveNCond d k)) (d + QA) := by
  induction d with
  | zero => simpa [uadvDeriveNCond] using hk
  | succ d ih =>
    refine ⟨by omega, fun _ => ?_⟩
    simpa [Nat.succ_add] using ih

/-- 7-round `OwnCampBounded` for `toOwnDriver6` with **ZERO `ProgReadsBounded 1587` hypotheses**
(V7 discharged constructively by `cappedCanonicalProgram_progReadsBounded`). -/
theorem witnessUadvCondOf_ownCampBounded6 {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (ownQ qa work : Nat) (req0 : ManySpend.Request) (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit)
    (hInit0 : ProgReadsBounded 0 (toHonestProg (cInit.canonicalProgram dc lc)))
    (hDep0 : ProgReadsBounded 0 (toHonestProg (cDep.canonicalProgram dc lc)))
    (hCkpt0 : ProgReadsBounded 0 (toHonestProg (cCkpt.canonicalProgram dc lc)))
    (hWorkLe : ownQ + 1587 + 1587 + 1587 ≤ work) :
    let preSelect : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preStep : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSelect preStep 4 0 []
      (witnessUadvCondOf ownQ qa req0 cWdr cDbl cForged)
    OwnCampBounded own work 7 1 ((toOwnDriver6 dc lc padding fullAdv).project realKDF) := by
  intro preSelect preStep fullAdv
  refine ownCampBounded_mono6 own hWorkLe _ ?_
  dsimp only [fullAdv, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
    OracleProgramRecording.record, toOwnDriver6, UnifiedAdversary4.scriptBindDriver,
    preSelect, preStep, witnessUadvCondOf]
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cInit)) _
    0 (ownQ + 1587 + 1587 + 1587) 7 1 (capProg_progReadsBounded_zero _ 1587 _ hInit0) fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cDep)) _
    0 (ownQ + 1587 + 1587 + 1587) 6 1 (capProg_progReadsBounded_zero _ 1587 _ hDep0) fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cCkpt)) _
    0 (ownQ + 1587 + 1587 + 1587) 5 1 (capProg_progReadsBounded_zero _ 1587 _ hCkpt0) fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  rw [← Nat.zero_add (ownQ + 1587 + 1587 + 1587)]
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (uploadProofsCall infra)) _ 0
    (ownQ + 1587 + 1587 + 1587) 4 1
    (capProg_progReadsBounded_zero _ 1587 _ (uploadProofsCall_progReadsBounded_zero infra dc lc)) fun _ => ?_
  refine ⟨0, ownQ + 1587 + 1587 + 1587, by omega, trivial, fun _ => ?_⟩
  intro _rep0
  have hReassoc : ownQ + 1587 + 1587 + 1587 = ownQ + (1587 + (1587 + (1587 + 0))) := by omega
  rw [hReassoc]
  refine ownCampBounded_uadvAskN6 dc lc padding own ownQ (1587 + (1587 + (1587 + 0))) 3 0 _ ?_
  refine ownCampBounded_uadvDeriveNCond6 dc lc padding own qa (1587 + (1587 + (1587 + 0))) 3 0 _ ?_
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cWdr)) _
    1587 (1587 + (1587 + 0)) 3 0 (cappedCanonicalProgram_progReadsBounded dc lc (.terminal cWdr)) fun _ => ?_
  refine ⟨0, 1587 + (1587 + 0), by omega, trivial, fun _ => ?_⟩
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cDbl)) _
    1587 (1587 + 0) 2 0 (cappedCanonicalProgram_progReadsBounded dc lc (.terminal cDbl)) fun _ => ?_
  refine ⟨0, 1587 + 0, by omega, trivial, fun _ => ?_⟩
  refine ownCampBounded_progBindDriver6 own (cappedCanonicalProgram dc lc (.terminal cForged)) _
    1587 0 1 0 (cappedCanonicalProgram_progReadsBounded dc lc (.terminal cForged)) fun _ => ?_
  exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩

theorem witnessUadvCondOf_within6 {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (ownDrv : Nat → Unit → AspisRR.Public → Unit → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (ownQ qa : Nat) (req0 : ManySpend.Request) (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit) :
    let preSelect : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preStep : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSelect preStep 4 0 []
      (witnessUadvCondOf ownQ qa req0 cWdr cDbl cForged)
    OwnDriver.Within ownDrv (toOwnDriver6 dc lc padding fullAdv) qa := by
  intro preSelect preStep fullAdv
  dsimp only [fullAdv, UnifiedAdversary4.withPreHistory, UnifiedAdversary4.bindV8,
    OracleProgramRecording.record, toOwnDriver6, UnifiedAdversary4.scriptBindDriver,
    preSelect, preStep, witnessUadvCondOf]
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ => ?_⟩
  apply ownDriver_within_progBindDriver6
  intro _
  refine ⟨0, qa, by omega, trivial, fun _ _ => ?_⟩
  apply ownDriver_within_uadvAskN6 dc lc padding _ ownQ qa
  have hD := ownDriver_within_uadvDeriveNCond6 dc lc padding ownDrv qa 0
    (.submitPool (.done (.terminal cWdr)) (fun _ _ =>
      .submitPool (.done (.terminal cDbl)) (fun _ _ =>
        .submitPool (.done (.terminal cForged)) (fun _ _ => .stop true))))
    (by
      dsimp only [toOwnDriver6, UnifiedAdversary4.scriptBindDriver]
      apply ownDriver_within_progBindDriver6
      intro _
      refine ⟨0, 0, by omega, trivial, fun _ => ?_⟩
      apply ownDriver_within_progBindDriver6
      intro _
      refine ⟨0, 0, by omega, trivial, fun _ => ?_⟩
      apply ownDriver_within_progBindDriver6
      intro _
      exact ⟨0, 0, by omega, trivial, fun _ => trivial⟩)
  simpa [Nat.add_zero] using hD

theorem witnessUadvCond_strict_query_lower_bounds
    (dc : DataCells) (lc : LamportCells) (padding : EntryContext)
    (ownDrv : Nat → Unit → AspisRR.Public → Unit → AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI))
    (req0 : ManySpend.Request) (cWdr cDbl cForged : TerminalCall Unit) :
    let own := fun o c x w => (ownDrv o c x w).sha realKDF
    ¬ OwnCampBounded own (realisticOwnQ9 - 1) 7 1
        (((witnessUadvCond req0 cWdr cDbl cForged).toOwnDriver4 dc lc padding).project realKDF) ∧
    ¬ OwnDriver.Within ownDrv ((witnessUadvCond req0 cWdr cDbl cForged).toOwnDriver4 dc lc padding) 15 ∧
    ¬ OwnDriver.Within ownDrv ((witnessUadvCond req0 cWdr cDbl cForged).toOwnDriver4 dc lc padding) 0 := by
  intro own
  have hOwnPos : 0 < realisticOwnQ9 := by
    unfold realisticOwnQ9; rw [honestCallShaCap_eq]; decide
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hTail := h none
    exact not_ownCampBounded_uadvAskN_lt dc lc padding own realisticOwnQ9 (realisticOwnQ9 - 1) 7 0 _
      (by omega) hTail
  · intro h
    have hTail := h none
    exact not_ownDriver_within_uadvAskN_of_not dc lc padding ownDrv realisticOwnQ9 15 _
      (not_ownDriver_within_uadvDeriveNCond_lt dc lc padding ownDrv realisticB6QA9 15 _ (by unfold realisticB6QA9; decide))
      hTail
  · intro h
    have hTail := h none
    exact not_ownDriver_within_uadvAskN_of_not dc lc padding ownDrv realisticOwnQ9 0 _
      (not_ownDriver_within_uadvDeriveNCond_lt dc lc padding ownDrv realisticB6QA9 0 _ (by unfold realisticB6QA9; decide))
      hTail

private theorem replayToNextPoolCall4_uadvAskNCond_val {UA W : Type} {nCalls : Nat}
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

private theorem replayToNextPoolCall4_uadvDeriveNCond_val {UA W : Type} {nCalls : Nat}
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
      base program seeds rc own otherProgId hist (uadvDeriveNCond d k) prior callIdx idx ownIdx stM u)).2 =
    (eval H (UnifiedAdversary4.replayToNextPoolCall4 schedule hnonempty rngCap aC ioOk ioNext
      base program seeds rc own otherProgId hist k prior callIdx idx ownIdx stM u)).2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [uadvDeriveNCond, UnifiedAdversary4.replayToNextPoolCall4]
    exact ih

private theorem canonicalShaCampaign_step_evalCond {S : Type} (dc : DataCells) (lc : LamportCells)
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
  rw [hPair]; dsimp only
  rw [eval_bind, OracleProgramRecording.eval_record]
  dsimp only; rw [eval_bind]; dsimp only
  simp only [eval]
  rw [(ShaCall.canonicalProgram_spec dc lc H c).1]

theorem driver_sevenRoundCondOf_visible {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells)
    (sched : List CompiledPayment) (hpos : 0 < sched.length)
    (rngCap : Nat → Nat) (aC : Nat)
    (base program : Fin 1 → State) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (ownQ qa : Nat) (req0 : ManySpend.Request) (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit)
    (H : Bytes → State) :
    let preSel : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preSt : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSel preSt 4 0 []
      (witnessUadvCondOf ownQ qa req0 cWdr cDbl cForged)
    let sel := UnifiedAdversary4.select4 sched hpos rngCap aC (fun _ => true) (fun _ => ())
      base program seeds rc own otherProgId () fullAdv
    let drv := canonicalShaCampaign dc lc sel UnifiedAdversary4.step4 (4 + 3) [] []
    ∃ own0 own1 own2 own3 own4 own5 own6,
      (eval H drv).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩,
        ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own4⟩,
        ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, own5⟩,
        ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, own6⟩ ] := by
  intro preSel preSt fullAdv sel drv
  have hS0 : ∀ hist, (eval H (sel [] hist)).2 = .terminal cInit := fun _ => rfl
  have hS1 : ∀ p0 hist, (eval H (sel [p0] hist)).2 = .terminal cDep := by
    intro p0 _; rcases p0 with ⟨c0, a0⟩; rfl
  have hS2 : ∀ p0 p1 hist, (eval H (sel [p0, p1] hist)).2 = .terminal cCkpt := by
    intro p0 p1 _; rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rfl
  have hS3 : ∀ p0 p1 p2 hist, (eval H (sel [p0, p1, p2] hist)).2 = uploadProofsCall infra := by
    intro p0 p1 p2 _; rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rcases p2 with ⟨c2, a2⟩; rfl
  have hS4 : ∀ p0 p1 p2 p3 hist, (eval H (sel [p0, p1, p2, p3] hist)).2 = .terminal cWdr := by
    intro p0 p1 p2 p3 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rcases p2 with ⟨c2, a2⟩; rcases p3 with ⟨c3, a3⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadvCondOf]
    simp only [Nat.zero_add]
    dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4]
    rw [eval_bind]; dsimp only
    rw [replayToNextPoolCall4_uadvAskNCond_val, replayToNextPoolCall4_uadvDeriveNCond_val]
    rfl
  have hS5 : ∀ p0 p1 p2 p3 p4 hist, (eval H (sel [p0, p1, p2, p3, p4] hist)).2 = .terminal cDbl := by
    intro p0 p1 p2 p3 p4 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rcases p2 with ⟨c2, a2⟩
    rcases p3 with ⟨c3, a3⟩; rcases p4 with ⟨c4, a4⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadvCondOf]
    simp only [Nat.zero_add]
    dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4]
    rw [eval_bind]; dsimp only
    rw [replayToNextPoolCall4_uadvAskNCond_val, replayToNextPoolCall4_uadvDeriveNCond_val]
    rfl
  have hS6 : ∀ p0 p1 p2 p3 p4 p5 hist, (eval H (sel [p0, p1, p2, p3, p4, p5] hist)).2 = .terminal cForged := by
    intro p0 p1 p2 p3 p4 p5 hist
    rcases p0 with ⟨c0, a0⟩; rcases p1 with ⟨c1, a1⟩; rcases p2 with ⟨c2, a2⟩
    rcases p3 with ⟨c3, a3⟩; rcases p4 with ⟨c4, a4⟩; rcases p5 with ⟨c5, a5⟩
    dsimp only [sel, UnifiedAdversary4.select4, fullAdv, UnifiedAdversary4.withPreHistory,
      preSel, preSt, UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4, witnessUadvCondOf]
    simp only [Nat.zero_add]
    dsimp only [UnifiedAdversary4.bindV8, OracleProgramRecording.record,
      UnifiedAdversary4.replayToNextPoolCall4]
    rw [eval_bind]; dsimp only
    rw [replayToNextPoolCall4_uadvAskNCond_val, replayToNextPoolCall4_uadvDeriveNCond_val]
    rfl
  dsimp only [drv]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 6 [] [] (.terminal cInit) (hS0 _)]
  dsimp only [UnifiedAdversary4.step4, List.nil_append]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 5 _ _ (.terminal cDep) (hS1 _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 4 _ _ (.terminal cCkpt) (hS2 _ _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 3 _ _ (uploadProofsCall infra) (hS3 _ _ _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 2 _ _ (.terminal cWdr) (hS4 _ _ _ _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 1 _ _ (.terminal cDbl) (hS5 _ _ _ _ _ _)]
  dsimp only [UnifiedAdversary4.step4, List.cons_append, List.nil_append]
  rw [canonicalShaCampaign_step_evalCond dc lc sel UnifiedAdversary4.step4 H 0 _ _ (.terminal cForged) (hS6 _ _ _ _ _ _ _)]
  simp only [canonicalShaCampaign, eval, List.map_cons, List.map_nil, ShaFrame.visible]
  exact ⟨_, _, _, _, _, _, _, rfl⟩

theorem driver_sevenRoundCond_visible {ks : PoolWitnessKeys6} (infra : VerifierInfraDeploy ks)
    (dc : DataCells) (lc : LamportCells)
    (sched : List CompiledPayment) (hpos : 0 < sched.length)
    (rngCap : Nat → Nat) (aC : Nat)
    (base program : Fin 1 → State) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50)
    (own : Nat → Unit → AspisRR.Public → Unit → HonestCall.Program Bytes State (Reply WireI))
    (otherProgId : solana_pubkey.Pubkey)
    (req0 : ManySpend.Request) (cInit cDep cCkpt cWdr cDbl cForged : TerminalCall Unit)
    (H : Bytes → State) :
    let preSel : Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preSt : Nat → (c : ShaCall Unit) → c.Answer → Nat := fun s _ _ => s + 1
    let fullAdv := UnifiedAdversary4.withPreHistory preSel preSt 4 0 [] (witnessUadvCond req0 cWdr cDbl cForged)
    let sel := UnifiedAdversary4.select4 sched hpos rngCap aC (fun _ => true) (fun _ => ())
      base program seeds rc own otherProgId () fullAdv
    let drv := canonicalShaCampaign dc lc sel UnifiedAdversary4.step4 (4 + 3) [] []
    ∃ own0 own1 own2 own3 own4 own5 own6,
      (eval H drv).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩,
        ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own4⟩,
        ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, own5⟩,
        ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, own6⟩ ] :=
  driver_sevenRoundCondOf_visible infra dc lc sched hpos rngCap aC base program seeds rc own otherProgId
    realisticOwnQ9 realisticB6QA9 req0 cInit cDep cCkpt cWdr cDbl cForged H

/-! ## 3. Symbolic Support Positivity for `uploadOracleLaw`, `uploadSeedLaw`, and `unifiedSeedMass` -/

private theorem list_sum_map_pos_of_pos_b6 {α : Type} (l : List α) (w : α → ℚ) (f : α → ℚ)
    (hNonneg : ∀ x ∈ l, 0 ≤ w x)
    (hSumPos : 0 < (l.map w).sum)
    (hPos : ∀ x ∈ l, 0 < f x) :
    0 < (l.map (fun x => w x * f x)).sum := by
  induction l with
  | nil => simp at hSumPos
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons] at hSumPos ⊢
    have hwa : 0 ≤ w a := hNonneg a List.mem_cons_self
    have hfa : 0 < f a := hPos a List.mem_cons_self
    have hxsNonneg : ∀ x ∈ xs, 0 ≤ w x := fun x hx => hNonneg x (List.mem_cons_of_mem a hx)
    have hxsPos : ∀ x ∈ xs, 0 < f x := fun x hx => hPos x (List.mem_cons_of_mem a hx)
    have hxsSumNonneg : 0 ≤ (xs.map (fun x => w x * f x)).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hxsNonneg x hx) (le_of_lt (hxsPos x hx))
    rcases lt_or_eq_of_le hwa with hwaPos | hwaZero
    · exact add_pos_of_pos_of_nonneg (mul_pos hwaPos hfa) hxsSumNonneg
    · have hxsSumPos : 0 < (xs.map w).sum := by linarith
      rw [← hwaZero, zero_mul, zero_add]
      exact ih hxsNonneg hxsSumPos hxsPos

private theorem expectation_pos_of_pos_b6 {T : Type} (law : Law T) (f : T → ℚ)
    (hPos : ∀ t, 0 < f t) : 0 < expectation law f := by
  unfold expectation listExpect
  exact list_sum_map_pos_of_pos_b6 law.weights Prod.snd (fun p => f p.1)
    (fun p hp => law.nonnegative p hp) (by rw [law.normalized]; norm_num) (fun p _ => hPos p.1)

private theorem tableLawExp_pos_of_pos_b6 {T : Type} (law : Law T) (g : T → ℚ)
    (hPos : ∀ t, 0 < g t) : 0 < ManySpend.RrFinalM2.tableLawExp law g := by
  unfold ManySpend.RrFinalM2.tableLawExp
  exact list_sum_map_pos_of_pos_b6 law.weights Prod.snd (fun p => g p.1)
    (fun p hp => law.nonnegative p hp) (by rw [law.normalized]; norm_num) (fun p _ => hPos p.1)

/-- For ANY domain `D`, oracle `H0`, and seeds, `H0` lies strictly in the support of
`uploadOracleLaw D H0 base program seeds` (`0 < mass (fun H => H = H0)`). -/
theorem uploadOracleLaw_H0_pos {n : Nat}
    (D : Finset Bytes) (H0 : Bytes → State)
    (base program : Fin n → State) (seeds : Fin n → Fin 8 → Seed32) :
    0 < (uploadOracleLaw D H0 base program seeds).mass (fun H => H = H0) := by
  rw [mass_expectation, uploadOracleLaw, expectation_push, expectation_uniform]
  unfold PTOP.PrivacyGame.average
  let S := D ∪ cwsSet base program seeds
  let tbl0 : ↥S → State := fun q => H0 q.val
  have hExt0 : extendTable S H0 tbl0 = H0 := by
    funext q
    unfold extendTable
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceDIte, tbl0]
    · simp only [hq, ↓reduceDIte]
  have hCardPos : (0 : ℚ) < (Fintype.card (↥S → State) : ℚ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨tbl0⟩
  have hSumPos : (0 : ℚ) < ∑ tbl : ↥S → State,
      T1AssemblyPivot.indicator (extendTable S H0 tbl = H0) := by
    have hMem : tbl0 ∈ (Finset.univ : Finset (↥S → State)) := Finset.mem_univ tbl0
    have hGe := Finset.single_le_sum (s := (Finset.univ : Finset (↥S → State)))
      (f := fun tbl => T1AssemblyPivot.indicator (extendTable S H0 tbl = H0))
      (fun tbl _ => by
        unfold T1AssemblyPivot.indicator
        split <;> norm_num) hMem
    have hOne : T1AssemblyPivot.indicator (extendTable S H0 tbl0 = H0) = 1 := by
      unfold T1AssemblyPivot.indicator
      simp [hExt0]
    linarith
  exact div_pos hSumPos hCardPos

/-- Whenever `rest.outside = H0`, the fixed oracle `H0` has strictly positive probability mass in
`uploadSeedLaw P D n rest base program`. -/
theorem uploadSeedLaw_H0_pos
    {F_f E_f : Type} [Field F_f] [Field E_f] [Fintype F_f] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F_f E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State) (H0 : Bytes → State)
    (hOut : rest.outside = H0) :
    0 < (uploadSeedLaw P D n rest base program).mass (fun x => x.2.2.oracle = H0) := by
  rw [mass_expectation, uploadSeedLaw, expectation_bind]
  apply expectation_pos_of_pos_b6
  intro seeds
  rw [expectation_bind, hOut]
  have hPush : ∀ H : Bytes → State,
      expectation (push (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) n)
        (fun rc => (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)))
        (fun x => T1AssemblyPivot.indicator (x.2.2.oracle = H0)) =
      T1AssemblyPivot.indicator (H = H0) := by
    intro H
    rw [expectation_push]
    have hOr : ∀ rc, (drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc).oracle = H :=
      fun _ => rfl
    simp only [hOr]
    exact ManySpend.FiniteLaw.expectation_const _ _
  have hEq : (fun H => expectation (push (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) n)
        (fun rc => (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc)))
        (fun x => T1AssemblyPivot.indicator (x.2.2.oracle = H0))) =
      (fun H => T1AssemblyPivot.indicator (H = H0)) := funext hPush
  rw [hEq, ← mass_expectation]
  exact uploadOracleLaw_H0_pos D H0 base program seeds

/-- Whenever `∀ i, (rest i).outside = H0`, the event `x.2.2.oracle = H0` has strictly positive
probability mass under `unifiedSeedMass`. -/
theorem unifiedSeedMass_H0_pos
    {I : Type} {F_f E_f : Type} [Field F_f] [Field E_f] [Fintype F_f] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : I → Nat}
    (P : ∀ i : I, Fin (m i) → V1Close.PublicProtocol pivot F_f E_f)
    (D : Finset Bytes) (n : Nat) (Phi : Law I)
    (rest : ∀ i : I, MultiCampaign.Rest (P i))
    (base program : I → Fin n → State) (H0 : Bytes → State)
    (hOut : ∀ i, (rest i).outside = H0) :
    0 < unifiedSeedMass n Phi (fun i => uploadSeedLaw (P i) D n (rest i) (base i) (program i))
      (fun _ x _ => x.2.2.oracle = H0) := by
  unfold unifiedSeedMass
  apply tableLawExp_pos_of_pos_b6
  intro i
  unfold AspisV8R19.OracleResampling.mean
  have hConst : (∑ _coins : GSConcreteByteDecoderBank.RawCoins,
      (uploadSeedLaw (P i) D n (rest i) (base i) (program i)).mass (fun x => x.2.2.oracle = H0)) =
      (Fintype.card GSConcreteByteDecoderBank.RawCoins : ℚ) *
      (uploadSeedLaw (P i) D n (rest i) (base i) (program i)).mass (fun x => x.2.2.oracle = H0) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hConst]
  have hCardPos : (0 : ℚ) < (Fintype.card GSConcreteByteDecoderBank.RawCoins : ℚ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  rw [mul_div_cancel_left₀ _ (ne_of_gt hCardPos)]
  exact uploadSeedLaw_H0_pos (P i) D n (rest i) (base i) (program i) H0 (hOut i)

/-! ## 3b. B12-1: Obstruction for `StdRows3` Opaque `ProverAspis` Externals (Required by Headline `hreturned`) -/

/-- **B12-1 `StdRows3` Obstruction**:
`theoremB5_inMemory`, `theoremB6_unified`, and `theoremB6_inMemory` carry the universal headline
premise `hreturned : ∀ i, inSupp i → ∀ j, I3.CompileReturn32 ...` (`E2ETheoremB6.lean:278-279`,
`:562`), which requires `compile_pool_v1_pair_forest_withdrawal_merged_c1_v1` to succeed across all
keys in `Phi_ideal`'s support. That compiled Rust function calls three opaque `ProverAspis` slice
externals (`Iter::all`, `Iter::any`, `Slice::chunks`/`Chunks::next`) unconstrained by `theoremB6_*`'s
23 prover rows (`StdRows3.platform` is already discharged by `platformWord_holds`).
Proves:
1. `RowsOver` is satisfiable (inhabited at ordinary Lean functions), AND
2. Replacing ANY of the three opaque slice externals (`all`, `any`, or `chunks`/`next`) by a panicking
   implementation (`Result.fail .panic`) refutes `RowsOver` — so `StdRows3` cannot be derived in Lean
   without axioms/hypotheses constraining those three opaque `ProverAspis` externals. -/
theorem stdRows3_opaque_externals_obstruction :
    (¬ PTOP.R2L.Inhab3.RowsOver System.Platform.numBits
        (fun _ _ _ => Result.fail .panic)
        (fun _ it _ => ok (false, it))
        Unit (fun _ _ => ok ()) (fun _ => ok (none, ()))) ∧
    (¬ PTOP.R2L.Inhab3.RowsOver System.Platform.numBits
        (fun _ it _ => ok (true, it))
        (fun _ _ _ => Result.fail .panic)
        Unit (fun _ _ => ok ()) (fun _ => ok (none, ()))) ∧
    (¬ PTOP.R2L.Inhab3.RowsOver System.Platform.numBits
        (fun _ it _ => ok (true, it))
        (fun _ it _ => ok (false, it))
        Unit (fun _ _ => Result.fail .panic) (fun _ => Result.fail .panic)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let instT : core.ops.function.FnMut Unit Unit Bool :=
      ⟨⟨fun _ _ => ok true⟩, fun _ _ => ok (true, ())⟩
    let sEmpty : Slice Unit := Slice.from [] (by decide)
    obtain ⟨_, hEq⟩ := h.iterAll instT sEmpty () (fun _ _ => rfl)
    have hM := congrArg Result.match hEq
    cases hM
  · intro h
    let instF : core.ops.function.FnMut Unit Unit Bool :=
      ⟨⟨fun _ _ => ok false⟩, fun _ _ => ok (false, ())⟩
    let sEmpty : Slice Unit := Slice.from [] (by decide)
    obtain ⟨_, hEq⟩ := h.iterAny instF sEmpty () (fun _ _ => rfl)
    have hM := congrArg Result.match hEq
    cases hM
  · intro h
    let z : ProverAspis.aspis_core.field.M31 := 0#u32
    let s16 : Slice ProverAspis.aspis_core.field.M31 :=
      Array.to_slice (Array.make 16#usize (List.replicate 16 z) rfl)
    obtain ⟨_, _, _, _, _, _, hEq, _⟩ := h.chunks16 s16 (by simp [s16, Array.to_slice])
    have hM := congrArg Result.match hEq
    cases hM

end AspisE2E.TheoremB6ConditionalNonVacuity
