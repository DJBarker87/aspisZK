import AspisHonestConcreteAttemptW17
import AspisCompleteV2GuardExtra
import CausalAttempt7

/-! G32, part 1 (3 December 2026): Generic core of `wAttemptFull` parameterized by
`RealGuardSuite` (instantiated in `AspisHonestConcreteFullCompleteG32` with the real pin3
guards `PTOP.GuardModel.early16`, `PTOP.GuardModel.earlySearch`,
`ManySpend.Quick.realModelTraceGuard`, `ManySpend.Quick.realModelGuard4`, and
`ManySpend.Quick.realModelNonDegenerateCheck`). Keeps `QuickRealSatisfier` out of the
proof-heavy modules so peak RSS stays well below the 8 GiB cap. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteFullG32
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open PVSim.Round23.Provenance
open AspisRR.Repaired
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestConcreteAttemptW17
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### 1. Sampler exhaustion, guard suite, and challenge conversions -/

/-- Coin-derivation exhaustion verdicts for the two pre-transcript samplers
(`prover.rs:297` mask material sampler and `prover.rs:303` zero-factor `d` sampler). -/
structure MaskSamplers where
  maskExhausted : Bytes → Fin 8 → Bool
  dExhausted : Bytes → Fin 8 → Bool

/-- Callback bundle for the five `GuardModel` / `QuickRealSatisfier` checks.
Instantiated in `AspisHonestConcreteFullCompleteG32` with the real `pin3` guards. -/
structure RealGuardSuite where
  early16Ok : PVSim.Causal.PublicChallenges7 → Bool
  earlySearchOk : PVSim.Causal.PublicChallenges7 → Bool
  traceGuardOk : PVSim.Causal.PublicChallenges7 → Bool
  guard4Ok : PVSim.Causal.PublicChallenges7 → Bool
  nonDegenerateOk : PVSim.Causal.PublicChallenges7 → Bool

/-- Convert an `M31Exact` residue to `PVSim.Causal.F4` (`Fin 2147483647`). -/
def f4OfM31 (x : M31Exact) : PVSim.Causal.F4 :=
  ⟨x.val, ZMod.val_lt x⟩

/-- Convert a `QM31Exact` element to `PVSim.Causal.Q4` (`Fin 4 → F4`). -/
def q4OfQM31Exact (q : QM31Exact) : PVSim.Causal.Q4 :=
  ![f4OfM31 q.re.re, f4OfM31 q.re.im, f4OfM31 q.im.re, f4OfM31 q.im.im]

/-- Convert a `QM31Exact` element to `FieldInstance54.QM31` (matching `ExtraFullRank`). -/
def qm31OfQM31Exact (q : QM31Exact) : FieldInstance54.QM31 :=
  ⟨⟨(q.re.re.val : FieldInstance54.M31), (q.re.im.val : FieldInstance54.M31)⟩,
   ⟨(q.im.re.val : FieldInstance54.M31), (q.im.im.val : FieldInstance54.M31)⟩⟩

/-- Convert a `WideExact` element to `PVSim.Causal.E5` (`Fin 8 → F4`). -/
def e5OfWideExact (z : WideExact) : PVSim.Causal.E5 :=
  ![f4OfM31 z.re.re.re, f4OfM31 z.re.re.im, f4OfM31 z.re.im.re, f4OfM31 z.re.im.im,
    f4OfM31 z.im.re.re, f4OfM31 z.im.re.im, f4OfM31 z.im.im.re, f4OfM31 z.im.im.im]

/-- Extract the `k`-th circle point (`k = 0` for `z0` at row 25, `k = 1` for `z1` at row 26)
from a transcript prefix as `PVSim.Causal.Circle4`. -/
def circle4OfPrefix (P : LiteralTranscript.Prefix) (k : Fin 2) : PVSim.Causal.Circle4 :=
  let pt := (HonestOpeningRows.circles (readChal P 25) (readChal P 26) k).val
  (q4OfQM31Exact (PayloadW10.unlift pt.1), q4OfQM31Exact (PayloadW10.unlift pt.2))

/-- Public challenges available immediately after sumcheck round 9 (row 24, prefix `P25`). -/
def chEarlyOfPrefix (P : LiteralTranscript.Prefix) : PVSim.Causal.PublicChallenges7 where
  lambda := q4OfQM31Exact (PayloadW10.unlift (readChal P 0))
  chi := q4OfQM31Exact (PayloadW10.unlift (readChal P 1))
  later := List.ofFn (fun i : Fin 13 => q4OfQM31Exact (PayloadW10.unlift (readChal P (2 + i.val))))
  alpha := List.ofFn (fun i : Fin 10 => q4OfQM31Exact (PayloadW10.unlift (readChal P (15 + i.val))))
  z0 := (fun _ => 0, fun _ => 0)
  z1 := (fun _ => 0, fun _ => 0)
  gamma := fun _ => 0
  kappa := fun _ => 0
  alpha0 := fun _ => 0
  alpha1 := fun _ => 0
  queries := []
  rho := fun _ => 0

/-- Complete public challenges available after row 32 (`rho`, prefix `P33`) and row-31 queries `q`. -/
def chFullOfPrefix (P : LiteralTranscript.Prefix) (q : Fin 22 → Fin 262144) :
    PVSim.Causal.PublicChallenges7 where
  lambda := q4OfQM31Exact (PayloadW10.unlift (readChal P 0))
  chi := q4OfQM31Exact (PayloadW10.unlift (readChal P 1))
  later := List.ofFn (fun i : Fin 13 => q4OfQM31Exact (PayloadW10.unlift (readChal P (2 + i.val))))
  alpha := List.ofFn (fun i : Fin 10 => q4OfQM31Exact (PayloadW10.unlift (readChal P (15 + i.val))))
  z0 := circle4OfPrefix P 0
  z1 := circle4OfPrefix P 1
  gamma := e5OfWideExact (readChal P 27)
  kappa := e5OfWideExact (readChal P 28)
  alpha0 := e5OfWideExact (readChal P 29)
  alpha1 := e5OfWideExact (readChal P 30)
  queries := List.ofFn (fun i : Fin 22 => (q i).val)
  rho := q4OfQM31Exact (PayloadW10.unlift (readChal P 32))

/-! ### 2. Named per-attempt refusal events (11 checks in Rust execution order) -/

/-- Check 1 (`prover.rs:297`): mask material sampler exhausted. -/
def RefusedMaskSampler (ms : MaskSamplers) (coins : Bytes) (k : Fin 8) : Prop :=
  ms.maskExhausted coins k = true

/-- Check 2 (`prover.rs:303`): zero-factor `d` sampler exhausted. -/
def RefusedDSampler (ms : MaskSamplers) (coins : Bytes) (k : Fin 8) : Prop :=
  ms.dExhausted coins k = true

/-- Check 3 (`host_semantic.rs:488-489`): LogUp pole test at rows 0–1 (`lambda`, `chi`). -/
def RefusedPoleTest (T : R0P.Trace HonestSpend.M31) (lam chi : QM31Exact) : Prop :=
  ¬ HonestCopyHelper.OffPole lam chi (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T)

/-- Check 4 (`host_sumcheck.rs:315`, `prover.rs:1430`): `extra_mask_full_rank(alpha[8], alpha[9])`. -/
def RefusedExtraMaskFullRank (P : LiteralTranscript.Prefix) : Prop :=
  ¬ AspisRefine.CompleteV2Guard.ExtraFullRank
      (qm31OfQM31Exact (PayloadW10.unlift (readChal P 23)))
      (qm31OfQM31Exact (PayloadW10.unlift (readChal P 24)))

/-- Check 5 (`host_sumcheck.rs:315`, `prover.rs:1430`): `trace_guard_early16(alpha)`. -/
def RefusedTraceGuardEarly16Gen (gs : RealGuardSuite) (P : LiteralTranscript.Prefix) : Prop :=
  gs.early16Ok (chEarlyOfPrefix P) = false

/-- Check 6 (`host_sumcheck.rs:315`, `prover.rs:1430`): `guard3::round_guard3(alpha)`. -/
def RefusedRoundGuard3Gen (gs : RealGuardSuite) (P : LiteralTranscript.Prefix) : Prop :=
  gs.earlySearchOk (chEarlyOfPrefix P) = false

/-- Check 7 (`host_semantic.rs:403-404`): `z0 == z1` (`EqualCirclePoints`) after rows 25–26. -/
def RefusedEqualCirclePoints (P : LiteralTranscript.Prefix) : Prop :=
  HonestOpeningRows.circles (readChal P 25) (readChal P 26) 0 =
    HonestOpeningRows.circles (readChal P 25) (readChal P 26) 1

/-- Check 8 (`prover.rs:469`): row-31 query sampler refusal (`Error::Transcript`). -/
def RefusedRow31Sampler (ch31 : LiteralTranscript.Challenge) : Prop :=
  CompleteV2Row8.Row31Refused ch31.1

/-- Check 9 (`prover.rs:469`, `1662`): `trace_guard`. -/
def RefusedTraceGuardGen (gs : RealGuardSuite) (P : LiteralTranscript.Prefix)
    (q : Fin 22 → Fin 262144) : Prop :=
  gs.traceGuardOk (chFullOfPrefix P q) = false

/-- Check 10 (`prover.rs:470`): `guard4::check`. -/
def RefusedGuard4Gen (gs : RealGuardSuite) (P : LiteralTranscript.Prefix)
    (q : Fin 22 → Fin 262144) : Prop :=
  gs.guard4Ok (chFullOfPrefix P q) = false

/-- Check 11 (`prover.rs:471-475`, `774-780`): `public_check` / `NonDegenerateCheck`. -/
def RefusedNonDegenerateCheckGen (gs : RealGuardSuite) (P : LiteralTranscript.Prefix)
    (q : Fin 22 → Fin 262144) : Prop :=
  gs.nonDegenerateOk (chFullOfPrefix P q) = false

/-! ### 3. Split of Phase 2a at round 9 (row 24) and circle points (row 26) -/

/-- Default audit record for ill-typed `(pub, w)` outside `WalletHonest20`. -/
def defaultAuditFull (w : AspisRR.Witness) : CompleteV2.Attempt CompilationW15 :=
  ⟨({ variant := .privateTransfer, pool := [], deploymentDomain := [],
      anchor := fun _ => 0, nullifier := fun _ => 0, assetId := 0,
      recipient := none, destination := none, change := fun _ => 0,
      withdrawalAmount := none, nextPairIndex := 0,
      snapshotFrontier := fun _ _ => 0, nextRoot := fun _ => 0,
      nextFrontier := fun _ _ => 0, fee_amount := 0,
      fee_payout_token_account := fun _ => 0, delivery_digest := fun _ => 0,
      anchor_sequence := 0 }, w),
   ⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- Phase 2a, part 1: commit Tree 1 (C2) and run semantic rows 2..24 (ending at `P25`). -/
def wAttemptPhase2aSem
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (pub : AspisRR.Public) (k : Nat) (sw : SourcePubWitness x w)
    (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 : State) (P2 : LiteralTranscript.Prefix) :
    Program Bytes State (State × LiteralTranscript.C2Word × LiteralTranscript.Prefix × List SEvent) :=
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let c2w := c2RuleOfR gCol reg sorted padQ P2
  let c2D := HonestWordPacking.c2 c2w
  bind (commitFullTreeProg AspisRR.RoundKS23.node pub ⟨k, 1⟩ .C2 0xf1
      (fun i => encodeC2 (c2D i)) (salts 1)) fun t1 =>
    let r1 := t1.1
    let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C gCol dCol reg sorted padQ checks r1
    bind (semRowsProg pub r0 c1w c2w semR 2 23 P2) fun semRes =>
      Program.done (r1, c2w, semRes.1, t1.2 ++ semRes.2)

/-- Phase 2a, part 2: run circle rows 25 and 26 (ending at `P27`). -/
def wAttemptPhase2aCircle
    (pub : AspisRR.Public)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact)
    (P25 : LiteralTranscript.Prefix) :
    Program Bytes State (LiteralTranscript.Prefix × List SEvent) :=
  let open0 := openRuleOfRoot2 C gCol dCol reg sorted padQ 0
  let r25 := (open0 P25).row25
  bind (plainSemRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P25))
      25 (CircleRecordCodec.tag 0) (SelectedFieldSequenceCodec.encodeLow r25)) fun res25 =>
    let P26 := P25.ext (.payload (CircleRecordCodec.message r25)) res25.1
    let r26 := (open0 P26).row26
    bind (reseedSemRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P26))
        (CircleRecordCodec.tag 1) (SelectedFieldSequenceCodec.encodeLow r26)) fun res26 =>
      let P27 := P26.ext (.payload (CircleRecordCodec.message r26)) res26.1
      Program.done (P27, res25.2 ++ res26.2)

/-- Phase 2a, part 3: run opening rows 27, 28, 29 (ending at `P30`). -/
def wAttemptPhase2aOpen
    (pub : AspisRR.Public)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact)
    (P27 : LiteralTranscript.Prefix) :
    Program Bytes State (LiteralTranscript.Prefix × List SEvent) :=
  let open0 := openRuleOfRoot2 C gCol dCol reg sorted padQ 0
  let r27 := (open0 P27).row27
  bind (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P27))
      27 (OpeningRecordCodec.encodePayload .gamma r27)) fun res27 =>
    let P28 := P27.ext (.payload (OpeningRecordCodec.message r27)) res27.1
    let r28 := (open0 P28).row28
    bind (plainOpenRowProg AspisRR.RoundKS23.node pub
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P28))
        28 (OpeningRecordCodec.encodePayload .kappa r28)) fun res28 =>
      let P29 := P28.ext (.payload (OpeningRecordCodec.message r28)) res28.1
      let r29 := (open0 P29).row29
      bind (plainOpenRowProg AspisRR.RoundKS23.node pub
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P29))
          29 (OpeningRecordCodec.encodePayload .first r29)) fun res29 =>
        let P30 := P29.ext (.payload (OpeningRecordCodec.message r29)) res29.1
        Program.done (P30, res27.2 ++ res28.2 ++ res29.2)

private theorem eval_done_g32 {α : Type} (H : Bytes → State) (a : α) :
    eval H (Program.done a) = ([], a) := rfl

/-! ### 4. Phase 3 with `traceGuard`, `guard4`, and `NonDegenerateCheck` after row 32 -/

def wAttemptPhase3FullGen
    {x : R0P.Public SemanticPublicWire.M31} {w : SpendRelation.Wspend}
    (slicer : CoinSlicer) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (coins : Bytes)
    (sw : SourcePubWitness x w) (checks : TerminalW10.PublicChecks sw.sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (salts : Nat → Nat → State)
    (r0 r1 r2 : State) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (P32 : LiteralTranscript.Prefix) (evsSoFar : List SEvent)
    (aud : CompleteV2.Attempt CompilationW15) :
    Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
  let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  let c1D := HonestWordPacking.c1 c1w
  let c2D := HonestWordPacking.c2 c2w
  let vD := HonestFoldedPadded.foldedPadded vw
  let semR := semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
    C gCol dCol reg sorted padQ checks r1
  let openR := openRuleOfRoot2 C gCol dCol reg sorted padQ r2
  bind (plainOpenRowProg AspisRR.RoundKS23.node pub
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P32))
      32 (OpeningRecordCodec.encodePayload .rho ())) fun res32 =>
    let P33 := P32.ext (.payload rhoMsg) res32.1
    let evsPre33 := evsSoFar ++ res32.2
    match OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix P33)) with
    | none => Program.done (.rejected evsPre33 aud)
    | some q =>
      if RefusedTraceGuardGen gs P33 q then
        Program.done (.rejected evsPre33 aud)
      else if RefusedGuard4Gen gs P33 q then
        Program.done (.rejected evsPre33 aud)
      else if RefusedNonDegenerateCheckGen gs P33 q then
        Program.done (.rejected evsPre33 aud)
      else
        let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub (evsPre33.flatMap SEvent.erase)
        let n0 := merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
        let n1 := merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
        let n2 := merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD salts q
        let B_ev := baseRuleCausal semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
          (vRuleOfR C gCol dCol reg sorted padQ)
        let pre := preC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
          (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
          (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2
        let semC_ev := semC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
          (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
        let oC_ev := oC semR r0 c1w (c2RuleOfR gCol reg sorted padQ) openR
          (vRuleOfR C gCol dCol reg sorted padQ) H_ev pub
        let rhoV := chalVal res32.1
        let data := dataOf (S0 pre) H_ev pub B_ev oC_ev semR ⟨S0 pre, semC_ev⟩ q
        let F := natVec data.f
        let U := uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)
        let ab33 := (AspisR33.read33 (S0 pre) P33).getD (0, 0)
        let m33 := AspisR33.derived33 (S0 pre) P33
        bind (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P33))
            33 (AspisR33.claimsPayload ab33.1 ab33.2)) fun res33 =>
          let P34 := P33.ext m33 res33.1
          bind (finalRowsProg pub F U 34 6 P34) fun finRes =>
            let evsAll := evsPre33 ++ res33.2 ++ finRes.2
            match reconstructInputW17 slicer pub coins (evsAll.flatMap SEvent.erase) with
            | none => Program.done (.rejected evsAll aud)
            | some (inp, _, _, _) => Program.done (.accepted evsAll aud inp)

/-! ### 5. Full attempt `wAttemptFullGen`, `byteOutputFull`, and 8-attempt provider -/

def wAttemptFullGen
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (k : Nat) :
    Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
  let k8 : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  let rand := slicer.slice coins k8
  bind (prefixProg pub k rand.maskNonce) fun preRes =>
    let evPre := preRes.2.2
    if hvalid : pub.tag = 2 ∧ ∃ x, SemanticPublicWire.parsePublic pub.pubBytes = some x ∧ WalletHonest20 x w then
      let x := Classical.choose hvalid.2
      let hw := (Classical.choose_spec hvalid.2).2
      let sw := chooseSourcePub x w hw
      let T := honestTrace x w hw.1
      let reg := honestReg x T
      let sched := reg.map HelperColumnW8.RLink.row
      let sorted := ActiveW10.schedRows sched
      let checks := PublicW12.publicChecks_of_wallet_w12
        sw.sp x w hw.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
      let C := rustMaskedTrace T rand.m
      let dCol := balancedD rand.dRaw
      let padQ := HonestHelperW2.samplePad rand.padDraws
      let defAud : CompleteV2.Attempt CompilationW15 :=
        ⟨(x, w), R0P.SemSource.qm31Rank.symm 0, R0P.SemSource.qm31Rank.symm 0⟩
      if RefusedMaskSampler ms coins k8 then
        Program.done (.rejected [evPre] defAud)
      else if RefusedDSampler ms coins k8 then
        Program.done (.rejected [evPre] defAud)
      else
        bind (wAttemptPhase1 pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts) fun p1 =>
          let r0 := p1.1
          let P2 := p1.2.1
          let lam := p1.2.2.1
          let chi := p1.2.2.2.1
          let evs1 := evPre :: p1.2.2.2.2
          let aud : CompleteV2.Attempt CompilationW15 :=
            ⟨(x, w), R0P.SemSource.qm31Rank.symm lam, R0P.SemSource.qm31Rank.symm chi⟩
          if RefusedPoleTest T lam chi then
            Program.done (.rejected evs1 aud)
          else
            bind (wAttemptPhase2aSem pub k sw checks C rand.gCol dCol reg sorted padQ rand.salts r0 P2) fun p2s =>
              let r1 := p2s.1
              let c2w := p2s.2.1
              let P25 := p2s.2.2.1
              let evs24 := evs1 ++ p2s.2.2.2
              if RefusedExtraMaskFullRank P25 then
                Program.done (.rejected evs24 aud)
              else if RefusedTraceGuardEarly16Gen gs P25 then
                Program.done (.rejected evs24 aud)
              else if RefusedRoundGuard3Gen gs P25 then
                Program.done (.rejected evs24 aud)
              else
                bind (wAttemptPhase2aCircle pub C rand.gCol dCol reg sorted padQ P25) fun p2c =>
                  let P27 := p2c.1
                  let evs26 := evs24 ++ p2c.2
                  if RefusedEqualCirclePoints P27 then
                    Program.done (.rejected evs26 aud)
                  else
                    bind (wAttemptPhase2aOpen pub C rand.gCol dCol reg sorted padQ P27) fun p2o =>
                      let P30 := p2o.1
                      let evs2a := evs26 ++ p2o.2
                      bind (wAttemptPhase2b pub k C rand.gCol dCol reg sorted padQ rand.salts P30) fun p2b =>
                        let r2 := p2b.1
                        let vw := p2b.2.1
                        let P32 := p2b.2.2.1
                        let ch31 := p2b.2.2.2.1
                        let evs2b := evs2a ++ p2b.2.2.2.2
                        if RefusedRow31Sampler ch31 then
                          Program.done (.rejected evs2b aud)
                        else
                          wAttemptPhase3FullGen slicer gs pub coins sw checks C
                            rand.gCol dCol reg sorted padQ rand.salts r0 r1 r2 c2w vw P32 evs2b aud
    else
      Program.done (.rejected [evPre] (defaultAuditFull w))

/-- Pure erased-event byte output decoder for `honestEventsFullGen`: every early refusal stops
before row 39 (`findRowBytes 39 = none`), so `reconstructInputW17` alone decides acceptance. -/
def byteOutputFull (slicer : CoinSlicer) : ByteOutput :=
  fun pub coins evs =>
    let lastEvs := fromLastDelim isPrefixEvent (evs.flatMap SEvent.erase)
    (reconstructInputW17 slicer pub coins lastEvs).map Prod.fst

theorem output_erase_invariant_full (slicer : CoinSlicer) (pub : AspisRR.Public) (r s : SRun)
    (h : r.erase = s.erase) :
    output (byteOutputFull slicer) pub r = output (byteOutputFull slicer) pub s :=
  output_erase_invariant (fun p c es =>
    let lastEvs := fromLastDelim isPrefixEvent es
    (reconstructInputW17 slicer p c lastEvs).map Prod.fst) pub r s h

/-- Concrete 8-attempt causal honest provider `honestEventsFullGen` built from `wAttemptFullGen`. -/
def honestEventsFullGen
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite) : HonestEvents :=
  fun pub w coins =>
    bind (retryLoopProg (wAttemptFullGen slicer ms gs pub w coins) attemptCap 0)
      fun res => Program.done ⟨coins, res.1, res.2.2⟩

/-- Attempt `k` of `wAttemptFullGen` is refused (returns `.rejected`). -/
def attemptRefusedFullGen
    (slicer : CoinSlicer) (ms : MaskSamplers) (gs : RealGuardSuite)
    (pub : AspisRR.Public) (w : AspisRR.Witness)
    (coins : Bytes) (H : Bytes → State) (k : Nat) : Prop :=
  match (eval H (wAttemptFullGen slicer ms gs pub w coins k)).2 with
  | .accepted _ _ _ => False
  | .rejected _ _ => True

end AspisRefine.HonestConcreteFullG32
end
