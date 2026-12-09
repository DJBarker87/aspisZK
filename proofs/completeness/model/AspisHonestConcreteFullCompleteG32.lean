import AspisHonestConcreteFullSpecG32
import QuickRealSatisfier

/-! G32, part 4 (3 December 2026): Pin3 instantiation of `wAttemptFull`, `honestEventsFull`,
`completeness_wallet_full`, `attemptRefusedFull_iff`, and `failure_iff_all_eight_refused_full`
using the real mathematical guards from `QuickRealSatisfier` (`realModelTraceGuard`,
`realModelGuard4`, `realModelNonDegenerateCheck`) and `PTOP.GuardModel` (`early16`,
`earlySearch`, `ExtraFullRank`). Zero new premises; zero `fun _ => true` guards. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteFullG32
open AspisRefine.Semantic AspisR1 FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortStoredExperimentC4
open PVSim.Round23.Provenance
open AspisRR.Repaired
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.NonVacuityW12 AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14 AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2 AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17 AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestConcreteAttemptW17 AspisRefine.HonestConcreteProviderW17
attribute [local instance] Classical.propDecidable

/-- The real `pin3` guard suite, reusing `ManySpend.Quick.realModelTraceGuard`,
`ManySpend.Quick.realModelGuard4`, `ManySpend.Quick.realModelNonDegenerateCheck`,
`PTOP.GuardModel.early16`, and `PTOP.GuardModel.earlySearch` directly. -/
def realGuardSuite : RealGuardSuite where
  early16Ok := fun ch => decide (PTOP.GuardModel.early16 (ManySpend.Quick.realIssued ch))
  earlySearchOk := fun ch => decide (PTOP.GuardModel.earlySearch (ManySpend.Quick.realIssued ch))
  traceGuardOk := ManySpend.Quick.realModelTraceGuard
  guard4Ok := ManySpend.Quick.realModelGuard4
  nonDegenerateOk := ManySpend.Quick.realModelNonDegenerateCheck

/-- Check 5 (`prover.rs:1430`): `trace_guard_early16(alpha)` on the real `pin3` layout. -/
abbrev RefusedTraceGuardEarly16 (P : LiteralTranscript.Prefix) : Prop :=
  RefusedTraceGuardEarly16Gen realGuardSuite P

/-- Check 6 (`prover.rs:1430`): `guard3::round_guard3(alpha)` on the real `pin3` layout. -/
abbrev RefusedRoundGuard3 (P : LiteralTranscript.Prefix) : Prop :=
  RefusedRoundGuard3Gen realGuardSuite P

/-- Check 9 (`prover.rs:469`, `1662`): `trace_guard` (`ManySpend.Quick.realModelTraceGuard = false`). -/
abbrev RefusedTraceGuard (P : LiteralTranscript.Prefix) (q : Fin 22 → Fin 262144) : Prop :=
  RefusedTraceGuardGen realGuardSuite P q

/-- Check 10 (`prover.rs:470`): `guard4::check` (`ManySpend.Quick.realModelGuard4 = false`). -/
abbrev RefusedGuard4 (P : LiteralTranscript.Prefix) (q : Fin 22 → Fin 262144) : Prop :=
  RefusedGuard4Gen realGuardSuite P q

/-- Check 11 (`prover.rs:471-475`, `774-780`): `public_check` / `NonDegenerateCheck`
(`ManySpend.Quick.realModelNonDegenerateCheck = false`). -/
abbrev RefusedNonDegenerateCheck (P : LiteralTranscript.Prefix) (q : Fin 22 → Fin 262144) : Prop :=
  RefusedNonDegenerateCheckGen realGuardSuite P q

/-- Full honest attempt program `wAttemptFull` on `pin3` with all 11 real prover checks. -/
abbrev wAttemptFull
    (slicer : CoinSlicer) (ms : MaskSamplers) :=
  wAttemptFullGen slicer ms realGuardSuite

/-- Concrete 8-attempt honest provider `honestEventsFull` on `pin3`. -/
abbrev honestEventsFull
    (slicer : CoinSlicer) (ms : MaskSamplers) : HonestEvents :=
  honestEventsFullGen slicer ms realGuardSuite

/-- Per-attempt refusal predicate `attemptRefusedFull` for `wAttemptFull`. -/
abbrev attemptRefusedFull
    (slicer : CoinSlicer) (ms : MaskSamplers) :=
  attemptRefusedFullGen slicer ms realGuardSuite

theorem provider_properties_node_full
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    ProviderPropertiesNode AspisRR.RoundKS23.node
      (honestEventsFull slicer ms)
      (auditW15 decodeAttempt) :=
  provider_properties_node_fullGen slicer ms realGuardSuite decodeAttempt

theorem wAttemptFull_one_prefix
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) (k : Nat) :
    let out := (eval H (wAttemptFull slicer ms pub w coins k)).2
    let evs := match out with | .accepted es _ _ => es | .rejected es _ => es
    (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1 :=
  wAttemptFullGen_one_prefix slicer ms realGuardSuite pub w coins H k

theorem hOut_full
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (pub : AspisRR.Public) (w : AspisRR.Witness)
    (coins : Bytes) (H : Bytes → State) :
    output (byteOutputFull slicer) pub
      (eval H (honestEventsFull slicer ms pub w coins)).2 =
    (eval H (honestEventsFull slicer ms pub w coins)).2.result :=
  hOut_fullGen slicer ms realGuardSuite pub w coins H

theorem wAttemptFull_accepts
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Nat)
    (evs : List SEvent) (aud : CompleteV2.Attempt CompilationW15) (inp : Input)
    (hacc : (eval H (wAttemptFull slicer ms pub w coins k)).2 =
      .accepted evs aud inp) :
    Accepts D H inp :=
  wAttemptFullGen_accepts D slicer ms realGuardSuite
    x w pub htag hpubW hw H coins k evs aud inp hacc

/-- Main theorem (`completeness_wallet_full`): full `CompletenessWallet` on `pin3` with ALL 11
real prover checks, NO acceptance hypothesis, and NO new premise beyond the 3 Aeneas stdlib contracts. -/
theorem completeness_wallet_full
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    CompletenessWallet D
      (honestEventsFull slicer ms)
      (byteOutputFull slicer)
      (auditW15 decodeAttempt)
      refusingW17 :=
  completeness_wallet_fullGen D slicer ms realGuardSuite decodeAttempt

/-- Exact 11-disjunct refusal characterization (`attemptRefusedFull_iff`): attempt `k` of
`wAttemptFull` is refused iff at least one of the 11 named real-prover refusal events occurs. -/
theorem attemptRefusedFull_iff
    (D : LiteralByteProtocol.Decoder)
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (pub : AspisRR.Public)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hw : WalletHonest20 x w)
    (H : Bytes → State) (coins : Bytes) (k : Fin 8) :
    let k8 : Fin 8 := ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
    let rand := slicer.slice coins ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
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
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    let r0 := root0OfN AspisRR.RoundKS23.node H (HonestWordPacking.c1 c1w) rand.salts
    let c2Rule := c2RuleOfR rand.gCol reg sorted padQ
    let vRule := vRuleOfR C rand.gCol dCol reg sorted padQ
    let semRule := fun P => semRuleOfRoot1 sw.pubR sw.sp sw.hsem sw.pc
      C rand.gCol dCol reg sorted padQ checks
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (c2Rule P)) rand.salts) P
    let openRule := fun P => openRuleOfRoot2 C rand.gCol dCol reg sorted padQ
      (root2OfN AspisRR.RoundKS23.node H (HonestFoldedPadded.foldedPadded (vRule P)) rand.salts) P
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let Pf := prefixOf [] H pub B
    let lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
    let chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
    attemptRefusedFull slicer ms pub w coins H k.val ↔
      RefusedMaskSampler ms coins k8 ∨
      RefusedDSampler ms coins k8 ∨
      RefusedPoleTest T lam chi ∨
      RefusedExtraMaskFullRank (Pf 25) ∨
      RefusedTraceGuardEarly16 (Pf 25) ∨
      RefusedRoundGuard3 (Pf 25) ∨
      RefusedEqualCirclePoints (Pf 27) ∨
      RefusedRow31Sampler (chalAt [] H pub B 31) ∨
      (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
        RefusedTraceGuard (Pf 33) q) ∨
      (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
        RefusedGuard4 (Pf 33) q) ∨
      (∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix (Pf 33))) = some q ∧
        RefusedNonDegenerateCheck (Pf 33) q) :=
  (wAttemptFullGen_causal_spec D slicer ms realGuardSuite
    x w pub htag hpubW hw H coins k.val).2

/-- 8-attempt failure equivalence (`failure_iff_all_eight_refused_full`): `Failure refusingW17`
for `honestEventsFull` holds iff all 8 attempts `k : Fin 8` are refused by `wAttemptFull`. -/
theorem failure_iff_all_eight_refused_full
    (slicer : CoinSlicer) (ms : MaskSamplers)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (H : Bytes → State) :
    let run := (eval H (honestEventsFull slicer ms pub w coins)).2
    Failure refusingW17 (auditW15 decodeAttempt run) run.result ↔
      ∀ k : Fin 8, attemptRefusedFull slicer ms pub w coins H k.val :=
  failure_iff_all_eight_refused_fullGen slicer ms realGuardSuite
    decodeAttempt pub w coins H

end AspisRefine.HonestConcreteFullG32
end
