import AspisRR219Data
import AspisRR218Hit

/-! Round 219, item 3 (reshaped): the forged start is read first by a paid read.

`HonestStartsInert` (round 218) asks that no decoded start of an honest call reach the
classifier, whatever the forged proof does.  The informal argument for it concerns one start: the
start of the forged chain that carries the hit.  This module states and uses that start.

* `forged_start_charged`: the round-33 premises give the forged hit's start `a`: the first-cell
  address of a row `n < 40` of the forged proof, read in the charged trace, decoded by `decFinal`
  at `a`, with the chain from `a` reaching the classifier.  (Round 33's `hit_in_prefix40` with the
  existential kept.)
* `ForgedStartPaid` is the corrected obligation: the first read of that address in the charged
  trace carries the paid mark (adversary or verifier origin).
* `hitInPrefix40Adv_of_forgedStartPaid`: `ForgedStartPaid` implies `HitInPrefix40Adv`.  This is a
  reduction, not a discharge.  `ForgedStartPaid` is the content of the faithful-decode argument:
  an honest call first-read the address only if it is one of its own frames, whose bytes determine
  the call's first root (`Reused`) or give a collision.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round219
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisR33.CleanRun
open AspisRR.MarkedMass AspisRR.Round218 AspisCharge40
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
  AspisR33.ChargePrefix.charged OraclePortStoredAdmissionC4.canon

/-- The first-cell address of row `n` of the forged proof of the charged run. -/
def forgedFirst (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (n : Nat) :
    Option Bytes :=
  firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
    (eval H (ChargePrefix.charged D P)).2.1.1 (eval H (ChargePrefix.charged D P)).2.1.2 n)

/-- The hit's start: `a` is the first cell of row `n` of the forged proof, read in the charged
trace, decoded by `decFinal`, and its chain reaches the classifier. -/
def ForgedStartData (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (a : Bytes) : Prop :=
  (∃ n, n < 40 ∧ forgedFirst D P H n = some a) ∧
  a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst ∧
  ∃ own pend g P' m c,
    AspisRows40.FinalStarts.decFinal a
      (tableBefore emptyTable (eval H (ChargePrefix.charged D P)).1 a) = some (own, pend, g) ∧
    bfollow g (traceFrom (eval H (ChargePrefix.charged D P)).1 a) own pend
      (tableBefore emptyTable (eval H (ChargePrefix.charged D P)).1 a) = some (P', m, c) ∧
    AspisAcceptance.bad AspisOneTx.decodePairS P' m c

theorem forged_start_charged (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.FailureBound.expE D P)))) :
    ∃ a, ForgedStartData D P H a := by
  obtain ⟨c⟩ := AspisR33.CleanJoin.accepted_checks40 D P Q hq H ha hc
  have tag := AspisR33.CleanFacts.accepted_tag D P H ha
  have fmt := AspisR33.CleanFacts.format_of_checks D (AspisR33.CleanFacts.stored P H) H _ _ c
  rw [AspisR33.CleanFacts.same_transcript, ChargePrefix.charged_eval] at fmt
  have format := RWireCheckedFormat.format_of_enrich _ _ fmt
  have late := FinalShape.latePayload_of_checks D (AspisR33.CleanFacts.stored P H) H _ _ c
  rw [AspisR33.CleanFacts.same_transcript, ChargePrefix.charged_eval] at late
  have late' := (FinalShape.latePayload_enrich _ _).mp late
  obtain ⟨tail, ht⟩ := HitMass.chronological_prefix D dV_aspisR33 P H
  have budget : firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ Q+1111 := by
    have h := TraceAppend.firstReads_le_append emptyTable (eval H (ChargePrefix.charged D P)).1 tail
    rw [← ht, ChargePrefix.charged_eval] at h
    exact h.trans (projected_first_reads D P Q hq H)
  have clean : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred (Q+1111)) emptyTable (eval H (ChargePrefix.base D P)).1 := by
    intro h
    apply hc
    change hitsBad _ emptyTable (eval H (HitMass.projected D dV_aspisR33 P)).1
    rw [ht, ChargePrefix.charged_eval]
    exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
  have hd := CleanRun.decodes40_of_final D P H (Q+1111) budget clean format tag
    (ChargedFinalDecoding.final_decodes D P (Q+1111) H budget clean format tag late')
  change GenericNoHit.hitFrom _ _ [] (AspisR33.CleanFacts.rounds40 D P H (eval H (exp D P))) at hit
  unfold AspisR33.CleanFacts.rounds40 at hit
  rw [AspisR33.CleanFacts.same_transcript] at hit
  obtain ⟨n, hn, a, hf, hmem, rest⟩ := forged_start_data40 D _ H (eval H (ChargePrefix.charged D P))
    (charged_reads D P H) hd hit
  exact ⟨a, ⟨n, hn, hf⟩, hmem, rest⟩

/-- The corrected key obligation: on the premises of `HitInPrefix40Adv`, the first read in the
charged trace of the forged hit's start address is a paid read. -/
def ForgedStartPaid (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (Q : Nat) (Fresh : RawCutProverCompiler.RunView → Prop) : Prop :=
  ∀ H : Bytes → State,
    (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))).2.2 = true →
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))) →
    Fresh (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))) →
    GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm))).2.1.1 []
      (AspisR33.FailureBound.rounds40 D (MarkedMass.erase Pm) H
        (eval H (AspisR33.FailureBound.expE D (MarkedMass.erase Pm)))) →
    ∀ a, ForgedStartData D (MarkedMass.erase Pm) H a →
      firstMark H a (chargedM D Pm) = true

theorem hitInPrefix40Adv_of_forgedStartPaid (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (Q : Nat)
    (Fresh : RawCutProverCompiler.RunView → Prop)
    (hq : ∀ H : Bytes → State, (eval H (MarkedMass.erase Pm)).1.length ≤ Q)
    (paid : ForgedStartPaid D Pm Q Fresh) : HitInPrefix40Adv D Pm Q Fresh := by
  intro H ha hc hf hit
  obtain ⟨a, hdata⟩ := forged_start_charged D (MarkedMass.erase Pm) Q hq H ha hc hit
  have hfm := paid H ha hc hf hit a hdata
  obtain ⟨_, hmem, own, pend, g, P', m, c, hd, hb, hbad⟩ := hdata
  unfold prefixHitAdv
  rw [chargedM_trace D Pm H] at hmem hd hb ⊢
  have key := hit_of_first_paid (AspisRows40.FinalStarts.decFinal)
    (classifier40 AspisOneTx.decodePairS) H a (chargedM D Pm) emptyTable
    hmem rfl hfm
    ⟨own, pend, g, P', m, c, hd, hb, hbad⟩
  exact key

#print axioms forged_start_charged
#print axioms hitInPrefix40Adv_of_forgedStartPaid
end AspisRR.Round219
end
