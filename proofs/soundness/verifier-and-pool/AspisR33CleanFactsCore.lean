import AspisR33CleanRun
import AspisR33CheckedAcceptance
import AspisRec40CleanWords

/-! Accepted causal checks, syntax and extractor word alignment. Model only:
packed verify_hooked, two-fold; external-certificate and one-fold excluded. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR33.CleanFacts
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open CanonicalCutEnrichedTranscript (Words enrichMessage)
open RawCutWordsFromView (frame frameFromView)
attribute [local irreducible] transcriptR33 AspisAcceptance.bad GenericNoHit.hitFrom
  R0C.V3.hitsChain3 dV_aspisR33 exp HitMass.original HitMass.recorded HitMass.compiled
  ChargePrefix.charged LiteralByteProtocol.protocol effectiveProof
abbrev stored (P : Prover) (H : Bytes → State) := (eval H (canon P)).2.stored
abbrev rounds40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView) :=
  (transcriptR33 (pr D) (stored P H) H v.2.1.1 v.2.1.2 40).rounds

theorem full_view (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    eval H (exp D P) = view (eval H (HitMass.annotated D dV_aspisR33 (canon P))) := by
  simp only [exp, HitMass.projected, eval_bind, eval, List.append_nil, view]

theorem accepts_eq (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (exp D P)).2.2 = (eval H (HitMass.original D dV_aspisR33 (canon P))).2.2 := by
  rw [full_view, HitMass.annotated, HitMass.recorded_eval]
  rfl

theorem same_transcript (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (exp D P)).2.1 = (eval H (ChargePrefix.charged D P)).2.1 := by
  rw [FinalDecoding.exp_output, ChargePrefix.charged_eval,
    ChargedFinalDecoding.base_words, ChargePrefix.base_eval]

theorem accepted_checks40 (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (exp D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (exp D P))) :
    Nonempty (AspisChecksR33 (eval H (exp D P)).2.1.1 (rounds40 D P H (eval H (exp D P)))) := by
  have accept : (eval H (HitMass.original D dV_aspisR33 (canon P))).2.2 = true :=
    (accepts_eq D P H).symm.trans ha
  have hc' := hc
  rw [full_view] at hc'
  obtain ⟨c⟩ := Checked.checked_acceptance40 D P Q hq H hc' accept
  have hs : (Checked.output40 D dV_aspisR33 (canon P) H).stored = stored P H := by
    unfold Checked.output40
    rw [HitMass.annotated, HitMass.recorded_eval, HitMass.original_eval]
    rfl
  unfold Checked.rows40 at c
  rw [hs] at c
  rw [full_view]
  exact ⟨c⟩

/-- The syntax predicate observes only the genuine first 33 submitted rows. -/
theorem format_congr (pf pf' : LiteralProtocol.Proof)
    (hp : ∀ i, i < 33 → pf i = pf' i) (h : RWireCheckedFormat.Format pf) :
    RWireCheckedFormat.Format pf' := by
  obtain ⟨hv, r1, w1, b2, w2, r2, b30, w30, v30, h0, h2, h30, hd2, hd30⟩ := h
  refine ⟨fun i hi => by rw [← hp i hi]; exact hv i hi,
    r1, w1, b2, w2, r2, b30, w30, v30, ?_, ?_, ?_, hd2, hd30⟩
  · rw [← hp 0 (by decide)]; exact h0
  · rw [← hp 2 (by decide)]; exact h2
  · rw [← hp 30 (by decide)]; exact h30

theorem format_of_checks (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (c : AspisChecksR33 pub (transcriptR33 (pr D) s H pub pf 40).rounds) :
    RWireCheckedFormat.Format pf := by
  have c' := c.toAspisChecks
  rw [transcript_effective] at c'
  exact format_congr _ pf (fun i hi => effectiveProof_off33 D s H pub pf i (by omega))
    (AspisRec40.CleanB.format_of_checks D H pub _ c')

#print axioms full_view
#print axioms accepts_eq
#print axioms same_transcript
#print axioms accepted_checks40
#print axioms format_congr
#print axioms format_of_checks
end AspisR33.CleanFacts
end
