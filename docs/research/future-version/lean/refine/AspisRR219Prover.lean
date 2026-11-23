import AspisRR219Start

/-! Round 219, item 3 (reshaped): the verifier rows are paid, so the obligation is about the
prover trace.

`firstMark` of a sequenced marked tree is the mark of the prover's first read of `a` if the prover
reads `a`, and otherwise the mark of the continuation.  The verifier rows of `chargedM` are all
paid.  Hence `ForgedStartPaid` reduces to the statement `ProverFirstPaid`: a forged start that the
prover trace reads is first read by a paid read of the prover. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round219
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.MarkedMass
open AspisRR.Round218 (chargedM)
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract
  R0C.V3.hitsChain3 GenericNoHit.hitFrom LiteralClassifier.bad AspisAcceptance.bad
  AspisR33.transcriptR33

section Generic
variable {I A O R : Type} [DecidableEq I] [Inhabited A]

theorem firstMark_mbind (H : I → A) (a : I) (k : O → Marked I A R) :
    ∀ m : Marked I A O, firstMark H a (AspisRR.Round218.mbind m k) =
      if a ∈ (eval H (erase m)).1.map Prod.fst then firstMark H a m
      else firstMark H a (k (eval H (erase m)).2) := by
  intro m
  induction m with
  | done o => simp [AspisRR.Round218.mbind, MarkedMass.erase, eval, firstMark]
  | ask p i next ih =>
    by_cases hia : i = a
    · subst hia
      simp [AspisRR.Round218.mbind, MarkedMass.erase, eval, firstMark]
    · have hai : ¬ a = i := fun h => hia h.symm
      simp only [AspisRR.Round218.mbind, MarkedMass.erase, eval, firstMark, hia, ite_false, List.map_cons, List.mem_cons, hai,
        false_or]
      exact ih (H i)

theorem firstMark_liftM_true (H : I → A) (a : I) (p : Program I A O)
    (h : a ∈ (eval H p).1.map Prod.fst) : firstMark H a (AspisRR.Round218.liftM true p) = true := by
  induction p with
  | done o => simp [eval] at h
  | ask i next ih =>
    by_cases hia : i = a
    · subst hia; simp [AspisRR.Round218.liftM, firstMark]
    · have hai : ¬ a = i := fun h => hia h.symm
      simp only [eval, List.map_cons, List.mem_cons, hai, false_or] at h
      simp only [AspisRR.Round218.liftM, firstMark, hia, ite_false]
      exact ih (H i) h

end Generic

/-- The obligation at the prover: a forged start that the prover trace reads is first read by a
paid read. -/
def ProverFirstPaid (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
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
      a ∈ (eval H (MarkedMass.erase Pm)).1.map Prod.fst → firstMark H a Pm = true

theorem forgedStartPaid_of_proverFirstPaid (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (Q : Nat)
    (Fresh : RawCutProverCompiler.RunView → Prop)
    (h : ProverFirstPaid D Pm Q Fresh) : ForgedStartPaid D Pm Q Fresh := by
  intro H ha hc hf hit a hdata
  have hP := h H ha hc hf hit a hdata
  obtain ⟨_, hmem, _⟩ := hdata
  unfold AspisRR.Round218.chargedM
  rw [firstMark_mbind]
  by_cases hin : a ∈ (eval H (MarkedMass.erase Pm)).1.map Prod.fst
  · rw [if_pos hin]; exact hP hin
  · rw [if_neg hin]
    apply firstMark_liftM_true
    rw [AspisRR.Round218.chargedM_trace D Pm H] at hmem
    unfold AspisRR.Round218.chargedM at hmem
    rw [AspisRR.Round218.eval_erase_mbind, AspisRR.Round218.erase_liftM] at hmem
    simp only [List.map_append, List.mem_append] at hmem
    exact hmem.resolve_left hin

#print axioms firstMark_mbind
#print axioms firstMark_liftM_true
#print axioms forgedStartPaid_of_proverFirstPaid
end AspisRR.Round219
end
