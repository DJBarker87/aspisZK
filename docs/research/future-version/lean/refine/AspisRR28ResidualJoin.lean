import AspisRR28SemanticPaid

/-! Round-27 residual join under ONE runtime adversary-work hypothesis.
The sampler and verifier residual events remain exact and unestimated;
this is not a KSFailure or RR_honest endpoint theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

theorem final_classifier_mass_semantic (iv : State) (Q Q_H n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
      DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history v.after)) →
    lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
      (Q_H : ℚ) * AspisPerStep.RowStarts.capMax +
        (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
          (BinCombinedMerkleCollision.kappa Q +
            lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
  intro P hq budget decoder
  have split : lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
      lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) +
        (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
          (lazyMean (observe P) emptyTable (fun r => indicator (FreshSimulatorStart drawn whole r.2)) +
            lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
    rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [eval_observe]
    exact final_residual_score drawn whole H P
  exact split.trans (add_le_add
    (operational_paid_mass_semantic sample code nc pc adv Q_H D d hq)
    (add_le_add (le_refl _) (add_le_add
      (operational_fresh_simulator_start_mass iv Q n c sample S code provider law drawn path source
        nc pc adv D d whole budget decoder) (le_refl _))))

#check @final_classifier_mass_semantic
#print axioms final_classifier_mass_semantic
end AspisRR.VisitTrace
end
