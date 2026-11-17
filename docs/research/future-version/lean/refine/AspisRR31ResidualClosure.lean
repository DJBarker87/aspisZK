import AspisRR31SamplerQueryLaw
import AspisRR31VerifierCharge

/-! Complete fresh final-classifier bound under the sampler query law,
with the conservative full verifier charge. NOT a FreshKS or RR endpoint. -/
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

theorem final_classifier_mass_oracle_free (iv : State) (Q Q_H n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (free : SamplerOracleFree sample)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (whole : FinalWhole) :
    let P := experiment D AspisR33.dV_aspisR33 (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
      DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history v.after)) →
    lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
      (Q_H : ℚ) * AspisPerStep.RowStarts.capMax +
        (BinCombinedMerkleCollision.kappa Q + verifierFullCharge) := by
  intro P hq budget decoder
  have bound := final_classifier_mass_semantic iv Q Q_H n c sample S code provider law
    drawn path source nc pc adv D AspisR33.dV_aspisR33 whole hq budget decoder
  have sampler := sampler_free_mass sample free code nc pc adv D AspisR33.dV_aspisR33 whole
  have verifier := final_verifier_charged sample code nc pc adv D whole
  dsimp only at bound sampler verifier
  rw [sampler, zero_add] at bound
  exact bound.trans (add_le_add (le_refl _) (add_le_add (le_refl _) verifier))

theorem final_classifier_mass_sampler_cap (iv : State) (Q Q_H n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (c_sample Q_P : Nat) (cap : SamplerQueryCap sample c_sample)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (whole : FinalWhole) :
    let P := experiment D AspisR33.dV_aspisR33 (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase P)).2.1.hashCalls ≤ Q_H) →
    (∀ H : Bytes → State, (eval H (erase P)).2.1.proverCalls ≤ Q_P) →
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
      DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history v.after)) →
    lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
      (Q_H : ℚ) * AspisPerStep.RowStarts.capMax +
        (((c_sample*Q_P : Nat) : ℚ) * AspisPerStep.RowStarts.capMax +
          (BinCombinedMerkleCollision.kappa Q + verifierFullCharge)) := by
  intro P hq hqp budget decoder
  have bound := final_classifier_mass_semantic iv Q Q_H n c sample S code provider law
    drawn path source nc pc adv D AspisR33.dV_aspisR33 whole hq budget decoder
  have sampler := sampler_cap_mass sample c_sample Q_P cap code nc pc adv D
    AspisR33.dV_aspisR33 whole hqp
  have verifier := final_verifier_charged sample code nc pc adv D whole
  exact bound.trans (add_le_add (le_refl _) (add_le_add sampler
    (add_le_add (le_refl _) verifier)))

#check @final_classifier_mass_oracle_free
#print axioms final_classifier_mass_oracle_free
#check @final_classifier_mass_sampler_cap
#print axioms final_classifier_mass_sampler_cap
end AspisRR.VisitTrace
end
