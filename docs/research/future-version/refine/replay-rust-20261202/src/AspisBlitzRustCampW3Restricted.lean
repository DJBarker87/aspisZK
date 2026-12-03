import AspisCollisionTransport
import AspisRR149Graphs

/-! Route W composition, without Rust-verdict feedback. The causal submission
programs are supplied before the oracle is sampled. Each may adapt to oracle
answers; none receives the externally tested acceptance bits. The extractor
is EXACTLY the single-run recorded extractor on exp D (P i), not the direct
Rust-trace extractor. The two local transport premises are explicit; this file
does not instantiate them with opaque emitted externals. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustCampW3
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine AspisRefine.Transport AspisRefine.Extension
attribute [local instance] Classical.propDecidable

/-- A common finite oracle space, rather than a different draw per submission. -/
def familyDomain {k : Nat} (D : LiteralByteProtocol.Decoder) (P : Fin k → Prover) :
    Finset Bytes := Finset.univ.biUnion (fun i => support (AspisR33.exp D (P i)))

theorem familyDomain_covers {k : Nat} (D : LiteralByteProtocol.Decoder)
    (P : Fin k → Prover) (i : Fin k) :
    support (AspisR33.exp D (P i)) ⊆ familyDomain D P := by
  intro q hq
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩

/-- The acceptance test is observed only in the final event. Contexts may be
oracle-dependent, as in OCALib; this does not make them causal submissions.
Causality of the selected model inputs is supplied separately by P. -/
def noVerdictFeedbackMass {C : Type} {k : Nat}
    (Accepts : C → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Fin k → Prover)
    (ctx : Fin k → (Bytes → State) → C) (H : Bytes → State) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
    (∃ i, Accepts (ctx i H) H (eval H (P i)).2 ∧
      RawRecordedPublicSpendExtractorBin.extract (eval H (AspisR33.exp D (P i))) coins = none))

/-- Single-run transport is valid on ANY finite domain covering the model run.
In particular all submissions can share one oracle table. No conditioning on
an adaptively selected input or independence between submissions is used. -/
theorem single_run_common_domain {C : Type}
    (Accepts Bad : C → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H, (eval H P).1.length ≤ Q)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ c H, Accepts c H (eval H P).2 → Bad c H (eval H P).2 →
      RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P)))
    (s : Finset Bytes) (hs : support (AspisR33.exp D P) ⊆ s)
    (ctx : (Bytes → State) → C) (g : Bytes → State) :
    mean (fun h : {q // q ∈ s} → State =>
      rustFailureMass Accepts (ctx (extendWith s h g)) D P (extendWith s h g)) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by
  have transport : ∀ H, rustFailureMass Accepts (ctx H) D P H ≤
      Collision.failureOrCollisionMass (Q+1111) (eval H (AspisR33.exp D P)) := by
    intro H
    unfold rustFailureMass Collision.failureOrCollisionMass
    apply mean_mono
    intro coins
    apply indicator_mono
    rintro ⟨ha,hf⟩
    by_cases hb : Bad (ctx H) H (eval H P).2
    · exact Or.inr (covered _ _ ha hb)
    · exact Or.inl ⟨(experiment_acceptance D P H).mpr (refines _ _ _ ha hb),hf⟩
  have ht := mean_mono (fun h : {q // q ∈ s} → State => transport (extendWith s h g))
  rw [finite_support_extension_law (AspisR33.exp D P) s hs g] at ht
  have hb := Collision.failure_union_collision_bound40P_model D P Q hq
  have hn : (0:ℚ) ≤ QueryScanModelFailure.failureProbability (2^18) := by
    unfold QueryScanModelFailure.failureProbability
    positivity
  exact ht.trans ((le_add_of_nonneg_right hn).trans hb)

/-- Route W: a union over all accepted failures, with no verdict feedback.
The premises are the two SINGLE-RUN source interfaces, not a campaign bound.
This is a conditional composition theorem, not an emitted-code instantiation. -/
theorem no_verdict_feedback_campaign_bound {C : Type} {k : Nat}
    (Accepts Bad : C → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Fin k → Prover) (Q : Fin k → Nat)
    (hq : ∀ i H, (eval H (P i)).1.length ≤ Q i)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ i c H, Accepts c H (eval H (P i)).2 → Bad c H (eval H (P i)).2 →
      RecordedBinaryExperimentBin.binaryCollision (Q i+1111) (eval H (AspisR33.exp D (P i))))
    (ctx : Fin k → (Bytes → State) → C) (g : Bytes → State) :
    mean (fun h : {q // q ∈ familyDomain D P} → State =>
      noVerdictFeedbackMass Accepts D P ctx (extendWith (familyDomain D P) h g)) ≤
      ∑ i, (BinCombinedMerkleCollision.kappa (Q i+1111) +
        ((Q i:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454) := by
  have hu : ∀ H, noVerdictFeedbackMass Accepts D P ctx H ≤
      ∑ i, rustFailureMass Accepts (ctx i H) D (P i) H := by
    intro H
    exact AspisRR.Round149.cover_mass _ _ (fun _ h => h)
  calc
    _ ≤ mean (fun h : {q // q ∈ familyDomain D P} → State =>
        ∑ i, rustFailureMass Accepts (ctx i (extendWith (familyDomain D P) h g))
          D (P i) (extendWith (familyDomain D P) h g)) := mean_mono (fun _ => hu _)
    _ = ∑ i, mean (fun h : {q // q ∈ familyDomain D P} → State =>
        rustFailureMass Accepts (ctx i (extendWith (familyDomain D P) h g))
          D (P i) (extendWith (familyDomain D P) h g)) := AspisRR.Round149.mean_sum _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => single_run_common_domain Accepts Bad D
      (P i) (Q i) (hq i) refines (covered i) _ (familyDomain_covers D P i) (ctx i) g)

/-- Convenient uniform-budget corollary. The single-run collision cost is
already included in the per-query constant, so no extra kappa is added. -/
theorem no_verdict_feedback_campaign_per_query {C : Type} {k : Nat}
    (Accepts Bad : C → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Fin k → Prover) (Q : Nat)
    (hQ : Q ≤ 2^150) (hq : ∀ i H, (eval H (P i)).1.length ≤ Q)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ i c H, Accepts c H (eval H (P i)).2 → Bad c H (eval H (P i)).2 →
      RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D (P i))))
    (ctx : Fin k → (Bytes → State) → C) (g : Bytes → State) :
    mean (fun h : {q // q ∈ familyDomain D P} → State =>
      noVerdictFeedbackMass Accepts D P ctx (extendWith (familyDomain D P) h g)) ≤
      (k:ℚ) * ((Q:ℚ)+1) / 2^100 := by
  have hb := no_verdict_feedback_campaign_bound Accepts Bad D P (fun _ => Q)
    hq refines covered ctx g
  have hn := AspisNumeric.rhs_per_query Q hQ
  calc
    _ ≤ ∑ _i : Fin k, (((Q:ℚ)+1) / 2^100) :=
      hb.trans (Finset.sum_le_sum (fun _ _ => hn))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

#check familyDomain_covers
#print axioms familyDomain_covers
#check single_run_common_domain
#print axioms single_run_common_domain
#check no_verdict_feedback_campaign_bound
#print axioms no_verdict_feedback_campaign_bound
#check no_verdict_feedback_campaign_per_query
#print axioms no_verdict_feedback_campaign_per_query
end AspisBlitzRustCampW3
