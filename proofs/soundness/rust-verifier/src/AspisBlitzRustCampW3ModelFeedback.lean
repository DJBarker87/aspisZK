import AspisBlitzRustCampW3Restricted
import AspisRRKSC2CampaignBudget

/-! Route W with MODEL verdict feedback. The prefix programs are literally
RoundKS2.pre, so the adversary adapts to model verdicts and model logs. The
externally tested acceptance predicate never influences that experiment.
No emitted Rust program or its read count is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustCampW3
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRefine.Transport AspisRefine.Extension
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14 AspisRR.RoundKSC2
attribute [local instance] Classical.propDecidable

/-- Charge only the i completed MODEL verifier passes before submission i. -/
theorem model_prefix_reads (D : LiteralByteProtocol.Decoder) (A : Adv)
    (H : Bytes → State) : ∀ k L h i, i < k →
    (eval H (pre D (decision separatedNode) A i L h)).1.length ≤
      advReads D (decision separatedNode) A H k L h + i * 1111 := by
  intro k
  induction k with
  | zero => intro L h i hi; omega
  | succ k ih =>
      intro L h i hi
      cases i with
      | zero =>
          simp only [pre, advReads, Nat.zero_mul, Nat.add_zero]
          exact Nat.le_add_right _ _
      | succ i =>
          have step := ih
            (L ++ (eval H (AspisR33.HitMass.original D (decision separatedNode) (A L h))).1)
            (h ++ [(eval H (AspisR33.HitMass.original D (decision separatedNode) (A L h))).2])
            i (by omega)
          have cost := original_length_nodeC D (A L h) H
          rw [pre_succ_log, List.length_append]
          simp only [advReads]
          omega

/-- These are the submission-generating programs of the actual model campaign,
not an attempted simulator for Rust feedback. -/
def modelVerdictPrograms (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) :
    Fin k → Prover := fun i => pre D (decision separatedNode) A i.val [] []

/-- Conditional Route W with model feedback and the lane's per-prefix replay
extractor. Q counts the adversary's own reads. The previous model passes cost
at most 1111*(k-1); no emitted read bound appears. -/
theorem model_verdict_feedback_campaign_per_query {C : Type}
    (Accepts Bad : C → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q + (k-1)*1111 ≤ 2^150)
    (hq : ∀ H, advReads D (decision separatedNode) A H k [] [] ≤ Q)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ (P : Prover) (B : Nat),
      (∀ H, (eval H P).1.length ≤ B) → ∀ c H,
      Accepts c H (eval H P).2 → Bad c H (eval H P).2 →
      RecordedBinaryExperimentBin.binaryCollision (B+1111) (eval H (AspisR33.exp D P)))
    (ctx : Fin k → (Bytes → State) → C) (g : Bytes → State) :
    mean (fun h : {q // q ∈ familyDomain D (modelVerdictPrograms D A k)} → State =>
      noVerdictFeedbackMass Accepts D (modelVerdictPrograms D A k) ctx
        (extendWith (familyDomain D (modelVerdictPrograms D A k)) h g)) ≤
      (k:ℚ) * (((Q + (k-1)*1111 : Nat):ℚ)+1) / 2^100 := by
  have budget : ∀ i H, (eval H (modelVerdictPrograms D A k i)).1.length ≤
      Q + (k-1)*1111 := by
    intro i H
    have hp := model_prefix_reads D A H k [] [] i.val i.isLt
    have ha := hq H
    have hi : i.val ≤ k-1 := by omega
    have hm := Nat.mul_le_mul_right 1111 hi
    exact hp.trans (Nat.add_le_add ha hm)
  exact no_verdict_feedback_campaign_per_query Accepts Bad D (modelVerdictPrograms D A k)
    (Q+(k-1)*1111) hQ budget refines
    (fun i => covered _ _ (budget i)) ctx g

#check model_prefix_reads
#print axioms model_prefix_reads
#check model_verdict_feedback_campaign_per_query
#print axioms model_verdict_feedback_campaign_per_query
end AspisBlitzRustCampW3
