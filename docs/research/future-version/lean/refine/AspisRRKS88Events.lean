import AspisRRKS88CleanBound

/-! Separate pointwise exceptional events for nodeC extraction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS88
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

private theorem separate_events (x e : ℚ) (a b c : Prop)
    (he : 0 ≤ e) (hx : x ≤ 1) (clean : ¬ a → ¬ b → ¬ c → x ≤ e) :
    x ≤ indicator a + indicator b + indicator c + e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c
  all_goals simp only [indicator, ha, hb, hc, if_true, if_false]
  all_goals first | linarith | simpa only [zero_add] using clean ha hb hc

theorem nodeC_failure_or_events (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    let hit := GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (input (canon P) H).statement []
      (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich w (input (canon P) H)).proof 40).rounds
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) + indicator hit + 1/(2:ℚ)^126 := by
  dsimp only
  apply separate_events _ _ _ _ _ (by positivity)
  · unfold AspisRR.RoundKS83.failureObservable
    apply le_trans (mean_mono ?_) (by rw [mean_const])
    intro coins
    unfold indicator
    split <;> norm_num
  · intro hc hb hn
    by_cases ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true
    · rw [ha]
      exact nodeC_clean_failure D P H iv Q ha budget hc hb hn
    · have hz : AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
          (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = 0 := by
        simp [AspisRR.RoundKS83.failureObservable, ha, indicator, mean_const]
      rw [hz]
      positivity

#print axioms nodeC_failure_or_events
end AspisRR.RoundKS88
end
