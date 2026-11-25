import AspisRRKSP3Join

/-! Conditional single-pass assembly on the actual nodeC log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP3
open AspisRR.RoundKSW3
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisCharge40
attribute [local instance] Classical.propDecidable

/-- Enrichment preserves the first frame, which is read in the actual log. -/
theorem enriched_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement
      (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (input (canon P) H)).proof n) = some a) :
    a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst := by
  dsimp only [OraclePortStoredExperimentC4.enrich] at hf
  rw [FinalDecoding.chain_enriched] at hf
  obtain ⟨b, hb, hr⟩ := AspisRR.RoundKSP2.actual_frame_read D P H n hn
  have he : b = a := Option.some.inj (hb.symm.trans hf)
  exact he ▸ hr

private theorem separate_events (x e : ℚ) (a b c : Prop)
    (he : 0 ≤ e) (hx : x ≤ 1) (clean : ¬ a → ¬ b → ¬ c → x ≤ e) :
    x ≤ indicator a + indicator b + indicator c + e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c
  all_goals simp only [indicator, ha, hb, hc, ite_true, ite_false]
  all_goals first | linarith | simpa only [zero_add] using clean ha hb hc

attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  transcriptR33 effectiveMessage chainR33 HitMass.original
  AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS14.decision

theorem single_pass_of_decodes (iv : State) (decodes : DecodesRowsNodeCAt iv 0 40) :
    SinglePassNodeCAt iv := by
  intro D P H Q budget
  dsimp only
  apply separate_events _ _ _ _ _ (by positivity)
  · unfold AspisRR.RoundKS83.failureObservable
    apply le_trans (mean_mono ?_) (by rw [mean_const])
    intro coins
    unfold indicator
    split <;> norm_num
  · intro hc hb hn
    by_cases ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true
    · have nohit : ¬ GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
          (input (canon P) H).statement []
          (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
            (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
              (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
              (input (canon P) H)).proof 40).rounds := by
        intro hit
        apply hn
        apply AspisR33.CleanRun.hit_implies_chain D (input (canon P) H).stored H
          ((eval H (HitMass.original D (decision separatedNode) (canon P))).1,
            (((input (canon P) H).statement,
              (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
                (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
                (input (canon P) H)).proof), true))
        · exact enriched_reads D P H
        · intro n a hhi hf
          exact decodes D P H Q ha budget hc hb n a (Nat.zero_le n) hhi hf
        · exact hit
      rw [ha]
      exact AspisRR.RoundKS88.nodeC_clean_failure D P H iv Q ha budget hc hb nohit
    · have hz : AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
          (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = 0 := by
        simp [AspisRR.RoundKS83.failureObservable, ha, indicator, mean_const]
      rw [hz]
      positivity

theorem single_pass_nodeC_of_decodes (decodes : ∀ iv, DecodesRowsNodeCAt iv 0 40) :
    AspisRR.RoundKSP2.SinglePassNodeC := by
  intro D P H iv Q
  exact single_pass_of_decodes iv (decodes iv) D P H Q

theorem single_pass_selected_iv_of_decodes
    (decodes : DecodesRowsNodeCAt SelectedTranscriptParams.params.iv 0 40) :
    SinglePassNodeCAt SelectedTranscriptParams.params.iv :=
  single_pass_of_decodes _ decodes

#print axioms enriched_reads
#print axioms single_pass_of_decodes
#print axioms single_pass_nodeC_of_decodes
#print axioms single_pass_selected_iv_of_decodes
end AspisRR.RoundKSP3
end
