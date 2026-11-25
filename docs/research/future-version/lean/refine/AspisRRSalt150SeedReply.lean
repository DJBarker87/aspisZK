import AspisRRSalt150Leaves

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt147
attribute [local instance] Classical.propDecidable

private theorem loop_result_congr (a b : Nat → Program Bytes State AttemptTrace)
    (H K : Bytes → State)
    (ha : ∀ k, k < 8 → (eval H (a k)).2 = (eval K (b k)).2) :
    ∀ r k, k+r < 8 → (eval H (loop a k r)).2 = (eval K (loop b k r)).2 := by
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [loop, eval_bind, eval, ha k (by omega)]
  | succ r ih =>
    intro k hk
    simp only [loop, eval_bind, ha k (by omega)]
    cases hv : (eval K (b k)).2.verdict with
    | none => simp only [eval]
    | some v =>
      cases v <;> simp only [eval_bind, eval, ih (k+1) (by omega)]

/-- For fixed installed salts and background oracle, all collision-free seed
vectors give the same actual published reply. This follows from the executable
attempt data and publication factorisation, including retry/error outcomes. -/
theorem executed_reply_seed_congr {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s t : Fin (8*n) → NZ) (hs : Function.Injective s) (ht : Function.Injective t)
    (v : Values n) (m : Fin n) (H : Bytes → State) :
    executedReply D s v m H = executedReply D t v m H := by
  have same : (eval (RoundSalt147.installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2 =
      (eval (RoundSalt147.installed D t v H) (enrichedCall D m.val (tapeOf t m.val))).2 := by
    apply loop_result_congr _ _ _ _ _ 7 0 (by decide)
    intro k hk
    rw [global_attempt D s hs v m ⟨k,hk⟩ H, global_attempt D t ht v m ⟨k,hk⟩ H]
  obtain ⟨g,hg⟩ := reply_factorisation D shown factors
  unfold executedReply
  rw [hg, hg, same]

#print axioms executed_reply_seed_congr
end AspisRR.RoundSalt150
end
