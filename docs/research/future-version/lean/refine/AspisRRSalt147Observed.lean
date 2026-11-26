import AspisRRSalt147Retry

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt147
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146

/-- Retry decisions and the actual exit need no opening-exclusion premise. -/
theorem actual_call_exit_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    (eval (installed D s (Function.update v (coordinate m k f i) r)
      (H ∘ leafSwap D v m k f i r H)) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
    (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit := by
  let emptyShown : ShowPlan := fun _ _ _ _ => []
  have ha (j : Nat) (hj : j < 8) :
      attemptReplay emptyShown m.val j
        (eval (installed D s (Function.update v (coordinate m k f i) r)
          (H ∘ leafSwap D v m k f i r H)) (attempt D m.val (tapeOf s m.val) j)).2 =
      attemptReplay emptyShown m.val j
        (eval (installed D s v H) (attempt D m.val (tapeOf s m.val) j)).2 := by
    rw [global_attempt D s distinct _ m ⟨j,hj⟩,
      global_attempt D s distinct _ m ⟨j,hj⟩]
    by_cases he : (⟨j,hj⟩ : Fin 8) = k
    · cases he
      exact attempt_replay_swap D emptyShown v m _ f i r H old fresh (by simp [emptyShown])
    · rw [other_attempt D v m m k ⟨j,hj⟩ f i r H old fresh
        (fun eq => he (congrArg Prod.snd eq))]
  have obs := retry_observation_congr emptyShown m.val (attempt D m.val (tapeOf s m.val))
    (attempt D m.val (tapeOf s m.val)) (installed D s v H)
    (installed D s (Function.update v (coordinate m k f i) r)
      (H ∘ leafSwap D v m k f i r H)) ha 7 0 (by decide)
  exact congrArg Prod.fst obs

private theorem public_plan_congr (shown shown' : ShowPlan) (m : Nat) (t : CallTrace)
    (same : ∀ j, t.exit = .accepted j → shown m j = shown' m j) :
    publicCallReplay shown m t = publicCallReplay shown' m t := by
  cases he : t.exit with
  | exhausted => simp only [publicCallReplay, he]
  | terminal j => simp only [publicCallReplay, he]
  | accepted j =>
      have hs := same j he
      simp only [publicCallReplay, publicReplay, he, attemptReplay, hs]

/-- Only the actually published attempt needs its selected coordinate unshown.
Rejected, unexecuted and error attempts impose no extra opening condition. -/
theorem observed_call_replay_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    publicCallReplay shown m.val
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (enrichedCall D m.val (tapeOf s m.val))).2 =
    publicCallReplay shown m.val
      (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2 := by
  by_cases accepted : (eval (installed D s v H)
      (enrichedCall D m.val (tapeOf s m.val))).2.exit = .accepted k.val
  · exact actual_call_replay_swap D shown s distinct v m k f i r H old fresh (unshown accepted)
  · let safe : ShowPlan := fun m' k' roots g => if k' = k.val then [] else shown m' k' roots g
    have safeSwap := actual_call_replay_swap D safe s distinct v m k f i r H old fresh
      (by simp [safe])
    have exits := actual_call_exit_swap D s distinct v m k f i r H old fresh
    have oldPlan := public_plan_congr shown safe m.val
      (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2 (by
        intro j hj
        have ne : j ≠ k.val := by intro eq; subst j; exact accepted hj
        funext roots g
        simp only [safe, ne, ite_false])
    have newPlan := public_plan_congr shown safe m.val
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (enrichedCall D m.val (tapeOf s m.val))).2 (by
        intro j hj
        have ne : j ≠ k.val := by intro eq; subst j; exact accepted (exits.symm.trans hj)
        funext roots g
        simp only [safe, ne, ite_false])
    exact newPlan.trans (safeSwap.trans oldPlan.symm)

/-- M1' on the exact observed-opening condition, for the existing reply and
actual corrected execution. No full-view publication invariance is assumed. -/
theorem observed_corrected_call_reply_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    reply D m.val (tapeOf s m.val)
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (call D m.val (tapeOf s m.val))) =
    reply D m.val (tapeOf s m.val)
      (eval (installed D s v H) (call D m.val (tapeOf s m.val))) := by
  obtain ⟨g,hg⟩ := reply_factorisation D shown factors
  rw [hg, hg, observed_call_replay_swap D shown s distinct v m k f i r H old fresh unshown]

#print axioms actual_call_exit_swap
#print axioms observed_call_replay_swap
#print axioms observed_corrected_call_reply_swap
end AspisRR.RoundSalt147
end
