import AspisRRSalt147Public
import AspisRRSalt147Other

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

def callObservation (shown : ShowPlan) (m : Nat) (t : CallTrace) :
    Exit × List (Nat × AttemptReplay) :=
  (t.exit,t.attempts.map (fun kt => (kt.1,attemptReplay shown m kt.1 kt.2)))

private theorem replay_verdict (shown : ShowPlan) (m k : Nat) (t u : AttemptTrace)
    (eq : attemptReplay shown m k t = attemptReplay shown m k u) : t.verdict = u.verdict :=
  congrArg AttemptReplay.verdict eq

/-- An induction on retry allowance, preserving every attempt's public data
and the exact stop/abort/exhausted exit. -/
theorem retry_observation_congr (shown : ShowPlan) (m : Nat)
    (a b : Nat → Program Bytes State AttemptTrace) (H K : Bytes → State)
    (ha : ∀ j, j < 8 → attemptReplay shown m j (eval K (b j)).2 =
      attemptReplay shown m j (eval H (a j)).2) :
    ∀ r k, k+r < 8 → callObservation shown m (eval K (loop b k r)).2 =
      callObservation shown m (eval H (loop a k r)).2 := by
  have hv (j : Nat) (hj : j < 8) := replay_verdict shown m j _ _ (ha j hj)
  intro r
  induction r with
  | zero =>
      intro k hk
      simp only [Nat.add_zero] at hk
      simp only [loop, eval_bind, eval, callObservation, stop, hv k hk,
        List.map_cons, List.map_nil, ha k hk]
  | succ r ih =>
      intro k hk
      have kr : k < 8 := by omega
      have tail := ih (k+1) (by omega)
      have exits := congrArg Prod.fst tail
      have lists := congrArg Prod.snd tail
      dsimp only [callObservation] at exits lists
      cases he : (eval H (a k)).2.verdict with
      | none =>
          simp only [loop, eval_bind, hv k kr, he, eval, callObservation, stop,
            List.map_cons, List.map_nil, ha k kr]
      | some yes =>
          cases yes <;>
            simp only [loop, eval_bind, hv k kr, he, eval, callObservation, stop, finish,
              List.map_cons, List.map_nil, ha k kr, exits, lists]

private theorem find_replay (shown : ShowPlan) (m k : Nat)
    (xs : List (Nat × AttemptTrace)) :
    (((xs.map (fun kt => (kt.1,attemptReplay shown m kt.1 kt.2))).find?
      (fun kt => kt.1 == k)).map Prod.snd) =
      (xs.find? (fun kt => kt.1 == k)).map (fun kt => attemptReplay shown m k kt.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : x.1 = k
      · simp only [List.map_cons, List.find?_cons, hx, beq_self_eq_true,
          ite_true, Option.map_some]
      · simp only [List.map_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hx,
          Bool.false_eq_true, ite_false, ih]

def publicObservation (v : Exit × List (Nat × AttemptReplay)) :
    Option (Option AttemptReplay) :=
  match v.1 with
  | .accepted k => some ((v.2.find? (fun kt => kt.1 == k)).map Prod.snd)
  | _ => none

private theorem public_from_observation (shown : ShowPlan) (m : Nat) (t : CallTrace) :
    publicObservation (callObservation shown m t) = publicCallReplay shown m t := by
  cases he : t.exit <;>
    simp only [publicObservation, callObservation, publicCallReplay, publicReplay, he,
      find_replay]

/-- The actual corrected call, including all retries, has identical public
replay under the installed swap. Only honest shown positions are excluded. -/
theorem actual_call_replay_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    publicCallReplay shown m.val
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H))
        (enrichedCall D m.val (tapeOf s m.val))).2 =
    publicCallReplay shown m.val
      (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2 := by
  have ha (j : Nat) (hj : j < 8) :
      attemptReplay shown m.val j
        (eval (installed D s (Function.update v (coordinate m k f i) r)
          (H ∘ leafSwap D v m k f i r H)) (attempt D m.val (tapeOf s m.val) j)).2 =
      attemptReplay shown m.val j
        (eval (installed D s v H) (attempt D m.val (tapeOf s m.val) j)).2 := by
    have hnew := global_attempt D s distinct (Function.update v (coordinate m k f i) r)
      m ⟨j,hj⟩ (H ∘ leafSwap D v m k f i r H)
    have hold := global_attempt D s distinct v m ⟨j,hj⟩ H
    rw [hnew,hold]
    by_cases he : (⟨j,hj⟩ : Fin 8) = k
    · cases he
      exact attempt_replay_swap D shown v m _ f i r H old fresh unshown
    · rw [other_attempt D v m m k ⟨j,hj⟩ f i r H old fresh
        (fun eq => he (congrArg Prod.snd eq))]
  have obs := retry_observation_congr shown m.val (attempt D m.val (tapeOf s m.val))
    (attempt D m.val (tapeOf s m.val)) (installed D s v H)
    (installed D s (Function.update v (coordinate m k f i) r)
      (H ∘ leafSwap D v m k f i r H)) ha 7 0 (by decide)
  have pub := congrArg publicObservation obs
  simpa only [public_from_observation, enrichedCall] using pub

/-- M1': equality of the existing published reply of the actual corrected
call. Publication factorisation is the sole honest-code interface premise. -/
theorem actual_corrected_call_reply_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    reply D m.val (tapeOf s m.val)
      (eval (installed D s (Function.update v (coordinate m k f i) r)
        (H ∘ leafSwap D v m k f i r H)) (call D m.val (tapeOf s m.val))) =
    reply D m.val (tapeOf s m.val)
      (eval (installed D s v H) (call D m.val (tapeOf s m.val))) := by
  obtain ⟨g,hg⟩ := reply_factorisation D shown factors
  rw [hg,hg,actual_call_replay_swap D shown s distinct v m k f i r H old fresh unshown]

#print axioms retry_observation_congr
#print axioms actual_call_replay_swap
#print axioms actual_corrected_call_reply_swap
end AspisRR.RoundSalt147
end
