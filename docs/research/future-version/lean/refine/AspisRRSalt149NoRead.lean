import AspisRRSalt149Exchange

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt149
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148
attribute [local instance] Classical.propDecidable

def observableGood {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (r : State)
    (H : Bytes → State) (post : Reply → Program Bytes State Input) : Prop :=
  openingSafe D shown s v m k f i H ∧
    ¬ readsThree D s v m k f i r H (afterCall D s v m H post)

private theorem swap_twice (H : Bytes → State) (a b : Bytes) :
    (H ∘ Equiv.swap a b) ∘ Equiv.swap a b = H := by
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_self]

/-- The event itself, not only the view on its forward branch, is preserved.
All three possible adversary reads remain in the event definition. -/
theorem observable_good_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    observableGood D shown s (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) post ↔
      observableGood D shown s v m k f i r H post := by
  have safe := opening_safe_swap D shown s distinct v m k f i r H old fresh
  have reads := reads_three_exchange D s v m k f i r H
  have rev := leaf_swap_reverse D v m k f i r H old fresh
  constructor
  · rintro ⟨hs,hn⟩
    have backInj : Function.Injective
        (Function.update (Function.update v (coordinate m k f i) r)
          (coordinate m k f i) (v (coordinate m k f i))) := by
      rw [update_back]; exact old
    have back := after_call_no_read_swap D shown factors s distinct
      (Function.update v (coordinate m k f i) r) m k f i (v (coordinate m k f i))
      (H ∘ leafSwap D v m k f i r H) post fresh backInj hs hn
    rw [rev, update_back] at back
    have twice : (H ∘ leafSwap D v m k f i r H) ∘ leafSwap D v m k f i r H = H :=
      swap_twice H _ _
    rw [twice] at back
    refine ⟨safe.mp hs, ?_⟩
    rw [← back]
    exact fun hit => hn ((reads _ old fresh).mpr hit)
  · rintro ⟨hs,hn⟩
    have same := after_call_no_read_swap D shown factors s distinct v m k f i r H post
      old fresh hs hn
    refine ⟨safe.mpr hs, ?_⟩
    rw [← same]
    exact fun hit => hn ((reads _ old fresh).mp hit)

/-- Exact masked observable-score transport. The old salt may be tested by
an arbitrary function of the complete adversary view; neither honest internal
logs nor the proof-only payload prefix are delivered to that function. -/
theorem observable_score_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (score : State → View Bytes State Input → ℚ) :
    (if observableGood D shown s (Function.update v (coordinate m k f i) r) m k f i
        (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) post then
      score r (afterCall D s (Function.update v (coordinate m k f i) r) m
        (H ∘ leafSwap D v m k f i r H) post) else 0) =
    (if observableGood D shown s v m k f i r H post then
      score r (afterCall D s v m H post) else 0) := by
  rw [observable_good_swap D shown factors s distinct v m k f i r H post old fresh]
  by_cases good : observableGood D shown s v m k f i r H post
  · rw [if_pos good, if_pos good,
      ← after_call_no_read_swap D shown factors s distinct v m k f i r H post
        old fresh good.1 good.2]
  · rw [if_neg good, if_neg good]

#print axioms observable_good_swap
#print axioms observable_score_swap
end AspisRR.RoundSalt149
end
