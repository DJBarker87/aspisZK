import Priv.P13.Buckets
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

theorem firstDifference {I : Type} (n : ℕ) (x y : Fin n → I) (s : Finset I)
    (hs : s.card ≤ 21) (ne : collect n x s ≠ collect n y s) :
    ∃ j, x j ≠ y j ∧ ∃ t : Finset I, t.card < 21 ∧ s ⊆ t ∧ ∀ k < j, x k ∈ t := by
  induction n generalizing s with
  | zero => exact False.elim (ne rfl)
  | succ n ih =>
    rw [collect,collect] at ne
    split at ne
    · contradiction
    by_cases eq : x 0 = y 0
    · rw [← eq] at ne
      obtain ⟨j,hn,t,ht,sub,ok⟩ := ih (Fin.tail x) (Fin.tail y) (insert (x 0) s)
        ((Finset.card_insert_le _ _).trans (by omega)) ne
      refine ⟨j.succ,hn,t,ht,(Finset.subset_insert _ _).trans sub,?_⟩
      intro k
      cases k using Fin.cases with
      | zero => exact fun _ => sub (Finset.mem_insert_self ..)
      | succ k => exact fun h => ok k (Fin.succ_lt_succ_iff.mp h)
    · exact ⟨0,eq,s,by omega,fun _ h => h,fun k h => False.elim (Fin.not_lt_zero k h)⟩

def block (j : Fin 64) := (finProdFinEquiv.symm j : Fin 8 × Fin 8).1

theorem wordEq (x y : Prefix) (j : Fin 64)
    (same : x (number (.inr (.inl (block j)))) = y (number (.inr (.inl (block j))))) :
    (challenges x).1.2 j = (challenges y).1.2 j := by
  let k := (finProdFinEquiv.symm j : Fin 8 × Fin 8).2
  let unpack := fun d : Digest =>
    (word.symm ((finFunctionFinEquiv (m := 2^32) (n := 8)).symm d k)).1
  exact congrArg unpack same

theorem stoppedEarly {n : ℕ} (p : Fin (n+1) → Prop) (j : Fin (n+1))
    (lt : earliest p < j) : p (earliest p) := by
  simp only [earliest] at lt ⊢
  split at lt
  next h =>
    rw [dif_pos h]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact False.elim (not_lt.mpr (Fin.le_last _) lt)

attribute [local irreducible] collect challenges
variable (e : Fin orderF ≃ F)
theorem scanStable (x y : Prefix)
    (same : ∀ k : Fin 8, k ≤ (stops e x).scan →
      x (number (.inr (.inl k))) = y (number (.inr (.inl k)))) :
    chooseSet (challenges x).1.2 = chooseSet (challenges y).1.2 := by
  have eq : collect 64 (challenges x).1.2 ∅ = collect 64 (challenges y).1.2 ∅ := by
    by_contra ne
    obtain ⟨j,hn,t,ht,_,sub⟩ := firstDifference _ _ _ _ (by simp) ne
    have lt : (stops e x).scan < block j := lt_of_not_ge fun h => hn (wordEq x y j (same _ h))
    let good := fun k : Fin 8 =>
      21 ≤ ((Finset.univ.filter (fun i : Fin 64 => i.val < 8*k.val+7)).image
        (challenges x).1.2).card
    have hit : good (stops e x).scan := stoppedEarly good _ lt
    apply (not_lt.mpr hit)
    apply lt_of_le_of_lt _ ht
    apply Finset.card_le_card
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    have a := (Finset.mem_filter.mp hk).2
    apply sub
    change (stops e x).scan.val < j.val / 8 at lt
    omega
  unfold chooseSet
  rw [eq]

theorem assembledScan (x : AllWords) (v : Fields) (a : Online.Input) (i : Fin 8) :
    chooseSet (challenges (replies (publicLog x v e a) i)).1.2 =
      chooseSet (challenges (replies (nodes x) i)).1.2 := by
  symm
  apply scanStable e
  intro k hk
  have op := (squeezeSlots (stops e (replies (nodes x) i)) 0 0 k).2
  rw [if_pos (Fin.le_def.mp hk)] at op
  unfold replies answer
  rw [publicLog,absorb]
  simp only [op,Option.map_some,Option.getD_some]
  rfl
#print axioms firstDifference
#print axioms wordEq
#print axioms stoppedEarly
#print axioms scanStable
#print axioms assembledScan
end V2.ZK.Campaign.Seeded.Online.Wire
