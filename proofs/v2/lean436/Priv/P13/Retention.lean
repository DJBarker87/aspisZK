import Priv.P13.Folded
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

variable (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (i : Fin 8) (j : Inactive)
theorem off (l : Log) (no : ¬needed e w l i 200) : next e c w l (top i) = none := by
  simp only [top,next,if_true,if_neg no]

attribute [local irreducible] next needed
local notation "lo" => Fin.val (order (bottom i j))
local notation "hi" => Fin.val (order (top i))

/-- From the inactive leaf up to the folded root no transcript slots intervene.
If the leaf key remains absent, the whole tree must have been skipped. -/
theorem skipped (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Labels m radix)
    (r : ℕ) (clocked : ∀ k, (order (p k)).val = r+k.val) (enough : hi < r+m)
    (mid : lo < r → r ≤ hi → ¬needed e w l i 200) (after : hi < r → l (top i) = none)
    (miss : (replaySlots R e c w m p l h y).2 (parked w i j) = none) :
    (replaySlots R e c w m p l h y).1 (top i) = none := by
  induction m generalizing r l h with
  | zero => exact after enough
  | succ m ih =>
    rw [replaySlots] at miss ⊢
    have now : (order (p 0)).val = r := by simpa using clocked 0
    have time : lo < hi := times i j
    refine ih _ _ _ _ (r+1) ?_ (by omega) ?_ ?_ miss
    · intro k
      rw [Fin.tail,clocked,Fin.val_succ]; omega
    · intro a b
      have no : ¬needed e w l i 200 := by
        by_cases earlier : lo < r
        · exact mid earlier (by omega)
        have atLeaf : p 0 = bottom i j := order.injective (Fin.ext (by omega))
        intro ok
        have absent := absentBefore R e c w i j _ _ _ _ _ miss
        rw [atLeaf,paddingKey e c w i j l ok] at absent
        simp only [Option.isSome_some,if_true,askKey,Option.getD_some,save,Function.update_self]
          at absent
        contradiction
      cases eq : p 0 with
      | inl q => exact fun yes => no ((fixed e w i l _ _ q.1 q.2).mp yes)
      | inr q =>
        obtain ⟨a₁,b₁⟩ := q
        rw [eq] at now
        exact False.elim (noRead i j a₁ b₁ (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega)))
    · intro a
      by_cases done : hi < r
      · have ne : top i ≠ p 0 := fun eq => by rw [← eq] at now; omega
        rw [record,Function.update_of_ne ne,after done]
      have atRoot : p 0 = top i := order.injective (Fin.ext (by omega))
      rw [atRoot,off e c w i l (mid (by omega) (by omega)),record,Function.update_self]
      rfl

theorem usedTree (l : Log) (s : Sound.Sample) (paths : Log)
    (ok : finish e w l = .published i s paths) (yes : (paths (top i)).isSome = true) :
    l (top i) ≠ none := by
  unfold finish at ok
  split at ok
  · unfold conclude at ok
    split at ok
    · contradiction
    · obtain ⟨rfl,rfl,rfl⟩ := Outcome.published.inj ok
      rw [release] at yes
      split at yes
      · intro bad; rw [bad] at yes; contradiction
      · contradiction
  · split_ifs at ok

#print axioms off
#print axioms skipped
#print axioms usedTree
end V2.ZK.Campaign.Seeded.Online.Wire
