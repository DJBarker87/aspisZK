import AspisWorldAgreement55

/-! Round 56, part 3a. `world_agreement55` for an arbitrary relation `S` of shared account pairs, and the relation `Shared56 e` of `history56`: the six pairs of `Shared54` and, when the proposition `e` holds
(the deposit's source account and the withdrawal's destination account have the same key), the pair `(4, 13)`. The proof is the round 55 proof: it uses `S` only through `cross`, `sharedKeys`, `postShared`,
`postDepOnly` and `restWd`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix56
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix22 AspisRefine.BorrowFix54 AspisRefine.BorrowFix55 AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

def Shared56 (e : Prop) (i : Fin 8) (j : Fin 17) : Prop := Shared54 i j ∨ (i = 4 ∧ j = 13 ∧ e)

theorem world_agreement56
    (a : Fin 8 → solana_account_info.AccountInfo) (b : Fin 17 → solana_account_info.AccountInfo)
    (ua : Function.Injective (fun i => (a i).key)) (ub : Function.Injective (fun j => (b j).key))
    (S : Fin 8 → Fin 17 → Prop) (cross : ∀ i j, (a i).key = (b j).key → S i j)
    (sharedKeys : ∀ i j, S i j → (a i).key = (b j).key)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (restD restW w3 : PhysicalAccountState)
    (postShared : ∀ i j, S i j → AspisRefine.BorrowFix55.SameOD55 (w3 (a i).key) (InfoCopy10 cells lamports (b j)))
    (postDepOnly : ∀ i, (∀ j, ¬ S i j) → w3 (a i).key = restW (a i).key)
    (postOther : ∀ k, (∀ i, (a i).key ≠ k) → w3 k = restD k)
    (restWd : ∀ j, (∀ i, ¬ S i j) → restD (b j).key = InfoCopy10 cells lamports (b j))
    (restBoth : ∀ k, (∀ i, (a i).key ≠ k) → (∀ j, (b j).key ≠ k) → restD k = restW k) :
    ∀ k, AspisRefine.BorrowFix55.SameOD55 (EntryWorld22 b cells lamports restW k) (w3 k) := by
  intro k
  by_cases hb : ∃ j, (b j).key = k
  · obtain ⟨j,rfl⟩ := hb
    rw [entry_at22 b ub cells lamports restW j]
    by_cases hs : ∃ i, S i j
    · obtain ⟨i,hi⟩ := hs
      rw [← sharedKeys i j hi]
      exact AspisRefine.BorrowFix55.sameOD_symm55 (postShared i j hi)
    · have none : ∀ i, (a i).key ≠ (b j).key := fun i e => hs ⟨i,cross i j e⟩
      have noShare : ∀ i, ¬ S i j := fun i h => hs ⟨i,h⟩
      rw [postOther _ none,restWd j noShare]
      exact AspisRefine.BorrowFix55.sameOD_refl55 _
  · have notB : ∀ j, (b j).key ≠ k := fun j e => hb ⟨j,e⟩
    unfold EntryWorld22
    rw [dif_neg (by rintro ⟨j,hj⟩; exact notB j hj)]
    by_cases ha : ∃ i, (a i).key = k
    · obtain ⟨i,rfl⟩ := ha
      have noShare : ∀ j, ¬ S i j := fun j h => notB j (sharedKeys i j h).symm
      rw [postDepOnly i noShare]
      exact AspisRefine.BorrowFix55.sameOD_refl55 _
    · have notA : ∀ i, (a i).key ≠ k := fun i e => ha ⟨i,e⟩
      rw [postOther k notA,restBoth k notA notB]
      exact AspisRefine.BorrowFix55.sameOD_refl55 _

#print axioms world_agreement56
end AspisRefine.BorrowFix56
end
