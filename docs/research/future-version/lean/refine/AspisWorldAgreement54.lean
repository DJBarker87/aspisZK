import AspisDepositPost54
import AspisWithdrawPhysical22

/-! Round 54, part 2a. World agreement between the deposit's post state and the withdrawal's entry state.

The deposit's eight entry accounts `a` and the withdrawal's seventeen `b` share six accounts: master (`a 0`, `b 0`), lane (`a 1`, `b 2`), page (`a 2`, `b 3`), mint (`a 3`, `b 11`),
vault (`a 6`, `b 12`) and the Token program (`a 7`, `b 15`) (`Shared54`). `world_agreement54` is a statement about total worlds, not about the eight and seventeen
entries: the deposit's post world `w3` and the withdrawal's entry world `EntryWorld22 b cells lamports restW` are equal at every public key, given
* the two entry key tables are injective, the shared accounts have equal keys, and no other pair of accounts has equal keys (`cross`);
* at a shared pair, the deposit's post record is the withdrawal's entry record (`postShared`);
* a deposit account with no counterpart keeps, in the deposit's post world, the value the withdrawal's background gives it (`postDepOnly`); a withdrawal account
  with no counterpart has, in the deposit's background world, the value of its entry record (`restD`); the two backgrounds agree elsewhere (`restBoth`).
The last three are choices of the two background worlds; nothing about the withdrawal's images is used. A pure statement about functions; no emitted code is run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix22
attribute [local instance] Classical.propDecidable

def Shared54 (i : Fin 8) (j : Fin 17) : Prop :=
  (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 11) ∨ (i = 6 ∧ j = 12) ∨ (i = 7 ∧ j = 15)

theorem world_agreement54
    (a : Fin 8 → solana_account_info.AccountInfo) (b : Fin 17 → solana_account_info.AccountInfo)
    (ua : Function.Injective (fun i => (a i).key)) (ub : Function.Injective (fun j => (b j).key))
    (cross : ∀ i j, (a i).key = (b j).key → Shared54 i j)
    (sharedKeys : ∀ i j, Shared54 i j → (a i).key = (b j).key)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (restD restW w3 : PhysicalAccountState)
    (postShared : ∀ i j, Shared54 i j → w3 (a i).key = InfoCopy10 cells lamports (b j))
    (postDepOnly : ∀ i, (∀ j, ¬ Shared54 i j) → w3 (a i).key = restW (a i).key)
    (postOther : ∀ k, (∀ i, (a i).key ≠ k) → w3 k = restD k)
    (restWd : ∀ j, (∀ i, ¬ Shared54 i j) → restD (b j).key = InfoCopy10 cells lamports (b j))
    (restBoth : ∀ k, (∀ i, (a i).key ≠ k) → (∀ j, (b j).key ≠ k) → restD k = restW k) :
    EntryWorld22 b cells lamports restW = w3 := by
  funext k
  by_cases hb : ∃ j, (b j).key = k
  · obtain ⟨j,rfl⟩ := hb
    rw [entry_at22 b ub cells lamports restW j]
    by_cases hs : ∃ i, Shared54 i j
    · obtain ⟨i,hi⟩ := hs
      rw [← sharedKeys i j hi]
      exact (postShared i j hi).symm
    · have none : ∀ i, (a i).key ≠ (b j).key := fun i e => hs ⟨i,cross i j e⟩
      have noShare : ∀ i, ¬ Shared54 i j := fun i h => hs ⟨i,h⟩
      rw [postOther _ none,restWd j noShare]
  · have notB : ∀ j, (b j).key ≠ k := fun j e => hb ⟨j,e⟩
    unfold EntryWorld22
    rw [dif_neg (by rintro ⟨j,hj⟩; exact notB j hj)]
    by_cases ha : ∃ i, (a i).key = k
    · obtain ⟨i,rfl⟩ := ha
      have noShare : ∀ j, ¬ Shared54 i j := fun j h => notB j (sharedKeys i j h).symm
      exact (postDepOnly i noShare).symm
    · have notA : ∀ i, (a i).key ≠ k := fun i e => ha ⟨i,e⟩
      rw [postOther k notA,restBoth k notA notB]

theorem info_ext54 (x y : account_write.AccountCopyV1) (ho : x.copied_owner = y.copied_owner)
    (hl : x.copied_lamports = y.copied_lamports) (hd : x.copied_data.deref.val = y.copied_data.deref.val) : x = y :=
  copy_ext54 x y ho hl hd

#print axioms world_agreement54
#print axioms info_ext54
end AspisRefine.BorrowFix54
end
