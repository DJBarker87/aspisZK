import AspisWorldAgreement54
import AspisLampClass55

/-! Round 55, part 1c. The world agreement of round 54 up to lamports.

`world_agreement54` equates the deposit's post world and the withdrawal's entry world at every key, which includes the lamports at the six shared accounts and so needs the
lamport equalities `l0 .. l7` of `history54`. `world_agreement55` proves, from the same premises with the three shared-record premises weakened to equality of owner and data
(`SameOD55`), that the two worlds have the same owner and the same data at every key, and nothing about lamports: the deposit changes no lamports at the shared accounts, and a
third party may have changed them since. `lamp_only_of_agreement55` turns this into the hypothesis `LampOnly55` of `lamp_class55`. A statement about functions only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix55
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix22 AspisRefine.BorrowFix54 AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

/-- Two records with the same owner and the same data (lamports are not compared). -/
def SameOD55 (x y : account_write.AccountCopyV1) : Prop :=
  x.copied_owner = y.copied_owner ∧ x.copied_data = y.copied_data

theorem sameOD_refl55 (x : account_write.AccountCopyV1) : SameOD55 x x := ⟨rfl,rfl⟩
theorem sameOD_symm55 {x y : account_write.AccountCopyV1} (h : SameOD55 x y) : SameOD55 y x := ⟨h.1.symm,h.2.symm⟩
theorem sameOD_trans55 {x y z : account_write.AccountCopyV1} (h : SameOD55 x y) (h' : SameOD55 y z) : SameOD55 x z :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem vec_eq_of_val55 (x y : alloc.vec.Vec U8) (h : x.deref.val = y.deref.val) : x = y := by
  rcases x with ⟨xs⟩
  rcases y with ⟨ys⟩
  have same : xs = ys := (Slice.eq_iff _ _).2 (by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using h)
  subst same
  rfl

theorem sameOD_of55 (x y : account_write.AccountCopyV1) (ho : x.copied_owner = y.copied_owner)
    (hd : x.copied_data.deref.val = y.copied_data.deref.val) : SameOD55 x y :=
  ⟨ho,vec_eq_of_val55 _ _ hd⟩

theorem vault_amount_sameOD55 (x y : account_write.AccountCopyV1) (h : SameOD55 x y) : vaultAmount1 x = vaultAmount1 y := by
  unfold vaultAmount1
  rw [h.2]

theorem world_agreement55
    (a : Fin 8 → solana_account_info.AccountInfo) (b : Fin 17 → solana_account_info.AccountInfo)
    (ua : Function.Injective (fun i => (a i).key)) (ub : Function.Injective (fun j => (b j).key))
    (cross : ∀ i j, (a i).key = (b j).key → Shared54 i j)
    (sharedKeys : ∀ i j, Shared54 i j → (a i).key = (b j).key)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (restD restW w3 : PhysicalAccountState)
    (postShared : ∀ i j, Shared54 i j → SameOD55 (w3 (a i).key) (InfoCopy10 cells lamports (b j)))
    (postDepOnly : ∀ i, (∀ j, ¬ Shared54 i j) → w3 (a i).key = restW (a i).key)
    (postOther : ∀ k, (∀ i, (a i).key ≠ k) → w3 k = restD k)
    (restWd : ∀ j, (∀ i, ¬ Shared54 i j) → restD (b j).key = InfoCopy10 cells lamports (b j))
    (restBoth : ∀ k, (∀ i, (a i).key ≠ k) → (∀ j, (b j).key ≠ k) → restD k = restW k) :
    ∀ k, SameOD55 (EntryWorld22 b cells lamports restW k) (w3 k) := by
  intro k
  by_cases hb : ∃ j, (b j).key = k
  · obtain ⟨j,rfl⟩ := hb
    rw [entry_at22 b ub cells lamports restW j]
    by_cases hs : ∃ i, Shared54 i j
    · obtain ⟨i,hi⟩ := hs
      rw [← sharedKeys i j hi]
      exact sameOD_symm55 (postShared i j hi)
    · have none : ∀ i, (a i).key ≠ (b j).key := fun i e => hs ⟨i,cross i j e⟩
      have noShare : ∀ i, ¬ Shared54 i j := fun i h => hs ⟨i,h⟩
      rw [postOther _ none,restWd j noShare]
      exact sameOD_refl55 _
  · have notB : ∀ j, (b j).key ≠ k := fun j e => hb ⟨j,e⟩
    unfold EntryWorld22
    rw [dif_neg (by rintro ⟨j,hj⟩; exact notB j hj)]
    by_cases ha : ∃ i, (a i).key = k
    · obtain ⟨i,rfl⟩ := ha
      have noShare : ∀ j, ¬ Shared54 i j := fun j h => notB j (sharedKeys i j h).symm
      rw [postDepOnly i noShare]
      exact sameOD_refl55 _
    · have notA : ∀ i, (a i).key ≠ k := fun i e => ha ⟨i,e⟩
      rw [postOther k notA,restBoth k notA notB]
      exact sameOD_refl55 _

theorem lamp_only_of_agreement55 (s t : PhysicalAccountState) (h : ∀ k, SameOD55 (t k) (s k)) : LampOnly55 s t :=
  fun k => ⟨(h k).1,(h k).2⟩

#print axioms vec_eq_of_val55
#print axioms vault_amount_sameOD55
#print axioms world_agreement55
#print axioms lamp_only_of_agreement55
end AspisRefine.BorrowFix55
end
