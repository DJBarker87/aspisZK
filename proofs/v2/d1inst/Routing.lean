import d1sound.Adaptive
noncomputable section
namespace V2Model.D1Inst
open FG.Unlink Redirect3 Redirect3.Pin FG V2.Redirect2 V2.Campaign V2.Redirect
open scoped Classical V2.Sound.Concrete

/-- The ideal game imported by the candidate indexes both accounts and
payment rows by the account count. A single row cannot refer to change. -/
theorem singleSource (a : Routing 1) (i : Fin 1) :
    ∃ s, a.source i = .inl s := by
  cases e : a.source i with
  | inl s => exact ⟨s,rfl⟩
  | inr j => have := a.past i j e; omega

theorem distinctAccounts {m : ℕ} (a : Routing m) {i j : Fin m} (h : i ≠ j) :
    a.ownerAt i ≠ a.ownerAt j := fun eq => h (a.ownerAt.injective eq)

/-- A fixed successful opening cannot provide the total family in Wallet.link. -/
theorem noConstant {I V : Type} {n r k : ℕ} {g : Game d1 I V 1 n r k}
    (W : Wallet g) (i : I) (a : Input20) :
    ¬ ∀ x, opening (W.data x i).2.1.val = a := by
  intro all
  have atKey (x : Keys 1) : keyPart a = x 0 := by
    rw [← all x, W.link, Note.input, Subsingleton.elim (g.spend x i).key 0]
    exact keyPart_joinInput _ _
  have eq := (atKey (fun _ _ => 0)).symm.trans (atKey (fun _ _ => 1))
  exact zero_ne_one (α := V2.Sound.M) (congrFun eq 0)

theorem allKeys {I V : Type} {n r k Q : ℕ} {g : Game d1 I V 1 n r k}
    (W : Wallet g) {law : PMF (Keys 1)} (m : Redirect3.Pin.Meter g W law Q)
    (x : Keys 1) : x ∈ law.support := by
  rw [show law = _ from m.keys]
  exact V2.ZK.mem_support_uniformOfFintype x

#print axioms singleSource
#print axioms distinctAccounts
#print axioms noConstant
#print axioms allKeys
end V2Model.D1Inst
