import F2AverageReplyBits

/-! Symbolic upper bound on the size of the actual witness type. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.ReplyBits
open Classical WitnessHardnessN1
open AspisR1.SpendRelation (Wspend)
open AspisV8R15.ExactTowerBase (M31Exact)

def Fits (X : Type) [Fintype X] (n : Nat) := Fintype.card X ≤ 2^n

theorem pack {X Y : Type} [Fintype X] [Fintype Y] {m n : Nat}
    (a : Fits X m) (b : Fits Y n) : Fits (X × Y) (m+n) := by
  rw [Fits,Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul a b

theorem array {X : Type} [Fintype X] {n : Nat} (a : Fits X n) (m : Nat) :
    Fits (Fin m → X) (n*m) := by
  rw [Fits,Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left a m

abbrev Fields := Fin (2^30) × Fin (2^30) × Fin (2^30) × Key × Key ×
  (Fin 24 → Bool × Key) × Key × M31Exact × Key × M31Exact × Key × Key × Key × Key

def fields (w : Wspend) : Fields :=
  (w.inputValue,w.outputValue,w.changeValue,w.sk,w.salt,w.path,w.pair.firstCommitment,
   w.pair.secondOccupied,w.pair.secondCommitment,w.pair.secondOccupancyInverse,
   w.recipientOwner,w.recipientSalt,w.changeOwner,w.changeSalt)

theorem fields_injective : Function.Injective fields := by
  intro u v h
  rcases u with ⟨_,_,_,_,_,_,⟨_,_,_,_⟩,_,_,_,_⟩
  rcases v with ⟨_,_,_,_,_,_,⟨_,_,_,_⟩,_,_,_,_⟩
  simp only [fields,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

attribute [local irreducible] Fits

theorem fields_fit : Fits Fields 8112 := by
  have b : Fits Bool 1 := by rw [Fits,Fintype.card_bool]; exact le_rfl
  have c : Fits M31Exact 31 := by rw [Fits,ZMod.card]; decide
  have d : Fits (Fin (2^30)) 30 := by rw [Fits,Fintype.card_fin]
  have k : Fits Key 248 := array c 8
  have h := pack d (pack d (pack d (pack k (pack k (pack (array (pack b k) 24)
    (pack k (pack c (pack k (pack c (pack k (pack k (pack k k))))))))))))
  exact h

theorem witness_code_exists : Nonempty (Wspend ↪ (Fin 8112 → Bool)) := by
  have h : Nonempty (Fields ↪ (Fin 8112 → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    have hh := fields_fit
    rw [Fits] at hh
    exact hh
  exact ⟨(⟨fields,fields_injective⟩ : Wspend ↪ Fields).trans (Classical.choice h)⟩

#print axioms pack
#print axioms array
#print axioms fields_injective
#print axioms fields_fit
#print axioms witness_code_exists
end AspisE2E.F2Average.ReplyBits
