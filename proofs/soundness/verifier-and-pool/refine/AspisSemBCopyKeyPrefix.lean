import AspisSemBCopyCoordinates
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Pure partial inverse for the finite coordinate keys. Its correctness is
proved from the closed registry's injectivity, never assumed by a producer. -/
noncomputable def semBKeyLookup {α β : Type} (key : α → β) (b : β) : Option α := by
  classical
  exact if h : ∃ a, key a=b then some (Classical.choose h) else none

theorem semB_key_lookup_key {α β : Type} (key : α → β) (hi : Function.Injective key) (a : α) :
    semBKeyLookup key (key a)=some a := by
  classical
  unfold semBKeyLookup
  rw [dif_pos (show ∃ x, key x=key a from ⟨a,rfl⟩)]
  apply congrArg some
  apply hi
  exact Classical.choose_spec (show ∃ x, key x=key a from ⟨a,rfl⟩)

theorem semB_key_lookup_sound {α β : Type} (key : α → β) (b : β) (a : α)
    (h : semBKeyLookup key b=some a) : key a=b := by
  classical
  unfold semBKeyLookup at h
  split_ifs at h with he
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec he

def semBIndexByte (n : Nat) : U8 := U8.ofNat (n%256) (by have := Nat.mod_lt n (by decide : 0<256); scalar_tac)

theorem semB_index_byte_cast (i : Usize) : UScalar.cast .U8 i=semBIndexByte i.val := by
  apply UScalar.val_eq_imp
  rw [UScalar.cast_val_eq]
  simp only [semBIndexByte]
  scalar_tac

noncomputable def semBKeyPrefix {N : Nat} {β : Type} (key : Fin N → β) (processed : Nat) (b : β) : U8 :=
  match semBKeyLookup key b with
  | none => core.num.U8.MAX
  | some a => if a.val<processed then semBIndexByte a.val else core.num.U8.MAX

/-- One sparse scatter changes exactly its own key; no full table is reduced. -/
theorem semB_key_prefix_step {N : Nat} {β : Type} [DecidableEq β] (key : Fin N → β) (hi : Function.Injective key)
    (n : Nat) (hn : n<N) (b : β) :
    semBKeyPrefix key (n+1) b=if b=key ⟨n,hn⟩ then semBIndexByte n else semBKeyPrefix key n b := by
  classical
  by_cases hb : b=key ⟨n,hn⟩
  · subst b
    rw [if_pos rfl]
    simp only [semBKeyPrefix,semB_key_lookup_key key hi,Nat.lt_succ_self,ite_true]
  · rw [if_neg hb]
    unfold semBKeyPrefix
    cases he : semBKeyLookup key b with
    | none => rfl
    | some a =>
      have ha : a.val≠n := by
        intro hav
        have e : a=⟨n,hn⟩ := Fin.ext hav
        have hs := semB_key_lookup_sound key b a he
        exact hb (hs.symm.trans (congrArg key e))
      dsimp only
      by_cases hal : a.val<n
      · rw [if_pos hal,if_pos (by omega)]
      · rw [if_neg hal,if_neg (by omega)]

theorem semB_key_prefix_zero {N : Nat} {β : Type} (key : Fin N → β) (b : β) :
    semBKeyPrefix key 0 b=core.num.U8.MAX := by
  unfold semBKeyPrefix
  split <;> simp only [Nat.not_lt_zero,ite_false]

#check semB_key_lookup_key
#check semB_key_lookup_sound
#check semB_index_byte_cast
#check semB_key_prefix_step
#check semB_key_prefix_zero
#print axioms semB_key_lookup_key
#print axioms semB_key_lookup_sound
#print axioms semB_index_byte_cast
#print axioms semB_key_prefix_step
#print axioms semB_key_prefix_zero
end AspisRefine.Semantic
