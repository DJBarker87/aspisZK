import P5.Rate

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO

variable {X Y : Type} [Fintype X] [Nonempty X]

theorem outside_abort (m : Finset Y) (g : X → Y)
    (mass : ∀ y, prob (event fun x => g x = y) ≤ atom)
    (size : (m.card : ℚ) = base) (n : ℕ) :
    prob (event fun x => outsideDraw m g n x = none) ≤ (base * atom)^n := by
  have reject : prob (event fun x => g x ∈ m) ≤ base * atom := by
    rw [← size]
    exact charge m (fun y => event fun x => g x = y)
      (fun x hx => ⟨g x,by rw [occurs] at hx; exact hx,by rw [occurs]⟩) (fun y _ => mass y)
  induction n with
  | zero => simp only [outsideDraw,certain,pow_zero,le_refl]
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    let fail := fun x => g x ∈ m
    let rest := fun x => outsideDraw m g n x = none
    apply le_trans (b := prob (event fun x => fail (e x).1 ∧ rest (e x).2))
    · apply prob_mono
      intro x hx
      rw [occurs,outsideDraw] at hx
      split at hx
      · exact occurs.mpr ⟨by assumption,hx⟩
      · contradiction
    rw [transport e (fun a => fail a.1 ∧ rest a.2),independent,pow_succ']
    exact mul_le_mul reject ih (by unfold prob; positivity)
      (mul_nonneg ((by norm_num : (0:ℚ) ≤ 200).trans base_lower) atom_nonneg)

def triple (g : X → Option Y) (x : Fin 3 → X) : Option (Fin 3 ↪ Y) :=
  if h : ∃ y : Fin 3 ↪ Y, ∀ j, g (x j) = some (y j) then some h.choose else none

attribute [-instance] Fintype.decidablePiFintype in
theorem triple_abort (g : X → Option Y) {a b : ℚ}
    (ha : prob (event fun x => g x = none) ≤ a)
    (hb : ∀ y, prob (event fun x => g x = some y) ≤ b) (pos : 0 ≤ b) :
    prob (event fun x => triple g x = none) ≤ 3*a + 3*b := by
  let next := fun i : Fin 3 => i+1
  let miss := fun i : Fin 3 => event fun x : Fin 3 → X => g (x i) = none
  let dup := fun i : Fin 3 => event fun x : Fin 3 → X =>
    ∃ y, g (x i) = some y ∧ g (x (next i)) = some y
  have one (i) : prob (miss i) ≤ a := by
    let e := Equiv.piSplitAt i (fun _ => X)
    have l := sections e (fun _ => event fun u => g u = none) (fun _ => ha)
    simpa only [miss,e,occurs,Equiv.piSplitAt,Equiv.coe_fn_mk] using l
  have two (i) : prob (dup i) ≤ b := by
    let e := Equiv.piSplitAt i (fun _ => X)
    let j : {j : Fin 3 // j ≠ i} := ⟨next i,(by revert i; decide)⟩
    let D := fun z : {j : Fin 3 // j ≠ i} → X => event fun u =>
      ∃ y, g u = some y ∧ g (z j) = some y
    have bound (z) : prob (D z) ≤ b := by
      unfold D
      cases h : g (z j) with
      | none => simpa [event,prob] using pos
      | some y => simpa using hb y
    apply le_trans _ (sections e D bound)
    apply prob_mono
    intro x hx
    rw [occurs]
    simpa [e,D,dup,j,Equiv.piSplitAt] using hx
  have cost (D : Fin 3 → Finset (Fin 3 → X)) (c : ℚ) (h : ∀ i, prob (D i) ≤ c) :
      prob (univ.biUnion D) ≤ 3*c := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      charge univ D (E := univ.biUnion D) (fun _ hx => mem_biUnion.mp hx) (fun i _ => h i)
  apply le_trans _ (prob_join (cost miss a one) (cost dup b two))
  apply prob_mono
  intro x hx
  rw [occurs,triple] at hx
  by_contra bad
  have ok (i) : ∃ y, g (x i) = some y := by
    cases he : g (x i) with
    | some y => exact ⟨y,rfl⟩
    | none => exact False.elim (bad (mem_union_left _ (mem_biUnion.mpr
        ⟨i,mem_univ _,occurs.mpr he⟩)))
  choose y hy using ok
  have diff (i) : y i ≠ y (next i) := fun eq =>
    bad (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,occurs.mpr
      ⟨y i,hy i,(hy _).trans (congrArg some eq.symm)⟩⟩))
  have inj : Function.Injective y := by
    intro i j eq
    by_contra ne
    have order : ∀ i j : Fin 3, i ≠ j → j = next i ∨ i = next j := by decide
    rcases order i j ne with rfl|rfl
    · exact diff _ eq
    · exact diff _ eq.symm
  rw [dif_pos (show ∃ z : Fin 3 ↪ Y, ∀ j, g (x j) = some (z j) from
    ⟨⟨y,inj⟩,hy⟩)] at hx
  contradiction

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

def circles (e : Fin orderF ≃ F) :=
  triple (outsideDraw Record.excluded (reduce e) 16)

theorem circle_abort (e : Fin orderF ≃ F) :
    prob (event fun x => circles e x = none) ≤ Rate.circle := by
  have size : (Record.excluded.card : ℚ) = base := by
    rw [Record.excluded_size,p,Nat.cast_sub (by decide),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rfl
  exact triple_abort _ (outside_abort _ _ (reduction e f_size) size 16)
    (outside_mass _ _ (reduction e f_size) size 16) accepted_bound.1

#print axioms outside_abort
#print axioms triple_abort
#print axioms circle_abort
end V2.Sound.RO
