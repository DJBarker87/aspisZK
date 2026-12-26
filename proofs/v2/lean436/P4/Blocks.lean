import P4.Draw

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO

variable {Y : Type} {f : ℕ} [NeZero f]

def reduce (e : Fin f ≃ Y) (x : Digest) := e ⟨x.val % f,Nat.mod_lt _ (NeZero.pos _)⟩

theorem reduction (e : Fin f ≃ Y) (size : (f : ℚ) = base^5) (y : Y) :
    prob (event fun x => reduce e x = y) ≤ atom := by
  let s := event fun x => reduce e x = y
  let c := ⌈(radix : ℚ) / f⌉₊
  have h : radix ≤ c*f := by
    have h' := (div_le_iff₀ (show (0 : ℚ) < f by exact_mod_cast NeZero.pos f)).mp
      (Nat.le_ceil ((radix : ℚ) / f))
    exact_mod_cast h'
  have sub : s.image (fun x => x.val / f) ⊆ range c := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (x.isLt.trans_le h))
  have inj : Set.InjOn (fun x : Digest => x.val / f) s := by
    intro x hx z hz eq
    have he := e.injective ((occurs.mp hx).trans (occurs.mp hz).symm)
    have hr : x.val % f = z.val % f := congrArg Fin.val he
    change x.val / f = z.val / f at eq
    apply Fin.ext
    exact (Nat.mod_add_div _ f).symm.trans (by rw [hr,eq,Nat.mod_add_div])
  have card := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at card
  change (s.card : ℚ) / Fintype.card Digest ≤ _
  rw [Fintype.card_fin]
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr card) (Nat.cast_nonneg _))
  unfold c radix atom
  rw [Nat.cast_pow,Nat.cast_ofNat,size]

variable {X : Type} [Fintype X] [Nonempty X]

def outsideDraw (m : Finset Y) (g : X → Y) :
    (n : ℕ) → (Fin n → X) → Option (Outside m)
  | 0, _ => none
  | n+1, x =>
    if h : g (x 0) ∈ m then outsideDraw m g n (Fin.tail x)
    else some ⟨g (x 0),h⟩

attribute [-instance] Fintype.decidablePiFintype in
theorem outside_mass (m : Finset Y) (g : X → Y) (mass : ∀ y, prob (event fun x => g x = y) ≤ atom)
    (size : (m.card : ℚ) = base) (n : ℕ) (y : Outside m) :
    prob (event fun x => outsideDraw m g n x = some y) ≤ accepted := by
  have reject : prob (event fun x => g x ∈ m) ≤ base * atom := by
    rw [← size]
    exact charge m (fun y => event fun x => g x = y)
      (fun x hx => ⟨g x,by rw [occurs] at hx; exact hx,by rw [occurs]⟩) (fun y _ => mass y)
  induction n with
  | zero => simpa [outsideDraw,event,prob] using accepted_bound.1
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    let fail := fun x => g x ∈ m
    let hit := fun x => outsideDraw m g n x = some y
    have first := sections e (fun _ => event fun x => g x = y.val) (fun _ => mass y.val)
    have rest : prob (event fun w => fail (e w).1 ∧ hit (e w).2) ≤ base * atom * accepted := by
      rw [transport e (fun a => fail a.1 ∧ hit a.2), independent fail hit]
      exact mul_le_mul reject ih (by unfold prob; positivity)
        (mul_nonneg ((by norm_num : (0:ℚ) ≤ 200).trans base_lower) atom_nonneg)
    apply le_trans _ ((prob_join first rest).trans_eq ?_)
    · apply prob_mono
      intro w hw
      rw [occurs,outsideDraw] at hw
      rw [mem_union]
      split at hw
      · rename_i h
        exact .inr (occurs.mpr ⟨h,hw⟩)
      · left
        rw [occurs,occurs]
        exact congrArg Subtype.val (Option.some.inj hw)
    · have hn : 1 - base * atom ≠ 0 := by
        intro hz
        have large := small_atom
        have up : base < (2:ℚ)^70 := (sub_lt_self _ zero_lt_one).trans
          (pow_lt_pow_right₀ (by norm_num) (by decide : 31 < 70))
        have ha : 0 < atom := atom_nonneg.lt_of_ne (by intro he; rw [← he] at hz; norm_num at hz)
        linarith only [hz,large,mul_lt_mul_of_pos_right up ha]
      have ha : accepted * (1 - base * atom) = atom := div_mul_cancel₀ _ hn
      linarith only [ha]


variable {n : ℕ} {Z : Type}

def pack (g : X → Option Y) (decode : (Fin n → Y) ≃ Z) (x : Fin n → X) : Option Z :=
  if h : ∀ i, ∃ y, g (x i) = some y then some (decode (fun i => Classical.choose (h i)))
  else none

theorem packed (g : X → Option Y) (decode : (Fin n → Y) ≃ Z) {a : ℚ}
    (law : ∀ y, prob (event fun x => g x = some y) ≤ a) (z : Z) :
    prob (event fun x => pack g decode x = some z) ≤ a^n := by
  let s := fun i => event fun x => g x = some (decode.symm z i)
  have sub : (event fun x => pack g decode x = some z) ⊆ Fintype.piFinset s := by
    intro x hx
    rw [occurs,pack] at hx
    split at hx
    · rename_i h
      rw [Fintype.mem_piFinset]
      intro i
      unfold s
      rw [occurs,← Option.some.inj hx,Equiv.symm_apply_apply]
      exact Classical.choose_spec (h i)
    · contradiction
  apply (prob_mono sub).trans
  rw [prob,Fintype.card_piFinset,Fintype.card_pi_const,Nat.cast_pow,Nat.cast_prod]
  rw [← show ∏ _ : Fin n, a = a^n by simp]
  rw [← show (∏ _ : Fin n, (Fintype.card X : ℚ)) = _ from
    (by simp : (∏ _ : Fin n, (Fintype.card X : ℚ)) = (Fintype.card X : ℚ)^n), ← prod_div_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => law _)

#print axioms packed
#print axioms reduction
#print axioms outside_mass
end V2.Sound.RO
