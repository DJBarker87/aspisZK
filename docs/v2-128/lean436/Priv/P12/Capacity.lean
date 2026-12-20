import Priv.P12.Wire

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (u : Locations) (a : Layers)
def absent (n : ℕ) := (active u n).image sibling \ active u n

theorem parents (n : ℕ) :
    (absent u n).card + (active u n).card ≤ 2*(active u (n+1)).card := by
  let s := active u (n+1)
  let f := fun i : ℕ => 2*i
  let g := fun i : ℕ => 2*i+1
  have sub : absent u n ∪ active u n ⊆ s.image f ∪ s.image g := by
    intro i hi
    obtain ⟨j,hj⟩ : ∃ j, i = u j / 2^n ∨ i = sibling (u j / 2^n) := by
      rcases Finset.mem_union.mp hi with h|h
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
        exact ⟨j,.inr rfl⟩
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨j,.inl rfl⟩
    have seen : u j / 2^(n+1) ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [pow_succ,← Nat.div_div_eq_div_mul] at seen
    have same : i / 2 = u j / 2^n / 2 := by
      unfold sibling at hj
      generalize u j / 2^n = q at hj ⊢
      split at hj <;> omega
    rw [← same] at seen
    rcases (show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega) with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,seen,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,seen,h⟩)
  rw [← Finset.card_union_of_disjoint (show Disjoint (absent u n) (active u n) from
    Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy)),two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

def used (d : ℕ) := ((List.range d).flatMap fun n =>
  ((absent u n).sort (· ≤ ·)).flatMap fun i => octets (a n i)).length

theorem amount (n : ℕ) : used u a (n+1) = used u a n + 32*(absent u n).card := by
  have eq (l : List ℕ) : (l.flatMap fun i => octets (a n i)).length = 32*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,octets,List.length_ofFn]
      omega
  rw [used,List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton,
    eq,Finset.length_sort]
  rfl

def cap (b n : ℕ) := min 21 (b / 2^n + 1)
def allowance (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => allowance b k + cap b (k+2)

variable {b : ℕ} (h : ∀ j, u j ≤ b)
include h
theorem countActive (n : ℕ) : (active u n).card ≤ cap b n := by
  apply le_min
  · exact Finset.card_image_le.trans (by simp)
  apply le_trans _ (Finset.card_range _).le
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h j)))

theorem levels (k : ℕ) :
    used u a (k+2) ≤ 32*(allowance b k + 2*(active u (k+2)).card) := by
  induction k with
  | zero =>
    have sub : (active u 1).card ≤ (active u 0).card := by
      have eq : active u 1 = (active u 0).image (· / 2) := by
        simp [active,Finset.image_image,Function.comp_def]
      rw [eq]
      exact Finset.card_image_le
    have x := parents u 0
    have y := parents u 1
    rw [amount,amount,allowance,show used u a 0 = 0 by rfl]
    norm_num at x y ⊢
    omega
  | succ k ih =>
    have x := countActive u h (k+2)
    have y := parents u (k+2)
    rw [amount,allowance]
    rw [show k+1+2 = k+2+1 by omega]
    omega

omit h in
theorem capacities (l : Log) (i : Fin 8) :
    (missing l i 0).length ≤ 32*347 ∧ (missing l i 1).length ≤ 32*347 ∧
    (missing l i 2).length ≤ 32*307 := by
  have bound (t : Fin 3) (m : ℕ) (ok : ∀ j, location t (indices l i j) ≤ m) :
      (missing l i t).length ≤ 32*(allowance m 19 + 2*cap m 21) :=
    (levels _ (layer l i t) ok 19).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (countActive _ ok 21)) _))
  exact ⟨(bound 0 2097151 (fun _ => Nat.le_of_lt_succ (Exchange.line _).isLt)).trans (by decide),
    (bound 1 2097151 (fun _ => Nat.le_of_lt_succ (Exchange.line _).isLt)).trans (by decide),
    (bound 2 524287 (fun j => Nat.le_of_lt_succ (indices l i j).1.isLt)).trans (by decide)⟩

#print axioms parents
#print axioms levels
#print axioms capacities
end V2.ZK.Campaign.Seeded.Online.Wire
