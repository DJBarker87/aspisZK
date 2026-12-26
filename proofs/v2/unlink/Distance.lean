import unlink.Events

noncomputable section
namespace V2Model.FG.Unlink
open Capacity Finset
open scoped Classical
set_option autoImplicit false
variable {A I K D V B P : Type}
variable [Fintype A] [Fintype I] [Fintype K] [Fintype D] [Fintype V] [Fintype B]
variable (G H : Game A I K D V B P) (E : V → P → Prop) (R : ℕ)

structure Controlled : Prop where
  regular : ∀ t ∈ transcripts G, Regular (G.x t.1 t.2) (G.y t.1) (G.win t.1 t.2)
  cap : ∀ t ∈ transcripts G, exclusions (Fintype.card I) (G.log t.2).length ≤ R

omit [Fintype I] [Fintype K] [Fintype D] [Fintype B] in
theorem complementary (eq : ∀ v π, E v (G.play v π) ↔ E v (H.play v π)) :
    idealSet G (fun v p => ¬ E v p) = (idealSet H E)ᶜ := by
  ext z
  simp [idealSet,eq]

variable [Nonempty A]

theorem compareCounts (g : Controlled G R) (h : Controlled H R)
    (split : Nat.card (K → D) * Nat.card V = Nat.card B * Nat.card (I → A))
    (eq : ∀ v π, E v (G.play v π) ↔ E v (H.play v π)) :
    Fintype.card D * (observed G E).card ≤
      Fintype.card D * (observed H E).card + R * Nat.card (Equiv.Perm A × B) := by
  simp only [Nat.card_eq_fintype_card] at split ⊢
  have a := minorise G (fun v p => ¬ E v p) R g.regular g.cap
  have b := minorise H E R h.regular h.cap
  have c := add_le_add (a.trans (Nat.mul_le_mul_left _ (card_le_card (opposite G E)))) b
  rw [complementary G H E eq, ← Nat.mul_add,card_compl_add_card,← Nat.mul_add] at c
  have low : (Fintype.card D - R) * Fintype.card (Equiv.Perm A × B) ≤
      Fintype.card D * ((observed G E)ᶜ.card + (observed H E).card) := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I → A))
    rw [Fintype.card_prod]
    refine le_trans ?_ (c.trans_eq (by ring))
    rw [Fintype.card_prod, ← mul_assoc, mul_assoc (Fintype.card D - R) (Fintype.card (K → D)),
      ← mul_assoc (Fintype.card (K → D)),split]
    exact le_of_eq (by ring)
  rw [Nat.sub_mul, Nat.mul_add,card_compl,Nat.mul_sub] at low
  have := Nat.mul_le_mul_left (Fintype.card D) (card_le_univ (observed G E))
  omega

def chance (f : Finset (Equiv.Perm A × B)) : ℝ := f.card / (Nat.card (Equiv.Perm A × B) : ℝ)

private theorem ratio {a b d z : ℕ} (dp : 0 < d) (zp : 0 < z)
    (l : d*a ≤ d*b + R*z) (r : d*b ≤ d*a + R*z) :
    |(a : ℝ)/z - b/z| ≤ (R : ℝ)/d := by
  have d' : 0 < (d : ℝ) := by exact_mod_cast dp
  have z' : 0 < (z : ℝ) := by exact_mod_cast zp
  have l' : (d : ℝ)*a ≤ d*b + (R : ℝ)*z := by exact_mod_cast l
  have r' : (d : ℝ)*b ≤ d*a + (R : ℝ)*z := by exact_mod_cast r
  rw [← sub_div,abs_le]
  constructor <;> field_simp <;> linarith

theorem gap [Nonempty B] [Nonempty D] (g : Controlled G R) (h : Controlled H R)
    (split : Nat.card (K → D) * Nat.card V = Nat.card B * Nat.card (I → A))
    (eq : ∀ v π, E v (G.play v π) ↔ E v (H.play v π)) :
    |chance (observed G E) - chance (observed H E)| ≤ (R : ℝ) / Fintype.card D :=
  ratio R Fintype.card_pos Nat.card_pos (compareCounts G H E R g h split eq)
    (compareCounts H G E R h g split fun v π => (eq v π).symm)

#print axioms compareCounts
#print axioms gap
end V2Model.FG.Unlink
