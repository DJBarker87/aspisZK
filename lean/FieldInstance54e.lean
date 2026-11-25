import LateRows
import PrivacyGame

/-! Field pass 54 (FieldInstance54e).  NEW file; generic lemmas, no field specialisation.
(1) cube of a constant, degree-27 closure and the degree of a power of one coordinate, giving terminalDegree for the zero
    terminal at a public record whose weight table is zero;  (2) the opening fibre of a circle point whose coordinates lie
    in a subfield, evaluated on base-valued coefficient vectors, lies in the subfield (geometry from base-valued query
    points);  (3) mass under `uniform` is at most 1. -/
noncomputable section
open Classical
open scoped BigOperators
namespace FieldInstance54e
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRows PTOP.PrivacyGame
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

section Degree
variable {F : Type*} [Field F]

theorem cube_const (n : ℕ) (c : F) : cube n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => simp [cube]
  | succ n ih => simp only [cube, ih]; ring

theorem cube_zero (n : ℕ) : cube n (fun _ : List F => (0 : F)) = 0 := by
  rw [cube_const]; simp

theorem deg_add : ∀ (n : ℕ) (alpha : Fin n → F) (O1 O2 : List F → F),
    Degree27 n alpha O1 → Degree27 n alpha O2 → Degree27 n alpha (fun x => O1 x + O2 x)
  | 0, _, _, _, _, _ => trivial
  | n + 1, alpha, O1, O2, h1, h2 => by
    obtain ⟨⟨p1, hp1, he1⟩, h1'⟩ := h1
    obtain ⟨⟨p2, hp2, he2⟩, h2'⟩ := h2
    refine ⟨⟨p1 + p2, lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hp1 hp2), fun X => ?_⟩,
      deg_add n _ _ _ h1' h2'⟩
    rw [Polynomial.eval_add, he1, he2]
    exact (cube_add n _ _).symm

theorem deg_smul : ∀ (n : ℕ) (alpha : Fin n → F) (c : F) (O : List F → F),
    Degree27 n alpha O → Degree27 n alpha (fun x => c * O x)
  | 0, _, _, _, _ => trivial
  | n + 1, alpha, c, O, h => by
    obtain ⟨⟨p, hp, he⟩, h'⟩ := h
    refine ⟨⟨Polynomial.C c * p, lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hp, fun X => ?_⟩,
      deg_smul n _ c _ h'⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, he]
    exact (cube_mul n c _).symm

theorem deg_const : ∀ (n : ℕ) (alpha : Fin n → F) (c : F), Degree27 n alpha (fun _ => c)
  | 0, _, _ => trivial
  | n + 1, alpha, c => by
    refine ⟨⟨Polynomial.C (2 ^ n * c), by rw [Polynomial.natDegree_C]; norm_num, fun X => ?_⟩, deg_const n _ c⟩
    simp [cube_const]

theorem deg_pow : ∀ (n : ℕ) (alpha : Fin n → F) (j i : ℕ), i < 28 →
    Degree27 n alpha (fun x => (x.getD j 0) ^ i)
  | 0, _, _, _, _ => trivial
  | n + 1, alpha, j, i, hi => by
    refine ⟨?_, ?_⟩
    · cases j with
      | zero =>
        refine ⟨Polynomial.C (2 ^ n) * Polynomial.X ^ i, ?_, fun X => ?_⟩
        · refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_X_pow]; exact hi
        · simp only [List.getD_cons_zero]
          rw [cube_const]; simp
      | succ j' =>
        refine ⟨Polynomial.C (cube n (fun s => (s.getD j' 0) ^ i)), by simp, fun X => ?_⟩
        simp
    · cases j with
      | zero => simp only [List.getD_cons_zero]; exact deg_const n _ _
      | succ j' => simp only [List.getD_cons_succ]; exact deg_pow n _ j' i hi

theorem deg_zero (n : ℕ) (alpha : Fin n → F) : Degree27 n alpha (fun _ => (0 : F)) := deg_const n alpha 0

theorem deg_extraL {n : ℕ} (alpha : Fin n → F) (dc : Column F n →ₗ[F] Vec F 56) (C : Column F n) (j1 j2 : ℕ) :
    Degree27 n alpha (fun x => extraL dc (x.getD j1 0) (x.getD j2 0) C) := by
  have hs : (fun x : List F => extraL dc (x.getD j1 0) (x.getD j2 0) C) =
      ∑ i : Fin 28, ((fun x : List F => (dc C ⟨i.val, by omega⟩) * (x.getD j1 0) ^ i.val) +
        (fun x : List F => (dc C ⟨28 + i.val, by omega⟩) * (x.getD j2 0) ^ i.val)) := by
    funext x
    simp [extraL, Finset.sum_apply]
  rw [hs]
  have key : ∀ (m : ℕ) (f : Fin m → List F → F), (∀ i, Degree27 n alpha (f i)) →
      Degree27 n alpha (∑ i : Fin m, f i) := by
    intro m f hf
    refine Finset.sum_induction f (fun O => Degree27 n alpha O) ?_ ?_ (fun i _ => hf i)
    · intro a b ha hb; exact deg_add n alpha a b ha hb
    · exact deg_zero n alpha
  apply key
  intro i
  exact deg_add n alpha _ _ (deg_smul n alpha _ _ (deg_pow n alpha j1 i.val i.isLt))
    (deg_smul n alpha _ _ (deg_pow n alpha j2 i.val i.isLt))

/-- With a zero weight table and the zero terminal, the oracle is the D-extra term alone, of degree < 28 in each round. -/
theorem terminalDegree_zero {Ch : Type*} (n : ℕ) (alpha : Fin n → F) (w : Fin 29 → List F → F)
    (hw : ∀ l x, w l x = 0) (dc : Column F n →ₗ[F] Vec F 56) (shift : Fin 2 → List F → List F)
    (chal : Ch) (eta : F) (C : Columns F n) :
    Degree27 n alpha (oracle w dc shift (fun _ _ _ => (0 : F)) chal eta C) := by
  have : oracle w dc shift (fun _ _ _ => (0 : F)) chal eta C =
      fun x => extraL dc (x.getD (n - 2) 0) (x.getD (n - 1) 0) (C 28) := by
    funext x
    simp [oracle, mask, hw]
  rw [this]
  exact deg_extraL alpha dc (C 28) (n - 2) (n - 1)

end Degree

section Geometry
variable {E : Type*} [Field E] (S : Subfield E)

theorem two_mem : (2 : E) ∈ S := by
  have := S.add_mem S.one_mem S.one_mem
  rwa [one_add_one_eq_two] at this

theorem lineBasis_mem : ∀ (i : ℕ) (x : E), x ∈ S → lineBasis i x ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x hx
    rw [lineBasis]
    split_ifs with h0 h1
    · exact S.one_mem
    · refine S.mul_mem S.one_mem (ih (i / 2) (by omega) _ ?_)
      exact S.sub_mem (S.mul_mem (S.mul_mem (two_mem S) hx) hx) S.one_mem
    · refine S.mul_mem hx (ih (i / 2) (by omega) _ ?_)
      exact S.sub_mem (S.mul_mem (S.mul_mem (two_mem S) hx) hx) S.one_mem

theorem lineEval_mem {n : ℕ} (q : Vec E n) (hq : ∀ i, q i ∈ S) (x : E) (hx : x ∈ S) : lineEval q x ∈ S := by
  unfold lineEval
  exact sum_mem (fun i _ => S.mul_mem (hq i) (lineBasis_mem S i.val x hx))

theorem circleFibre_mem {n : ℕ} (q : Vec E (4 * n)) (hq : ∀ i, q i ∈ S) (x y : E) (hx : x ∈ S) (hy : y ∈ S)
    (s : Fin 4) : circleFibre q x y s ∈ S := by
  have hc : ∀ t : Fin 4, circleChannels q x t ∈ S := fun t =>
    lineEval_mem S _ (fun d => hq _) _ (S.sub_mem (S.mul_mem (S.mul_mem (two_mem S) hx) hx) S.one_mem)
  unfold circleFibre phiInverse
  fin_cases s <;> simp <;>
    repeat' first
      | apply S.add_mem | apply S.sub_mem | apply S.mul_mem | exact hx | exact hy | exact hc _

theorem coefficient_single_mem {r : ℕ} (order : _root_.Equiv (Fin r) (Fin 10 → Bool)) (j : Fin r) (i : Fin r) :
    (coefficient (F := E) order (Pi.single (order j) (1 : E)) i) ∈ S := by
  change (Pi.single (order j) (1 : E) : (Fin 10 → Bool) → E) (order i) ∈ S
  rw [Pi.single_apply]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

end Geometry

theorem mass_uniform_le_one {X : Type*} [Fintype X] (e : X → Prop) : mass (uniform : X → ℚ) e ≤ 1 := by
  unfold mass
  calc (∑ x, if e x then (uniform x : ℚ) else 0) ≤ ∑ _x : X, (1 / (Fintype.card X : ℚ)) :=
        Finset.sum_le_sum (fun x _ => by split_ifs <;> simp [uniform])
    _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
        · simp [h]
        · rw [mul_one_div_cancel (by exact_mod_cast h.ne')]

#print axioms terminalDegree_zero
#print axioms circleFibre_mem
#print axioms coefficient_single_mem
#print axioms mass_uniform_le_one
end FieldInstance54e
end
