import AspisCompleteV2GuardSZ

/-! COMPLETENESS row 15, guard refusals, part 2 (30 November 2026): the `extra_mask_full_rank`
component of extraMask9 (epsE), closed by `rank_fail_fraction`'s method with a structural
polynomial form and a small certified witness. Status: target not yet established.

Model of the emitted `prover.extra_mask_full_rank a b` (client emission, Funs.lean): the 4 x 5 M31
matrix whose columns are the four M31 limbs of `a^15, b^2, b^3, b^18, b^19` has rank 4
(`ExtraFullRank`). The identification of the emitted elimination loops
(`extra_mask_full_rank_loop0/1`) with `Matrix.rank` is a named bridge, not proved here.

* `qmul`: QM31 multiplication in limb coordinates over any commutative ring, using only ring
  operations (`qm31R = 2 + i` written as additions); `qmul_limb`: it is the QM31 product;
  `qmul_map`: ring homomorphisms (evaluation) commute with it. `qpow`: powers.
* `qpow_degree`: the limbs of the symbolic n-th power of the generic element `X` have total
  degree <= n (STRUCTURAL: induction on the construction, nothing expanded).
* `witness_det`: at `b = u` (the QM31 generator, limbs (0,0,1,0)) the 4 x 4 minor on
  `b^2, b^3, b^18, b^19` is nonzero: `u^2 = qm31R`, so the columns are (2,1,0,0), (0,0,2,1),
  (s0,s1,0,0), (0,0,s0,s1) with s = qm31R^9 = -718 - 1199 i, and the minor is
  -(2*(-1199) - 1*(-718))^2 = -1680^2, nonzero mod P (one small numeral check).
* `extra_fail_fraction`: the fraction of b in M31^4 for which SOME a makes the guard fail is at
  most 4*19/P (about 2^-24.75). Since the bound holds for every a, the uniform (a, b) mass of the
  failure event is at most the same 76/P. Over 8 attempts this factor is about 2^-198.
LOWER BOUND (unchanged): b in CM31 always fails (about 2^-62).
The other two predicates in extraMask9 (`trace_guard_early16`, `round_guard3`) are not covered
here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2Guard
open MvPolynomial Finset FieldInstance54
attribute [local instance] Classical.propDecidable

section Coord
variable {R : Type} [CommRing R]

/-- QM31 product in limb coordinates (re.re, re.im, im.re, im.im); `qm31R = 2 + i`. -/
def qmul (x y : Fin 4 → R) : Fin 4 → R :=
  let e0 := x 2 * y 2 - x 3 * y 3
  let e1 := x 2 * y 3 + x 3 * y 2
  ![(x 0 * y 0 - x 1 * y 1) + ((e0 + e0) - e1),
    (x 0 * y 1 + x 1 * y 0) + ((e1 + e1) + e0),
    (x 0 * y 2 - x 1 * y 3) + (x 2 * y 0 - x 3 * y 1),
    (x 0 * y 3 + x 1 * y 2) + (x 2 * y 1 + x 3 * y 0)]

def qone : Fin 4 → R := ![1, 0, 0, 0]

def qpow (x : Fin 4 → R) : ℕ → Fin 4 → R
  | 0 => qone
  | n + 1 => qmul (qpow x n) x

theorem qmul_map {S : Type} [CommRing S] (f : R →+* S) (x y : Fin 4 → R) :
    (fun i => f (qmul x y i)) = qmul (fun i => f (x i)) (fun i => f (y i)) := by
  funext i
  fin_cases i <;> simp [qmul, map_add, map_sub, map_mul]

theorem qpow_map {S : Type} [CommRing S] (f : R →+* S) (x : Fin 4 → R) :
    ∀ n, (fun i => f (qpow x n i)) = qpow (fun i => f (x i)) n
  | 0 => by funext i; fin_cases i <;> simp [qpow, qone]
  | n + 1 => by
    simp only [qpow]
    rw [qmul_map, qpow_map f x n]
end Coord

def limb (x : QM31) : Fin 4 → M31 := ![x.re.re, x.re.im, x.im.re, x.im.im]

def ofLimb (w : Fin 4 → M31) : QM31 := ⟨⟨w 0, w 1⟩, ⟨w 2, w 3⟩⟩

theorem limb_ofLimb (w : Fin 4 → M31) : limb (ofLimb w) = w := by
  funext i; fin_cases i <;> rfl

theorem qmul_limb (x y : QM31) : qmul (limb x) (limb y) = limb (x * y) := by
  funext i
  fin_cases i <;>
    simp [qmul, limb, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, qm31R] <;> ring

theorem qpow_limb (x : QM31) : ∀ n, qpow (limb x) n = limb (x ^ n)
  | 0 => by
    funext i
    fin_cases i <;> simp [qpow, qone, limb, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | n + 1 => by rw [qpow, qpow_limb x n, qmul_limb, pow_succ]

/-- The generic element: limbs are the four variables. -/
def gen : Fin 4 → MvPolynomial (Fin 4) M31 := fun i => X i

theorem qmul_degree (x y : Fin 4 → MvPolynomial (Fin 4) M31) (a b : ℕ)
    (hx : ∀ i, (x i).totalDegree ≤ a) (hy : ∀ i, (y i).totalDegree ≤ b) :
    ∀ i, (qmul x y i).totalDegree ≤ a + b := by
  have hm : ∀ i j, (x i * y j).totalDegree ≤ a + b :=
    fun i j => (totalDegree_mul _ _).trans (Nat.add_le_add (hx i) (hy j))
  have hadd : ∀ p q : MvPolynomial (Fin 4) M31, p.totalDegree ≤ a + b →
      q.totalDegree ≤ a + b → (p + q).totalDegree ≤ a + b :=
    fun p q hp hq => (totalDegree_add p q).trans (max_le hp hq)
  have hsub : ∀ p q : MvPolynomial (Fin 4) M31, p.totalDegree ≤ a + b →
      q.totalDegree ≤ a + b → (p - q).totalDegree ≤ a + b :=
    fun p q hp hq => (totalDegree_sub p q).trans (max_le hp hq)
  intro i
  fin_cases i
  · exact hadd _ _ (hsub _ _ (hm _ _) (hm _ _))
      (hsub _ _ (hadd _ _ (hsub _ _ (hm _ _) (hm _ _)) (hsub _ _ (hm _ _) (hm _ _)))
        (hadd _ _ (hm _ _) (hm _ _)))
  · exact hadd _ _ (hadd _ _ (hm _ _) (hm _ _))
      (hadd _ _ (hadd _ _ (hadd _ _ (hm _ _) (hm _ _)) (hadd _ _ (hm _ _) (hm _ _)))
        (hsub _ _ (hm _ _) (hm _ _)))
  · exact hadd _ _ (hsub _ _ (hm _ _) (hm _ _)) (hsub _ _ (hm _ _) (hm _ _))
  · exact hadd _ _ (hadd _ _ (hm _ _) (hm _ _)) (hadd _ _ (hm _ _) (hm _ _))

theorem qpow_degree : ∀ n i, (qpow gen n i).totalDegree ≤ n
  | 0, i => by
    show (qone (R := MvPolynomial (Fin 4) M31) i).totalDegree ≤ 0
    fin_cases i <;> simp [qone]
  | n + 1, i => qmul_degree _ _ n 1 (qpow_degree n) (fun j => by simp [gen, totalDegree_X]) i

theorem qpow_eval (w : Fin 4 → M31) (n : ℕ) (i : Fin 4) :
    eval w (qpow gen n i) = limb (ofLimb w ^ n) i := by
  rw [show eval w (qpow gen n i) = qpow (fun j => eval w (gen j)) n i from
    congrFun (qpow_map (eval w) gen n) i]
  have hg : (fun j => eval w (gen j)) = limb (ofLimb w) := by
    rw [limb_ofLimb]; funext j; simp [gen]
  rw [hg, qpow_limb]

/-- The exponents of the four b-columns. -/
def bExp : Fin 4 → ℕ := ![2, 3, 18, 19]

/-- The symbolic 4 x 4 minor on the b-columns (rows = limbs). -/
def bMinor : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) M31) := fun i j => qpow gen (bExp j) i

theorem bMinor_degree (i j : Fin 4) : (bMinor i j).totalDegree ≤ 19 := by
  refine (qpow_degree (bExp j) i).trans ?_
  fin_cases j <;> simp [bExp]

theorem bMinor_eval (w : Fin 4 → M31) :
    bMinor.map (eval w) = Matrix.of (fun i j => limb (ofLimb w ^ bExp j) i) := by
  ext i j
  simp [bMinor, qpow_eval]

/-- The model of `extra_mask_full_rank a b`. -/
def ExtraFullRank (a b : QM31) : Prop :=
  (Matrix.of (fun (i : Fin 4) (j : Fin 5) => limb (![a ^ 15, b ^ 2, b ^ 3, b ^ 18, b ^ 19] j) i)).rank = 4

theorem fail_minor_zero (a b : QM31) (h : ¬ ExtraFullRank a b) :
    (Matrix.of (fun i j => limb (b ^ bExp j) i)).det = 0 := by
  set A := Matrix.of (fun (i : Fin 4) (j : Fin 5) => limb (![a ^ 15, b ^ 2, b ^ 3, b ^ 18, b ^ 19] j) i)
  have hle : A.rank ≤ 4 := by
    have := Matrix.rank_le_card_height A
    simpa using this
  have hlt : A.rank < 4 := lt_of_le_of_ne hle h
  have hsub : A.submatrix id (![1, 2, 3, 4] : Fin 4 → Fin 5) =
      Matrix.of (fun i j => limb (b ^ bExp j) i) := by
    ext i j; fin_cases j <;> rfl
  by_contra hd
  rw [← hsub] at hd
  have hu : IsUnit (A.submatrix id (![1, 2, 3, 4] : Fin 4 → Fin 5)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr := Matrix.rank_of_isUnit _ hu
  have hs := Matrix.rank_submatrix_le A id (![1, 2, 3, 4] : Fin 4 → Fin 5)
  rw [hr, Fintype.card_fin] at hs
  omega

/-- The QM31 generator `u` (limbs (0,0,1,0)). -/
def uGen : QM31 := ⟨0, 1⟩

theorem u_sq : uGen ^ 2 = algebraMap CM31 QM31 qm31R := by
  rw [QuadraticAlgebra.algebraMap_eq]
  ext <;> simp [sq, uGen, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem r_pow9 : qm31R ^ 9 = (⟨-718, -1199⟩ : CM31) := by
  ext <;> simp [pow_succ, qm31R, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num

theorem limb_alg (z : CM31) : limb (algebraMap CM31 QM31 z) = ![z.re, z.im, 0, 0] := by
  rw [QuadraticAlgebra.algebraMap_eq]
  funext i; fin_cases i <;> simp [limb]

theorem limb_alg_u (z : CM31) : limb (algebraMap CM31 QM31 z * uGen) = ![0, 0, z.re, z.im] := by
  rw [QuadraticAlgebra.algebraMap_eq]
  funext i
  fin_cases i <;> simp [limb, uGen, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem witness_matrix :
    Matrix.of (fun i j => limb (ofLimb (limb uGen) ^ bExp j) i) =
      !![2, 0, -718, 0; 1, 0, -1199, 0; 0, 2, 0, -718; 0, 1, 0, -1199] := by
  have hof : ofLimb (limb uGen) = uGen := by
    ext <;> rfl
  have h2 : limb (uGen ^ 2) = ![2, 1, 0, 0] := by
    rw [u_sq, limb_alg]; rfl
  have h3 : limb (uGen ^ 3) = ![0, 0, 2, 1] := by
    rw [pow_succ, u_sq, limb_alg_u]; rfl
  have h18 : limb (uGen ^ 18) = ![-718, -1199, 0, 0] := by
    rw [show 18 = 2 * 9 from rfl, pow_mul, u_sq, ← map_pow, r_pow9, limb_alg]
  have h19 : limb (uGen ^ 19) = ![0, 0, -718, -1199] := by
    rw [pow_succ, show 18 = 2 * 9 from rfl, pow_mul, u_sq, ← map_pow, r_pow9, limb_alg_u]
  rw [hof]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bExp, h2, h3, h18, h19]

theorem witness_det : (bMinor.map (eval (limb uGen))).det ≠ 0 := by
  rw [bMinor_eval, witness_matrix]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num
  rw [show (2822400 : M31) = ((2822400 : ℕ) : M31) from (Nat.cast_ofNat).symm,
    ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  norm_num [P] at this

/-- extra_mask_full_rank: any set T of b-limb vectors in S^4 (S = all of M31 for the uniform law) on which, for each b, SOME a makes the guard
fail (in particular the whole failure set) has at most a 4 * 19 / P fraction of M31^4. -/
theorem extra_fail_fraction (S : Finset M31) (T : Finset (Fin 4 → M31))
    (hTS : T ⊆ Fintype.piFinset (fun _ => S))
    (hT : ∀ w ∈ T, ∃ a, ¬ ExtraFullRank a (ofLimb w)) :
    (#T : NNRat) / (#S ^ 4 : NNRat) ≤ (((4 : ℕ) : NNRat) * ((19 : ℕ) : NNRat)) / #S := by
  have hne := det_ne_zero_of_witness bMinor (limb uGen) witness_det
  refine minor_zero_set bMinor 19 bMinor_degree hne S T hTS ?_
  intro w hw
  obtain ⟨a, ha⟩ := hT w hw
  rw [bMinor_eval]
  exact fail_minor_zero a (ofLimb w) ha

#print axioms qmul_limb
#print axioms qpow_degree
#print axioms qpow_eval
#print axioms fail_minor_zero
#print axioms witness_det
#print axioms extra_fail_fraction
end AspisRefine.CompleteV2Guard
end
