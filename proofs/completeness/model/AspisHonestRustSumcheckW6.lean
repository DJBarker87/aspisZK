import AspisHonestSumcheck
import R0P.Zerocheck
import Mathlib.Algebra.Polynomial.Roots

/-! W6, part 1 (1 December 2026): the Rust semantic sumcheck prover, as written, and its
identification with `HonestSumcheck.polys`, in any field.

Rust: crates/aspis-r1-cost-probe/src/host_sumcheck.rs at ca8ecf2f3c4, `prove_sumcheck` /
`prove_round` / `round_values` / `sample_sum` / `set_suffix` / `interpolate`
(`prove_sumcheck_folded` is the same function at the semantic oracle; its comment states that the
oracle is visited at the same points with the same claims).

Round `r` with the challenges `alpha 0 .. alpha (r-1)` already drawn:
- `rustPoint alpha r s a` is the point array during `sample_sum`: coordinates below `r` hold the
  drawn challenges (`point[round] = transcript.semantic(..)` of earlier rounds), coordinate `r`
  holds the sample `s` (`round_values`), and coordinate `r + 1 + o` holds bit `remaining - 1 - o`
  of the assignment `a` (`set_suffix`, `remaining = 9 - r`);
- `sampleSum O alpha r s` is `sample_sum`: the sum of the oracle over assignments
  `0 .. 2^(9-r) - 1` (ascending; addition is commutative);
- `interp values` is `interpolate`: `sum_i (values i * denom_i^-1) * prod_{j != i} (X - j)`, with
  `denom_i = prod_{j != i} (i - j)`, the nodes `j = 0 .. 27` taken as field constants. This is the
  polynomial the coefficient loops build (`lagrange_basis`, `multiply_by_root`,
  `accumulate_scaled`); the cellwise loop invariant of `multiply_by_root` is not transcribed here.

Shape lemmas, no evaluation: `sum_bitsMSB` (the Rust assignment loop is the Boolean sum `bsum`),
`polys_spec` (the round-i polynomial of `HonestSumcheck.polys` evaluates to the suffix Boolean
sum), `interp_eval` / `interp_natDegree` (Lagrange). Main result `rust_round`: if the Rust oracle
equals `G` pointwise, the Rust round polynomial is `HonestSumcheck.polys 27 10 G hd alpha r`.
`map_rust_round`: the same after a ring hom (Rust computes in QM31; the wire carries the lift). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.RustSumcheckW6
open Polynomial R0P.Sumcheck

section Generic
variable {K : Type} [Field K]

/-- A suffix vector read at a natural index, zero outside its range. -/
def ext0 {m : Nat} (v : Fin m → K) (t : Nat) : K := if h : t < m then v ⟨t, h⟩ else 0

theorem ext0_val {m : Nat} (v : Fin m → K) (k : Fin m) : ext0 v k.val = v k := by
  simp only [ext0, dif_pos k.isLt]

/-- The point with prefix `alpha` below `i`, `x` at `i`, and the suffix `v` above `i`. -/
def glue {n : Nat} (alpha : Fin n → K) (i : Nat) (x : K) {m : Nat} (v : Fin m → K) : Fin n → K :=
  fun k => if k.val < i then alpha k else if k.val = i then x else ext0 v (k.val - i - 1)

/-- Characterisation of the honest round polynomials: degree at most `d`, and the round-`i`
polynomial evaluates to the Boolean sum over the suffix with the prefix fixed to `alpha`. -/
theorem polys_spec (d : Nat) : ∀ (n : Nat) (G : (Fin n → K) → K) (hd : IndDeg d n G)
    (alpha : Fin n → K) (i : Fin n) (m : Nat), i.val + 1 + m = n →
    (HonestSumcheck.polys d n G hd alpha i).natDegree ≤ d ∧
    ∀ x, (HonestSumcheck.polys d n G hd alpha i).eval x =
      bsum m (fun v => G (glue alpha i.val x v))
  | 0, _, _, _, i, _, _ => i.elim0
  | n + 1, G, hd, alpha, i, m, hm => by
    revert hm
    refine Fin.cases (fun hm => ?_) (fun j hm => ?_) i
    · have hmn : m = n := by simp only [Fin.val_zero] at hm; omega
      subst hmn
      refine ⟨HonestSumcheck.roundPoly_degree d m G hd, fun x => ?_⟩
      show (HonestSumcheck.roundPoly d m G hd).eval x = _
      rw [HonestSumcheck.roundPoly_eval]
      congr 1
      funext v
      congr 1
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero, glue, Fin.val_zero, Nat.lt_irrefl, if_false, if_true]
      · rw [Fin.cons_succ]
        simp only [glue, Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, if_false,
          Nat.succ_ne_zero, Nat.add_sub_cancel, Nat.sub_zero]
        exact (ext0_val v k).symm
    · have hj : j.val + 1 + m = n := by simp only [Fin.val_succ] at hm; omega
      obtain ⟨h1, h2⟩ := polys_spec d n (fun v => G (Fin.cons (alpha 0) v)) (hd.2 (alpha 0))
        (Fin.tail alpha) j m hj
      have e : HonestSumcheck.polys d (n + 1) G hd alpha j.succ =
          HonestSumcheck.polys d n (fun v => G (Fin.cons (alpha 0) v)) (hd.2 (alpha 0))
            (Fin.tail alpha) j := by
        simp only [HonestSumcheck.polys, Fin.cons_succ]
      rw [e]
      refine ⟨h1, fun x => ?_⟩
      rw [h2 x]
      congr 1
      funext v
      congr 1
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero, glue, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, if_true]
      · rw [Fin.cons_succ]
        simp only [glue, Fin.val_succ, Fin.tail]
        by_cases ha : k.val < j.val
        · rw [if_pos ha, if_pos (show k.val + 1 < j.val + 1 by omega)]
        · rw [if_neg ha, if_neg (show ¬ (k.val + 1 < j.val + 1) by omega)]
          by_cases hb : k.val = j.val
          · rw [if_pos hb, if_pos (show k.val + 1 = j.val + 1 by omega)]
          · rw [if_neg hb, if_neg (show ¬ (k.val + 1 = j.val + 1) by omega)]
            try (congr 1; omega)

/-- Bits of an assignment, most significant first (Rust `set_suffix`). -/
def bitsMSB (m a : Nat) : Fin m → Bool := fun o => a.testBit (m - 1 - o.val)

/-- SHAPE LEMMA: the Rust loop over assignments `0 .. 2^m - 1`, with the most significant bit on
the first suffix coordinate, is the Boolean hypercube sum. -/
theorem sum_bitsMSB : ∀ (m : Nat) (F : (Fin m → K) → K),
    ∑ a ∈ Finset.range (2 ^ m), F (ofBool (bitsMSB m a)) = bsum m F
  | 0, F => by
      simp only [pow_zero, Finset.sum_range_one, bsum]
      congr 1
      funext i
      exact i.elim0
  | m + 1, F => by
      rw [pow_succ, mul_two, Finset.sum_range_add, bsum,
        ← sum_bitsMSB m (fun v => F (Fin.cons 0 v)), ← sum_bitsMSB m (fun v => F (Fin.cons 1 v))]
      congr 1
      · refine Finset.sum_congr rfl (fun a ha => ?_)
        have ha' : a < 2 ^ m := Finset.mem_range.mp ha
        have e : bitsMSB (m + 1) a = Fin.cons false (bitsMSB m a) := by
          funext o
          refine Fin.cases ?_ (fun o => ?_) o
          · simp only [bitsMSB, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
            exact Nat.testBit_lt_two_pow ha'
          · simp only [bitsMSB, Fin.cons_succ, Fin.val_succ]
            congr 1
            omega
        rw [e, ofBool_cons]
        simp only [Bool.false_eq_true, if_false]
      · refine Finset.sum_congr rfl (fun a ha => ?_)
        have ha' : a < 2 ^ m := Finset.mem_range.mp ha
        have e : bitsMSB (m + 1) (2 ^ m + a) = Fin.cons true (bitsMSB m a) := by
          funext o
          refine Fin.cases ?_ (fun o => ?_) o
          · simp only [bitsMSB, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha']
            rfl
          · simp only [bitsMSB, Fin.cons_succ, Fin.val_succ]
            rw [Nat.testBit_two_pow_add_gt (by omega)]
            congr 1
            omega
        rw [e, ofBool_cons]
        simp only [if_true]

/-- Rust `point` during `sample_sum` of round `r`, sample `s`, assignment `a`. -/
def rustPoint (alpha : Fin 10 → K) (r : Nat) (s : K) (a : Nat) : Fin 10 → K :=
  fun k => if k.val < r then alpha k else if k.val = r then s
    else if a.testBit (9 - r - 1 - (k.val - r - 1)) then 1 else 0

/-- Rust `sample_sum`. -/
def sampleSum (O : (Fin 10 → K) → K) (alpha : Fin 10 → K) (r : Nat) (s : K) : K :=
  ∑ a ∈ Finset.range (2 ^ (9 - r)), O (rustPoint alpha r s a)

theorem rustPoint_glue (alpha : Fin 10 → K) (r : Fin 10) (s : K) (a : Nat) :
    rustPoint alpha r.val s a = glue alpha r.val s (ofBool (K := K) (bitsMSB (9 - r.val) a)) := by
  funext k
  simp only [rustPoint, glue]
  by_cases ha : k.val < r.val
  · rw [if_pos ha, if_pos ha]
  · rw [if_neg ha, if_neg ha]
    by_cases hb : k.val = r.val
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      have hk := k.isLt
      have hlt : k.val - r.val - 1 < 9 - r.val := by omega
      simp only [ext0, dif_pos hlt, ofBool, bitsMSB]
      exact if_congr Iff.rfl rfl rfl

/-- Rust `round_values` at sample `s` is the suffix Boolean sum of the oracle. -/
theorem sampleSum_bsum (O : (Fin 10 → K) → K) (alpha : Fin 10 → K) (r : Fin 10) (s : K) :
    sampleSum O alpha r.val s = bsum (9 - r.val) (fun v => O (glue alpha r.val s v)) := by
  rw [sampleSum, ← sum_bitsMSB]
  exact Finset.sum_congr rfl (fun a _ => by rw [rustPoint_glue])

/-! ### `interpolate` -/

/-- The Rust nodes `0 .. 27`, as field constants (`M31(i as u32)` lifted). -/
def node (s : Fin 28) : K := (s.val : K)

def basisPoly (i : Fin 28) : K[X] := ∏ j ∈ Finset.univ.erase i, (X - C (node j))

def denom (i : Fin 28) : K := ∏ j ∈ Finset.univ.erase i, (node i - node j)

/-- Rust `interpolate`, as the polynomial its coefficient array represents. -/
def interp (values : Fin 28 → K) : K[X] :=
  ∑ i : Fin 28, C (values i * (denom i)⁻¹) * basisPoly i

theorem basisPoly_natDegree (i : Fin 28) : (basisPoly (K := K) i).natDegree ≤ 27 := by
  unfold basisPoly
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact le_refl _

theorem interp_natDegree (values : Fin 28 → K) : (interp values).natDegree ≤ 27 := by
  unfold interp
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  exact (natDegree_C_mul_le _ _).trans (basisPoly_natDegree i)

theorem basisPoly_eval_self (i : Fin 28) : (basisPoly (K := K) i).eval (node i) = denom i := by
  simp only [basisPoly, denom, eval_prod, eval_sub, eval_X, eval_C]

theorem basisPoly_eval_ne (i s : Fin 28) (h : s ≠ i) :
    (basisPoly (K := K) i).eval (node s) = 0 := by
  simp only [basisPoly, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ s⟩) (sub_self _)

theorem denom_ne_zero (hn : Function.Injective (node (K := K))) (i : Fin 28) :
    denom (K := K) i ≠ 0 := by
  unfold denom
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (fun e => hji (hn e).symm)

theorem interp_eval (hn : Function.Injective (node (K := K))) (values : Fin 28 → K) (s : Fin 28) :
    (interp values).eval (node s) = values s := by
  unfold interp
  rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single s]
  all_goals try simp only [coe_evalRingHom]
  · rw [eval_mul, eval_C, basisPoly_eval_self, mul_assoc, inv_mul_cancel₀ (denom_ne_zero hn s),
      mul_one]
  · intro i _ hi
    rw [eval_mul, basisPoly_eval_ne i s (Ne.symm hi), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- Two polynomials of degree at most 27 that agree on the 28 nodes are equal. -/
theorem eq_of_nodes (hn : Function.Injective (node (K := K))) (p q : K[X])
    (hp : p.natDegree ≤ 27) (hq : q.natDegree ≤ 27) (h : ∀ s, p.eval (node s) = q.eval (node s)) :
    p = q := by
  refine eq_of_natDegree_lt_card_of_eval_eq p q hn h ?_
  rw [Fintype.card_fin]
  exact max_lt (by omega) (by omega)

/-- MAIN (generic). If the Rust oracle is `G` pointwise, the polynomial `prove_round` interpolates
in round `r` is the honest round polynomial `HonestSumcheck.polys 27 10 G hd alpha r`. -/
theorem rust_round (hn : Function.Injective (node (K := K))) (G : (Fin 10 → K) → K)
    (hd : IndDeg 27 10 G) (O : (Fin 10 → K) → K) (hO : ∀ v, O v = G v)
    (alpha : Fin 10 → K) (r : Fin 10) :
    interp (fun s => sampleSum O alpha r.val (node s)) = HonestSumcheck.polys 27 10 G hd alpha r := by
  obtain ⟨hdeg, heval⟩ := polys_spec 27 10 G hd alpha r (9 - r.val) (by have := r.isLt; omega)
  refine eq_of_nodes hn _ _ (interp_natDegree _) hdeg (fun s => ?_)
  rw [interp_eval hn, heval, sampleSum_bsum]
  congr 1
  funext v
  exact hO _

/-- The 28 coefficients on the wire are the polynomial (`polynomial` of the coefficient codec is
`sum_k C c_k X^k`). -/
theorem wire_poly (p : K[X]) (h : p.natDegree ≤ 27) :
    ∑ k : Fin 28, C (p.coeff k.val) * X ^ k.val = p := by
  rw [Fin.sum_univ_eq_sum_range (fun k => C (p.coeff k) * X ^ k) 28]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le h)).symm

end Generic

/-! ### Transport by a ring hom (QM31 computation, WideExact wire) -/
section Map
variable {K L : Type} [Field K] [Field L] (f : K →+* L)

theorem map_node (s : Fin 28) : f (node s) = node s := map_natCast f s.val

theorem map_interp (values : Fin 28 → K) :
    (interp values).map f = interp (fun s => f (values s)) := by
  simp only [interp, basisPoly, denom, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, map_mul, map_inv₀, map_prod,
    map_sub, map_node]

theorem map_rustPoint (alpha : Fin 10 → K) (r : Nat) (s : K) (a : Nat) :
    (fun k => f (rustPoint alpha r s a k)) = rustPoint (fun k => f (alpha k)) r (f s) a := by
  funext k
  simp only [rustPoint]
  split_ifs <;> simp only [map_one, map_zero]

theorem map_sampleSum (O : (Fin 10 → K) → K) (O' : (Fin 10 → L) → L)
    (hO : ∀ v, f (O v) = O' (fun k => f (v k))) (alpha : Fin 10 → K) (r : Nat) (s : K) :
    f (sampleSum O alpha r s) = sampleSum O' (fun k => f (alpha k)) r (f s) := by
  simp only [sampleSum, map_sum, hO, map_rustPoint]

/-- MAIN (transported). The Rust round polynomial computed in `K` (QM31), mapped to `L`
(WideExact), is the honest round polynomial of `G` at the mapped challenges, if the mapped Rust
oracle is `G`. -/
theorem map_rust_round (hn : Function.Injective (node (K := L))) (G : (Fin 10 → L) → L)
    (hd : IndDeg 27 10 G) (O : (Fin 10 → K) → K)
    (hO : ∀ v, f (O v) = G (fun k => f (v k))) (alpha : Fin 10 → K) (r : Fin 10) :
    (interp (fun s => sampleSum O alpha r.val (node s))).map f =
      HonestSumcheck.polys 27 10 G hd (fun k => f (alpha k)) r := by
  rw [map_interp]
  have e : (fun s => f (sampleSum O alpha r.val (node s))) =
      fun s => sampleSum G (fun k => f (alpha k)) r.val (node s) := by
    funext s
    rw [map_sampleSum f O G hO, map_node]
  rw [e]
  exact rust_round hn G hd G (fun _ => rfl) _ r

end Map

#print axioms polys_spec
#print axioms sum_bitsMSB
#print axioms rustPoint_glue
#print axioms sampleSum_bsum
#print axioms interp_natDegree
#print axioms interp_eval
#print axioms eq_of_nodes
#print axioms rust_round
#print axioms wire_poly
#print axioms map_interp
#print axioms map_sampleSum
#print axioms map_rust_round
end AspisRefine.RustSumcheckW6
