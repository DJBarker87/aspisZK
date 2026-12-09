import R0P.MaskProtocol
import R0P.MaskValue
import R0P.SemHonest
import R0P.LaneMap

/-! W6, part 2 (1 December 2026): the lane-28 Libra term and the row-14 mask sum of the Rust
semantic prover, against the model's `honestExtra` / `maskTotal`; this fixes `pi`.

Rust, at ca8ecf2f3c4 (crates/aspis-r1-cost-probe/src):
- transport.rs `Variant::row` / `coefficients`: `coefficients(rows)[j] = rows[row(j)]`; for the
  prover's variant S2, `row(j) = OR_d ((j >> 2d) & 3) << 2 TAU[d]` with `TAU = [3,4,2,0,1]`: the
  base-4 digit d of j moves to position TAU[d]. `rowS2Nat` is that digit permutation, written with
  `/` and `%` (the five 2-bit fields are disjoint, so the ORs are sums). TAU is an involution, so
  `row` is one too (`rowS2_rowS2`, `omega` on the digits; nothing evaluated), and
  `piS2 : Fin 1024 ≃ Fin 1024` is the equivalence with `piS2.symm j = row j`.
- host_semantic.rs `extra` / `extra_side`: Horner over `coefficients[28 s .. 28 s + 28]` at
  `a` (s = 0) and `b` (s = 1), summed from zero (`hornerAux`, `extraRust`).
- `side_fold` / `add_all`: `h[0] + sum_j h[j]` over one side (`sideFold`).
- `build_with_helper_mode`: `dc = variant.coefficients(d)`,
  `mask_sum = rows_mask_sum(columns) + 512 side_fold(dc,0) + 512 side_fold(dc,1)`
  (`maskSumRust`); `rows_mask_sum` sums `row_mask_value` over rows 0..1023, whose point has
  coordinate i equal to bit 9-i of the row (`R0P.rowBits`).

Results (any field):
- `extra_eq`: `extraRust (dcOf d) a b = honestExtra piS2 t alpha 28` when column 28 of `t` is `d`,
  `a = alpha 8`, `b = alpha 9`. The model's `pi` is therefore `piS2` (on the 56 coefficient
  positions the Libra weight reads, any `pi` with `pi.symm j = row j` gives the same term).
- `libra_bsum`: the Boolean sum of `libraTail m` is `512 (sideFold m 0 + sideFold m 1)` (shape
  lemma `bsum_coord`: a function of one coordinate sums to `2^(n-1)` times its two values).
- `maskTotal_split`: `maskTotal (maskClaimsR0 B) pi t` is the row sum of `maskValue` at the row
  values and `rowBits` points, plus that Libra sum.
- `maskSum_eq`: hence the Rust `mask_sum` equals `maskTotal (maskClaimsR0 B) piS2 t` as soon as each
  Rust row value is `maskValue` at that row (the refinement of `state_only_selected_mask_value`,
  a named premise `hrow`).
- `map_*`: the Rust quantities commute with a ring hom (QM31 computation, WideExact wire). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.LibraW6
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck

/-! ### The S2 coefficient-to-row permutation -/

/-- Rust `Variant::S2.row`: base-4 digit d of j goes to position `TAU[d]`, `TAU = [3,4,2,0,1]`. -/
def rowS2Nat (j : Nat) : Nat :=
  (j % 4) * 64 + (j / 4 % 4) * 256 + (j / 16 % 4) * 16 + (j / 64 % 4) + (j / 256 % 4) * 4

theorem rowS2Nat_lt (j : Nat) : rowS2Nat j < 1024 := by
  unfold rowS2Nat; omega

theorem rowS2Nat_digits (a b c d e : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (he : e < 4) :
    rowS2Nat (a + 4 * b + 16 * c + 64 * d + 256 * e) = d + 4 * e + 16 * c + 64 * a + 256 * b := by
  have h0 : (a + 4 * b + 16 * c + 64 * d + 256 * e) % 4 = a := by omega
  have h1 : (a + 4 * b + 16 * c + 64 * d + 256 * e) / 4 % 4 = b := by omega
  have h2 : (a + 4 * b + 16 * c + 64 * d + 256 * e) / 16 % 4 = c := by omega
  have h3 : (a + 4 * b + 16 * c + 64 * d + 256 * e) / 64 % 4 = d := by omega
  have h4 : (a + 4 * b + 16 * c + 64 * d + 256 * e) / 256 % 4 = e := by omega
  unfold rowS2Nat
  rw [h0, h1, h2, h3, h4]
  omega

theorem rowS2Nat_invol (j : Nat) (h : j < 1024) : rowS2Nat (rowS2Nat j) = j := by
  have hj : j = j % 4 + 4 * (j / 4 % 4) + 16 * (j / 16 % 4) + 64 * (j / 64 % 4) +
      256 * (j / 256 % 4) := by omega
  rw [hj, rowS2Nat_digits _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
    rowS2Nat_digits _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]

def rowS2 (j : Fin 1024) : Fin 1024 := ⟨rowS2Nat j.val, rowS2Nat_lt j.val⟩

theorem rowS2_rowS2 (j : Fin 1024) : rowS2 (rowS2 j) = j :=
  Fin.ext (rowS2Nat_invol j.val j.isLt)

/-- The model's coefficient transport for the prover's variant. -/
def piS2 : Fin 1024 ≃ Fin 1024 where
  toFun := rowS2
  invFun := rowS2
  left_inv := rowS2_rowS2
  right_inv := rowS2_rowS2

theorem piS2_symm (j : Fin 1024) : piS2.symm j = rowS2 j := rfl

section Generic
variable {K : Type} [Field K]

/-- Rust `variant.coefficients(d)` (S2), read at a natural index (zero past 1024, never read). -/
def dcOf (d : Fin 1024 → K) (j : Nat) : K := if h : j < 1024 then d (rowS2 ⟨j, h⟩) else 0

/-! ### `extra` -/

/-- Rust `extra_side` loop: `k` from `n` down to 1, `v := v * x + c (k - 1)`. -/
def hornerAux (c : Nat → K) (x : K) : Nat → K → K
  | 0, v => v
  | n + 1, v => hornerAux c x n (v * x + c n)

theorem hornerAux_eq (c : Nat → K) (x : K) : ∀ (n : Nat) (v : K),
    hornerAux c x n v = v * x ^ n + ∑ k ∈ Finset.range n, c k * x ^ k
  | 0, v => by simp only [hornerAux, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
  | n + 1, v => by
      rw [hornerAux, hornerAux_eq c x n, Finset.sum_range_succ, pow_succ]
      ring

/-- Rust `extra(coefficients, a, b)`. -/
def extraRust (dc : Nat → K) (a b : K) : K :=
  (0 + hornerAux (fun k => dc (0 * 28 + k)) a 28 0) + hornerAux (fun k => dc (1 * 28 + k)) b 28 0

theorem extraRust_eq (dc : Nat → K) (a b : K) :
    extraRust dc a b = (∑ k ∈ Finset.range 28, dc k * a ^ k) +
      ∑ k ∈ Finset.range 28, dc (28 + k) * b ^ k := by
  simp only [extraRust, hornerAux_eq, zero_mul, zero_add, one_mul]

theorem extra_eq (pi : Fin 1024 ≃ Fin 1024) (hpi : ∀ j, pi.symm j = rowS2 j)
    (t : Trace K) (alpha : Fin 10 → K) :
    extraRust (dcOf (t 28)) (alpha 8) (alpha 9) = honestExtra pi t alpha 28 := by
  rw [honestExtra, dot_libraWeight, libraTail, extraRust_eq,
    ← Fin.sum_univ_eq_sum_range (fun k => dcOf (t 28) k * alpha 8 ^ k) 28,
    ← Fin.sum_univ_eq_sum_range (fun k => dcOf (t 28) (28 + k) * alpha 9 ^ k) 28]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : j.val < 1024 := by omega
    simp only [dcOf, dif_pos hj, coeffsOf, hpi]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : 28 + j.val < 1024 := by omega
    simp only [dcOf, dif_pos hj, coeffsOf, hpi]

/-! ### Libra Boolean sum -/

/-- Rust `side_fold`: `h[0] + sum_j h[j]` over side `s`. -/
def sideFold (dc : Nat → K) (s : Nat) : K := dc (28 * s) + ∑ j ∈ Finset.range 28, dc (28 * s + j)

theorem bsum_const : ∀ (n : Nat) (c : K), bsum n (fun _ => c) = 2 ^ n * c
  | 0, c => by simp only [bsum, pow_zero, one_mul]
  | n + 1, c => by rw [bsum, bsum_const n c, pow_succ]; ring

theorem bsum_add : ∀ (n : Nat) (F G : (Fin n → K) → K),
    bsum n (fun v => F v + G v) = bsum n F + bsum n G
  | 0, F, G => by simp only [bsum]
  | n + 1, F, G => by
      simp only [bsum]
      rw [bsum_add n (fun v => F (Fin.cons 0 v)) (fun v => G (Fin.cons 0 v)),
        bsum_add n (fun v => F (Fin.cons 1 v)) (fun v => G (Fin.cons 1 v))]
      ring

/-- SHAPE LEMMA: a function of one coordinate sums to `2^(n-1)` times its two values. -/
theorem bsum_coord : ∀ (n : Nat) (i : Fin n) (A : K → K),
    bsum n (fun v => A (v i)) = 2 ^ (n - 1) * (A 0 + A 1)
  | 0, i, _ => i.elim0
  | n + 1, i, A => by
      revert i
      refine Fin.cases ?_ (fun j => ?_)
      · simp only [bsum, Fin.cons_zero, bsum_const, Nat.add_sub_cancel]
        ring
      · simp only [bsum, Fin.cons_succ]
        rw [bsum_coord n j A]
        have hn : n = (n - 1) + 1 := by have := j.isLt; omega
        rw [Nat.add_sub_cancel, hn, pow_succ, Nat.add_sub_cancel]
        ring

/-- One side of the Libra tail as a univariate in its coordinate. -/
def sidePoly (c : Nat → K) (x : K) : K := ∑ k ∈ Finset.range 28, c k * x ^ k

theorem sidePoly_sum (c : Nat → K) : sidePoly c 0 + sidePoly c 1 = c 0 + ∑ k ∈ Finset.range 28, c k := by
  unfold sidePoly
  rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, mul_zero])
    (fun h => absurd (Finset.mem_range.mpr (by norm_num)) h)]
  simp only [pow_zero, mul_one, one_pow]

/-- `m` read at a natural index, zero past 1024. -/
def natRead (m : Fin 1024 → K) (j : Nat) : K := if h : j < 1024 then m ⟨j, h⟩ else 0

theorem libraTail_side (m : Fin 1024 → K) (v : Fin 10 → K) :
    libraTail m v = sidePoly (natRead m) (v 8) + sidePoly (fun k => natRead m (28 + k)) (v 9) := by
  simp only [libraTail, sidePoly]
  rw [← Fin.sum_univ_eq_sum_range (fun k => natRead m k * v 8 ^ k) 28,
    ← Fin.sum_univ_eq_sum_range (fun k => natRead m (28 + k) * v 9 ^ k) 28]
  all_goals try congr 1
  all_goals refine Finset.sum_congr rfl (fun j _ => ?_)
  all_goals simp only [natRead, Fin.isLt, dite_true]

/-- The Boolean sum of the Libra tail of `m` is the Rust `512 side_fold(m,0) + 512 side_fold(m,1)`. -/
theorem libra_bsum (m : Fin 1024 → K) :
    bsum 10 (libraTail m) = sideFold (natRead m) 0 * 512 + sideFold (natRead m) 1 * 512 := by
  have e : libraTail m = fun v =>
      sidePoly (natRead m) (v 8) + sidePoly (fun k => natRead m (28 + k)) (v 9) :=
    funext (libraTail_side m)
  rw [e, bsum_add, bsum_coord 10 8 (sidePoly (natRead m)),
    bsum_coord 10 9 (sidePoly (fun k => natRead m (28 + k))), sidePoly_sum, sidePoly_sum]
  simp only [sideFold, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  norm_num
  ring

/-! ### The mask sum -/

/-- The model's mask value at row `r` of `t`, at the Rust row point. -/
def rowMaskModel {F : Subfield K} (B : PackBasis F) (t : Trace K) (r : Fin 1024) : K :=
  maskValue B (fun c => t (Fin.castLE (by omega) c) r) (fun c => t ⟨16 + c.val, by omega⟩ r)
    (t 27 r) (ofBool (rowBits r))

/-- `maskTotal` is the row sum of the mask value plus the Libra Boolean sum. -/
theorem maskTotal_split {F : Subfield K} (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (t : Trace K) :
    maskTotal (maskClaimsR0 B) pi t =
      (∑ r : Fin 1024, rowMaskModel B t r) + bsum 10 (libraTail (coeffsOf pi t 28)) := by
  unfold maskTotal
  have e : (fun b : Fin 10 → Bool => maskClaimsR0 B (fun l => honestClaims t (ofBool b) 0 l)
      (honestExtra pi t (ofBool b)) (ofBool b)) =
      fun b => rowMaskModel B t (rowOf b) + libraTail (coeffsOf pi t 28) (ofBool b) := by
    funext b
    simp only [maskClaimsR0, honestExtra, dot_libraWeight, rowMaskModel, rowBits_rowOf,
      honestClaims_ofBool]
  rw [e, bsumB_add, bsumB_rowOf (fun r => rowMaskModel B t r), ← bsum_eq_bsumB]

/-- Rust `mask_sum`, from the 1024 row values `row_mask_value` and `dc`. -/
def maskSumRust (rowMask : Fin 1024 → K) (dc : Nat → K) : K :=
  (∑ r : Fin 1024, rowMask r) + sideFold dc 0 * 512 + sideFold dc 1 * 512

/-- MAIN (b). If each Rust row value is the model's mask value at that row, the Rust `mask_sum`
with `dc = variant.coefficients(d)` (d = column 28) is `maskTotal (maskClaimsR0 B) piS2 t`. -/
theorem maskSum_eq {F : Subfield K} (B : PackBasis F) (t : Trace K) (rowMask : Fin 1024 → K)
    (hrow : ∀ r, rowMask r = rowMaskModel B t r) :
    maskSumRust rowMask (dcOf (t 28)) = maskTotal (maskClaimsR0 B) piS2 t := by
  rw [maskTotal_split, libra_bsum, maskSumRust, Finset.sum_congr rfl (fun r _ => hrow r), add_assoc]
  all_goals rfl

end Generic

/-! ### Transport by a ring hom -/
section Map
variable {K L : Type} [Field K] [Field L] (f : K →+* L)

theorem map_hornerAux (c : Nat → K) (x : K) : ∀ (n : Nat) (v : K),
    f (hornerAux c x n v) = hornerAux (fun k => f (c k)) (f x) n (f v)
  | 0, v => rfl
  | n + 1, v => by rw [hornerAux, map_hornerAux c x n, hornerAux, map_add, map_mul]

theorem map_extraRust (dc : Nat → K) (a b : K) :
    f (extraRust dc a b) = extraRust (fun j => f (dc j)) (f a) (f b) := by
  simp only [extraRust, map_add, map_zero, map_hornerAux]

theorem map_sideFold (dc : Nat → K) (s : Nat) :
    f (sideFold dc s) = sideFold (fun j => f (dc j)) s := by
  simp only [sideFold, map_add, map_sum]

theorem map_maskSumRust (rowMask : Fin 1024 → K) (dc : Nat → K) :
    f (maskSumRust rowMask dc) = maskSumRust (fun r => f (rowMask r)) (fun j => f (dc j)) := by
  simp only [maskSumRust, map_add, map_sum, map_mul, map_sideFold, map_ofNat]

theorem map_dcOf (d : Fin 1024 → K) : (fun j => f (dcOf d j)) = dcOf (fun r => f (d r)) := by
  funext j
  simp only [dcOf]
  split_ifs <;> simp only [map_zero]

end Map

#print axioms rowS2_rowS2
#print axioms extra_eq
#print axioms bsum_coord
#print axioms libra_bsum
#print axioms maskTotal_split
#print axioms maskSum_eq
#print axioms map_extraRust
#print axioms map_maskSumRust
#print axioms map_dcOf
end AspisRefine.LibraW6
