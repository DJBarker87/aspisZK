import WireAssemblyPart1
import B12P12FinalRounds
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine4
open V2.ZK3 V2.ZK3.Concrete V2.ZK3.Honest V2.ZK3.Honest.Trial
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Doubling map on circle x-coordinates: `x ↦ 2 * x^2 - 1`. -/
private def dbl (x : M) : M := 2 * x ^ 2 - 1

private theorem dbl_power (n : ℕ) :
    dbl (Domain.power n).1 = (Domain.power (2 * n)).1 := by
  rw [dbl, show 2 * n = n + n from two_mul n, Domain.powerAdd]
  simp only [Domain.mul]
  have h := Domain.onCircle n
  unfold Domain.unit at h
  linear_combination h

private theorem rev_eq_div4 (q : ℕ) :
    Domain.rev 21 q = Domain.rev 21 (q / 4 * 4) + (q % 2) * 2 ^ 20 + ((q / 2) % 2) * 2 ^ 19 := by
  have h1 (n u : ℕ) : Domain.rev (n + 2) u =
      Domain.rev n (u / 4) + (u % 2) * 2 ^ (n + 1) + ((u / 2) % 2) * 2 ^ n := by
    rw [Domain.rev, Domain.rev]
    have hdiv : u / 2 / 2 = u / 4 := Nat.div_div_eq_div_mul u 2 2
    rw [hdiv]
    ring
  have h0 : (q / 4 * 4) % 2 = 0 := by omega
  have h02 : ((q / 4 * 4) / 2) % 2 = 0 := by omega
  have h04 : (q / 4 * 4) / 4 = q / 4 := by omega
  rw [show (21 : ℕ) = 19 + 2 from rfl, h1 19 q, h1 19 (q / 4 * 4), h0, h02, h04]
  ring

private def sqIter : ℕ → M × M → M × M
  | 0, pt => pt
  | n + 1, pt => sqIter n (Domain.mul pt pt)

private theorem sqIter_power (k n : ℕ) :
    sqIter k (Domain.power n) = Domain.power (2 ^ k * n) := by
  induction k generalizing n with
  | zero => simp [sqIter]
  | succ k ih =>
    rw [sqIter, ← Domain.powerAdd, ih, pow_succ]
    congr 1; ring

private theorem power_2pow31 : Domain.power (2 ^ 31) = (1, 0) := by
  have h1 : Domain.power 1 = Domain.g := by simp [Domain.power, Domain.mul]
  have h2 : sqIter 31 Domain.g = Domain.power (2 ^ 31) := by
    rw [← h1, sqIter_power, mul_one]
  rw [← h2]
  decide +kernel

attribute [local irreducible] Domain.rev Domain.power

private theorem power_add_period (a k : ℕ) :
    Domain.power (a + 2 ^ 31 * k) = Domain.power a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Domain.powerAdd, power_2pow31]
    simp only [Domain.mul, mul_one, mul_zero, sub_zero, zero_add]
    exact ih

/-- Doubling `Domain.node i` twice yields the exact `replayNode` coordinate
used in the 6-round certificate prover (`WireAssemblyRefine`). -/
theorem dbl_dbl_node_eq_replayNode (i : Line₁) :
    dbl (dbl (Domain.node i)) = replayNode (Exchange.line i).val := by
  let q := (Exchange.line i).val
  have h1 : dbl (dbl (Domain.node i)) = (Domain.power (8 * (128 + 512 * Domain.rev 21 q))).1 := by
    rw [Domain.double, dbl_power, dbl_power]
    congr 2; ring
  have h2 : replayNode q = (Domain.power (8 * (128 + 512 * Domain.rev 21 (q / 4 * 4)))).1 := by
    unfold replayNode replayLineZ
    change dbl (dbl (dbl (Domain.factored (q / 4 * 4)).1)) = _
    rw [Domain.tables, Domain.direct, dbl_power, dbl_power, dbl_power]
    congr 2; ring
  rw [h1, h2, rev_eq_div4 q]
  have hexp : 8 * (128 + 512 * (Domain.rev 21 (q / 4 * 4) + q % 2 * 2 ^ 20 + q / 2 % 2 * 2 ^ 19)) =
      8 * (128 + 512 * Domain.rev 21 (q / 4 * 4)) + 2 ^ 31 * (2 * (q % 2) + q / 2 % 2) := by
    ring
  rw [hexp, power_add_period]

/-- Shifting a 6-bit index by 2 (`4 * k`) corresponds to doubling the base
circle coordinate twice inside `V2.ZK3.Concrete.line`. -/
theorem line_mul4_eq_dbl_dbl (x : M) (k : ℕ) :
    V2.ZK3.Concrete.line x (4 * k) 8 = V2.ZK3.Concrete.line (dbl (dbl x)) k 6 := by
  unfold V2.ZK3.Concrete.line
  have hsplit : Finset.range 8 = insert 0 (insert 1 ((Finset.range 6).image (· + 2))) := by
    decide
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_image (fun a _ b _ h => by omega)]
  have hb0 : (4 * k).testBit 0 = false := by
    rw [Nat.testBit_zero]; simp; omega
  have hb1 : (4 * k).testBit 1 = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp; omega
  simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, one_mul]
  apply Finset.prod_congr rfl
  intro b _
  have htb : (4 * k).testBit (b + 2) = k.testBit b := by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      pow_add, mul_comm (2 ^ b) (2 ^ 2)]
    have h4 : (2 ^ 2 : ℕ) = 4 := rfl
    rw [h4, Nat.mul_div_mul_left k (2 ^ b) (by decide)]
  rw [htb]
  have hiter : (fun y : M => 2 * y ^ 2 - 1)^[b + 2] x =
      (fun y : M => 2 * y ^ 2 - 1)^[b] (dbl (dbl x)) := by
    rw [Function.iterate_add_apply]
    rfl
  rw [hiter]

/-- Exact equality of the certificate prover's query weight `qry0` with the model's
`Wire.queryWeight` on every coordinate `j` and every challenge tuple. -/
theorem queryWeight_eq_qry0 (z : Trial.Pool) (e : Fin orderF ≃ F) (x : Prefix) (j : ℕ) :
    V2.ZK3.Campaign.Seeded.Online.Wire.queryWeight z e x j =
      ∑ i : Fin 21, algebraMap F G (scalar e x 222 ^ i.val) *
        algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (Trial.Lines.sequence z i.rev)).val) j 6) := by
  unfold V2.ZK3.Campaign.Seeded.Online.Wire.queryWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [line_mul4_eq_dbl_dbl, dbl_dbl_node_eq_replayNode]

/-- Exact equality of the certificate prover's relation weight `rel0` with the
model's `Wire.relationWeight` on every `p : Points` and every `j < 64`. -/
theorem relationWeight_eq_rel0 (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, zs q = ((1 - p.t q ^ 2) / (1 + p.t q ^ 2), 2 * p.t q / (1 + p.t q ^ 2)))
    (j : ℕ) (hj : j < 64) :
    V2.ZK3.Campaign.Seeded.Online.Wire.relationWeight p j =
      ∑ k : Fin 8, dualRawWeightG p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val) := by
  unfold V2.ZK3.Campaign.Seeded.Online.Wire.relationWeight
  rw [div_eq_mul_inv, mul_comm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  have hterm (s : Fin 16) :
      (16 : G)⁻¹ *
        (Concrete.dualWeight p (16 * j + s.val) * p.alpha ^ ((4 - s.val % 4) % 4) *
          p.beta ^ ((4 - s.val / 4) % 4)) =
      ∑ k : Fin 8,
        ((1 / 16 : G) *
          (p.alpha ^ permVal (s.val % 4) * p.beta ^ permVal (s.val / 4) *
            algebraMap F G (rawWeightF p.x zs k.val (16 * j + s.val)))) *
        algebraMap F G (p.kappa ^ k.val) := by
    unfold Concrete.dualWeight permVal
    rw [← Fin.sum_univ_eq_sum_range, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, rawWeightF_eq_concrete_W p zs hzs k.val (16 * j + s.val) k.isLt (by omega), one_div]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul]
  congr 1
  unfold dualRawWeightG
  rw [Finset.mul_sum]

#print axioms dbl_dbl_node_eq_replayNode
#print axioms line_mul4_eq_dbl_dbl
#print axioms queryWeight_eq_qry0
#print axioms relationWeight_eq_rel0
end V2.Coupling.Fifteen.Arith
