import Mathlib.Tactic

/-! Authored rational budget; no source law or cryptographic axiom is declared.
The eventwise transport premises below are supplied by a joint coupling,
not by marginal entropy. Source instances remain named in PTOP-RESULT.md. -/
noncomputable section
open Classical
namespace PTOP.OracleBudget
open scoped BigOperators

def perAttempt : ℕ :=
  let f := 2^18
  2+1+2+42750+8193+(3*f+1)+3*f+3*f+3*(f-1)+82+33

def nTotal : ℕ := 8 * perAttempt
-- Root-seed addresses: two seed derivations and three salt trees per attempt.
def nSeed : ℕ := 8 * (3 * 2^18 + 2)
-- Padding with zero-event slots includes public calls and intentional repeats.
def nDigest : ℕ := nTotal - nSeed

def seedAtom : ℚ := 1 / ((2:ℚ)^256 - 1)
def digestAtom : ℚ := 1 / (2:ℚ)^256
-- All unordered prover-site pairs; hidden/public pairs are included.
def pairs : ℕ := nTotal * (nTotal - 1) / 2

def leakageValues : ℚ := 9
-- Each public-view prover operand is an additional guess against every site.
-- nPub is padded by nTotal; different-carrier Alias pairs remain separate.
def nPub : ℕ := nTotal
def hitRate : ℚ := leakageValues * (nSeed * seedAtom + nDigest * digestAtom)
def publicGuessBudget : ℚ := nPub * nTotal * leakageValues * seedAtom
def aliasBudget : ℚ := pairs * leakageValues * seedAtom + publicGuessBudget
def gRO (q : ℕ) : ℚ := q * hitRate + aliasBudget

theorem inventory : perAttempt = 3196789 ∧ nTotal = 25574312 ∧
    nSeed = 6291472 ∧ nDigest = 19282840 ∧ pairs = 327022704349516 := by
  norm_num [perAttempt, nTotal, nSeed, nDigest, pairs]

theorem atoms : 0 < digestAtom ∧ digestAtom ≤ seedAtom := by
  norm_num [digestAtom, seedAtom]

/-- Finite union bound, applicable to first-Hit and first-Alias events.
Weights need not be normalized, so stopped histories need no renormalization. -/
theorem union_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (bad : I → Ω → Prop)
    [∀ i, DecidablePred (bad i)] (b : I → ℚ)
    (hb : ∀ i, (∑ x, if bad i x then w x else 0) ≤ b i) :
    (∑ x, if ∃ i, bad i x then w x else 0) ≤ ∑ i, b i := by
  classical
  calc
    _ ≤ ∑ x, ∑ i, if bad i x then w x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        have hs : (if bad i x then w x else 0) ≤
            ∑ j, if bad j x then w x else 0 :=
          Finset.single_le_sum (f := fun j => if bad j x then w x else 0) (fun j _ => by split_ifs <;> simp [hw x])
            (Finset.mem_univ i)
        simpa [hi] using hs
      · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hw x])
    _ = ∑ i, ∑ x, if bad i x then w x else 0 := Finset.sum_comm
    _ ≤ ∑ i, b i := Finset.sum_le_sum (fun i _ => hb i)

/-- Uniform cardinal bound, without enumerating the finite index type. -/
theorem bounded_union {Ω : Type*} [Fintype Ω] (n : ℕ)
    (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (bad : Fin n → Ω → Prop)
    [∀ i, DecidablePred (bad i)] (a : ℚ)
    (hb : ∀ i, (∑ x, if bad i x then w x else 0) ≤ a) :
    (∑ x, if ∃ i, bad i x then w x else 0) ≤ n * a := by
  classical
  have hu := union_bound w hw bad (fun _ => a) hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  convert hu using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∃ i, bad i x <;> simp [hx]

/-- The per-site bounds are subprobability bounds obtained from conditional
atoms and original prefix weights; site dependence is unrestricted. -/
theorem query_hit {Ω I : Type*} [Fintype Ω] [Fintype I] (q : ℕ)
    (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (bad : Fin q → I → Ω → Prop)
    (a : I → ℚ) (rate : (∑ i, a i) ≤ hitRate)
    (hb : ∀ j i, (∑ x, if bad j i x then w x else 0) ≤ a i) :
    (∑ x, if ∃ j i, bad j i x then w x else 0) ≤ q * hitRate := by
  classical
  apply bounded_union q w hw (fun j x => ∃ i, bad j i x) hitRate
  intro j
  exact (union_bound w hw (bad j) a (hb j)).trans rate

/-- First-Alias events are injected into the padded unordered-pair capacity. -/
theorem alias_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) (bad : Fin pairs → Ω → Prop)
    (hb : ∀ i, (∑ x, if bad i x then w x else 0) ≤ leakageValues * seedAtom) :
    (∑ x, if ∃ i, bad i x then w x else 0) ≤ aliasBudget := by
  classical
  have h := bounded_union pairs w hw bad (leakageValues * seedAtom) hb
  have hp : 0 ≤ publicGuessBudget := by
    norm_num [publicGuessBudget, nPub, nTotal, perAttempt, leakageValues, seedAtom]
  unfold aliasBudget
  nlinarith

/-- Conditional composition: r,s,t are masses of the SAME arbitrary event
in Real', Split and G. hit/alias are subprobability first-bad masses.
The two transport inequalities require the off-bad joint couplings. -/
theorem freshRootCoupling (q : ℕ) (r s t hit collision : ℚ)
    (realSplit : |r-s| ≤ hit) (splitGame : |s-t| ≤ collision)
    (hitBound : hit ≤ q * hitRate) (aliasBound : collision ≤ aliasBudget) :
    |r-t| ≤ gRO q := by
  have h := abs_add_le (r-s) (s-t)
  have he : r-t = (r-s)+(s-t) := by ring
  rw [he]
  unfold gRO
  linarith

theorem hit_bound (q : ℕ) :
    (q:ℚ) * hitRate ≤ q * nTotal * leakageValues * seedAtom := by
  have ha := atoms
  have hn : (nSeed:ℚ) + nDigest = nTotal := by
    norm_num [nSeed, nDigest, nTotal, perAttempt]
  have hd : (0:ℚ) ≤ nDigest := Nat.cast_nonneg _
  have hq : (0:ℚ) ≤ q := Nat.cast_nonneg _
  have hr : hitRate ≤ nTotal * leakageValues * seedAtom := by
    unfold hitRate
    have hm := mul_le_mul_of_nonneg_left ha.2 hd
    have hh := add_le_add (le_refl ((nSeed:ℚ)*seedAtom)) hm
    rw [← hn]
    nlinarith [show 0 ≤ leakageValues by norm_num [leakageValues]]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hr hq

theorem targetBudget (d : ℚ) (hd : d < 1/(2:ℚ)^113) :
    16*d + 2*gRO (2^127) < 1/(2:ℚ)^100 := by
  have h : 16*(1/(2:ℚ)^113) + 2*gRO (2^127) < 1/(2:ℚ)^100 := by
    norm_num [gRO, hitRate, aliasBudget, seedAtom, digestAtom,
      nSeed, nDigest, pairs, nTotal, perAttempt, leakageValues, publicGuessBudget, nPub]
  linarith

theorem gRO_mono {q r : ℕ} (h : q ≤ r) : gRO q ≤ gRO r := by
  have hp : 0 ≤ hitRate := by
    norm_num [hitRate, seedAtom, digestAtom, nSeed, nDigest, nTotal, perAttempt, leakageValues]
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (q:ℚ) ≤ r) hp
  unfold gRO
  linarith

theorem next_power_fails (d : ℚ) (hd : 0 ≤ d) :
    1/(2:ℚ)^100 ≤ 16*d + 2*gRO (2^128) := by
  have h : 1/(2:ℚ)^100 ≤ 2*gRO (2^128) := by
    norm_num [gRO, hitRate, aliasBudget, seedAtom, digestAtom,
      nSeed, nDigest, pairs, nTotal, perAttempt, leakageValues, publicGuessBudget, nPub]
  linarith

theorem largest_power (d : ℚ) (hd0 : 0 ≤ d) (hd : d < 1/(2:ℚ)^113) :
    (16*d + 2*gRO (2^127) < 1/(2:ℚ)^100) ∧
    ∀ k : ℕ, 127 < k → ¬(16*d + 2*gRO (2^k) < 1/(2:ℚ)^100) := by
  refine ⟨targetBudget d hd, ?_⟩
  intro k hk hbad
  have hm := gRO_mono (Nat.pow_le_pow_right (by omega : 0 < 2)
    (by omega : 128 ≤ k))
  have hf := next_power_fails d hd0
  linarith

#print axioms inventory
#print axioms atoms
#print axioms union_bound
#print axioms bounded_union
#print axioms query_hit
#print axioms alias_bound
#print axioms freshRootCoupling
#print axioms hit_bound
#print axioms targetBudget
#print axioms gRO_mono
#print axioms next_power_fails
#print axioms largest_power
end PTOP.OracleBudget
