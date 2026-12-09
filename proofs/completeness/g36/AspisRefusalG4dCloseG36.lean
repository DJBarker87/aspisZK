import AspisRefusalG4dPolyG36
import AspisRefusalG4dB0V1KG36
import AspisRefusalG4dCOwn0G36
import AspisRefusalG4dCOwn1G36
import AspisRefusalG4dCOwn2G36
import AspisRefusalG4dEvalY0G36
import AspisRefusalG4dEvalY1G36
import AspisRefusalG4dEvalR0G36
import AspisRefusalG4dEvalR1G36
import AspisRefusalG4dEvalR2G36
import AspisRefusalG4dEvalR3G36
import AspisRefusalG4dLU0G36
import AspisRefusalG4dLU1G36
import AspisRefusalG4dLU2G36
import AspisRefusalG4dLU3G36
import AspisRefusalG4dLU4G36
import AspisRefusalG4dLU5G36

/-!
# G36 Guard 5 (`G4d`) Closure: Unconditional Kernel-Checked Point Witness & Bound `≤ 384 / 1000`

Proves `g4dSchurPoly.det ≠ 0` by evaluating the `1824 × 1824` denominator-cleared Schur-complement
polynomial matrix `g4dSchurPoly` at the concrete witness `(witU0, witY0)` and verifying:
1. Block-diagonal top-left `D_own` (`744 × 744`, 9 copies of `46 × 46` `B0` + 15 copies of `22 × 22` `V1`)
   is invertible via `g4dB0Inv_ok` and `g4dV1Inv_ok`.
2. `D_own * K_mat = B_sem` via `g4dK0_480_ok`, `g4dKV_480_ok`, and `g4dKLn0_ok..g4dKLn8_ok`.
3. `C_own` (`1080 × 744`) and `Y_sem` (`1080 × 1080`) match the packed certificates
   (`g4dSOwn`, `g4dCOwnLn0..8`, `g4dST0_0..4`, `g4dST1_0..4`, `g4dEvalY0..1`).
4. `R_mat + C_own * K_mat = Y_sem` via `g4dEvalR0..3_ok`.
5. `R_mat.det ≠ 0` via pivoted packed-Nat LU (`g4dPerm_ok`, `g4dUShifted_ok`, `g4dLU0..5_ok`,
   `det_ne_zero_of_packed_LU`, and `Matrix.det_permute`).
6. By Schur complement (`M_wit.det = D_own.det * R_mat.det ≠ 0`), `g4dSchurPoly.det ≠ 0`,
   and `g4d_real_failFrac_of_det_ne_zero` closes Guard 5 with `≤ 384 / 1000`.
-/

set_option autoImplicit false

namespace AspisG36.G4d

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel
open AspisG33.Generic
open AspisG34.Generic AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric AspisG35.Raw112
open AspisG35.G4bCert (g4bS0Idx g4bS1Idx g4bS2Idx g4bS3Idx)
open AspisG36.PackedCore hiding qMulCoeff
open AspisG36.PackedGeneric
open AspisG36.G4dGeneric AspisG36.G4dTables AspisG36.G4dEvalCore AspisG36.G4dCert AspisG36.G4dPoly

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. Concrete Witness `(witU0, witY0)` and Arithmetic Casting Helpers -/

def witU0 : Fin 22 → M31 := fun q => (g4dU0 q.val : M31)

def witChal14 : Fin 14 → QM31 := fun k =>
  if k.val < 10 then qNatToQM31 (g4dA0 k.val)
  else match k.val with
  | 10 => qNatToQM31 g4dT0
  | 11 => qNatToQM31 g4dT1
  | 12 => qNatToQM31 g4dGamma.1
  | _ => qNatToQM31 g4dGamma.2

def witY0 : Fin 56 → M31 := chal14To56Equiv witChal14

def witY48 : Fin 48 → M31 := fun i => witY0 (Fin.castLE (by omega) i)

noncomputable def evalTwoWit : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31) →+* M31 :=
  (MvPolynomial.eval witU0).comp (MvPolynomial.map (MvPolynomial.eval witY0))

noncomputable def M_wit : Matrix (Fin 1824) (Fin 1824) M31 :=
  g4dSchurPoly.map evalTwoWit

private theorem natCast_modP (u : ℕ) : ((u % AspisG36.PackedCore.P : ℕ) : M31) = (u : M31) := by
  change ((u % FieldInstance54.P : ℕ) : ZMod FieldInstance54.P) = (u : ZMod FieldInstance54.P)
  exact ZMod.natCast_mod u FieldInstance54.P

private theorem addP_cast (a b : ℕ) : ((addP a b : ℕ) : M31) = (a : M31) + (b : M31) := by
  unfold addP; rw [natCast_modP, Nat.cast_add]

private theorem subP_cast (a b : ℕ) : ((subP a b : ℕ) : M31) = (a : M31) - (b : M31) := by
  unfold subP; rw [natCast_modP, Nat.cast_add]
  have hle : b % AspisG36.PackedCore.P ≤ AspisG36.PackedCore.P := Nat.le_of_lt (Nat.mod_lt b (by decide))
  rw [Nat.cast_sub hle, natCast_modP]
  have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
  rw [hP0, zero_sub, sub_eq_add_neg]

private theorem mulP_cast (a b : ℕ) : ((mulP a b : ℕ) : M31) = (a : M31) * (b : M31) := by
  unfold mulP; rw [natCast_modP, Nat.cast_mul]

private theorem negP_cast (a : ℕ) : ((negP a : ℕ) : M31) = -(a : M31) := by
  unfold negP; rw [natCast_modP]
  have hle : a % AspisG36.PackedCore.P ≤ AspisG36.PackedCore.P := Nat.le_of_lt (Nat.mod_lt a (by decide))
  rw [Nat.cast_sub hle, natCast_modP]
  have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
  rw [hP0, zero_sub]

private theorem powP_cast (base : ℕ) : ∀ e : ℕ, ((powP base e : ℕ) : M31) = (base : M31) ^ e
  | 0 => by simp [powP]
  | e + 1 => by simp [powP, mulP_cast, powP_cast base e, pow_succ]

private theorem qm31_ext_limb {x y : QM31} (h : ∀ l : Fin 4, limb x l = limb y l) : x = y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [limb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp_all

private theorem q4Limb_cast (x : Q4) (l : Fin 4) :
    ((q4Limb x l.val : ℕ) : M31) = limb (qNatToQM31 x) l := by
  fin_cases l <;> rfl

private theorem limb_add' (a b : QM31) (l : Fin 4) : limb (a + b) l = limb a l + limb b l := by
  fin_cases l <;> rfl

private theorem limb_sub' (a b : QM31) (l : Fin 4) : limb (a - b) l = limb a l - limb b l := by
  fin_cases l <;> rfl

private theorem limb_neg' (a : QM31) (l : Fin 4) : limb (-a) l = -limb a l := by
  fin_cases l <;> rfl

private theorem limb_zero' (l : Fin 4) : limb (0 : QM31) l = 0 := by
  fin_cases l <;> rfl

private theorem expNat_16_le_19 (ln : Fin 9) : expNat (16 + ln.val) ≤ 19 := by
  fin_cases ln <;> decide

private theorem g4dLaneLen_le_pow15 (ln : Fin 9) : g4dLaneLen ln.val ≤ 2 ^ 15 := by
  fin_cases ln <;> decide

private theorem q4One_cast : qNatToQM31 q4One = 1 := rfl
private theorem q4Zero_cast : qNatToQM31 q4Zero = 0 := rfl

private theorem q4Add_cast (x y : Q4) : qNatToQM31 (q4Add x y) = qNatToQM31 x + qNatToQM31 y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  apply qm31_ext_limb; intro l
  fin_cases l <;> simp [qNatToQM31, q4Add, limb, addP_cast]

private theorem q4Sub_cast (x y : Q4) : qNatToQM31 (q4Sub x y) = qNatToQM31 x - qNatToQM31 y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  apply qm31_ext_limb; intro l
  fin_cases l <;> simp [qNatToQM31, q4Sub, limb, subP_cast]

private theorem q4Neg_cast (x : Q4) : qNatToQM31 (q4Neg x) = -qNatToQM31 x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  apply qm31_ext_limb; intro l
  fin_cases l <;> simp [qNatToQM31, q4Neg, limb, negP_cast]

private theorem q4Scale_cast (c : ℕ) (x : Q4) :
    qNatToQM31 (q4Scale c x) = (c : QM31) * qNatToQM31 x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  apply qm31_ext_limb; intro l
  have hc : (c : QM31) = qNatToQM31 (c, 0, 0, 0) := by
    apply qm31_ext_limb; intro k; fin_cases k <;> simp [qNatToQM31, limb]
  rw [hc, ← qNat_mul_cast]
  fin_cases l <;> simp [qNatToQM31, q4Scale, mulP_cast, addP_cast, subP_cast, limb]

private theorem q4Mul_cast (x y : Q4) : qNatToQM31 (q4Mul x y) = qNatToQM31 x * qNatToQM31 y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  exact qNat_mul_cast (x0, x1, x2, x3) (y0, y1, y2, y3)

private theorem q4PowBinAux_cast :
    ∀ (fuel : ℕ) (x : Q4) (n : ℕ), n < 2 ^ fuel →
      qNatToQM31 (q4PowBinAux fuel x n) = qNatToQM31 x ^ n
  | 0, x, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0; simp [q4PowBinAux, q4One_cast]
  | _ + 1, _, 0, _ => by simp [q4PowBinAux, q4One_cast]
  | _ + 1, x, 1, _ => by simp [q4PowBinAux, q4Mul_cast, q4One_cast]
  | fuel + 1, x, n + 2, hn => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have ih := q4PowBinAux_cast fuel x ((n + 2) / 2) (by omega)
      simp only [q4PowBinAux]
      split_ifs with he
      · have hmod : (n + 2) % 2 = 0 := by simpa using he
        rw [q4Mul_cast, ih, ← pow_add]; congr 1; omega
      · have hmod : (n + 2) % 2 = 1 := by simp only [beq_iff_eq] at he; omega
        rw [q4Mul_cast, q4Mul_cast, ih, ← pow_add, ← pow_succ]; congr 1; omega

private theorem q4PowFast_cast (x : Q4) (n : ℕ) (hn : n < 1024) :
    qNatToQM31 (q4PowFast x n) = qNatToQM31 x ^ n :=
  q4PowBinAux_cast 10 x n (by omega)

private theorem chooseFastAux_eq (n : ℕ) :
    ∀ (rem i acc : ℕ), acc = Nat.choose n i → chooseFastAux n rem i acc = Nat.choose n (i + rem)
  | 0, i, acc, h => by simpa [chooseFastAux] using h
  | rem + 1, i, acc, h => by
      subst h; unfold chooseFastAux
      have hstep : Nat.choose n i * (n - i) / (i + 1) = Nat.choose n (i + 1) := by
        have hmul := Nat.choose_succ_right_eq n i
        rw [Nat.mul_comm (Nat.choose n (i + 1)) (i + 1)] at hmul
        rw [← hmul, Nat.mul_div_right _ (Nat.succ_pos i)]
      rw [hstep, chooseFastAux_eq n rem (i + 1) (Nat.choose n (i + 1)) rfl]
      congr 1; omega

private theorem chooseFast_eq (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  unfold chooseFast
  by_cases h : n < k
  · rw [if_pos h, Nat.choose_eq_zero_of_lt h]
  · rw [if_neg h, chooseFastAux_eq n k 0 1 (Nat.choose_zero_right n).symm, Nat.zero_add]

private theorem lineBasisM31Aux_cast :
    ∀ (fuel m cur acc : ℕ), m < 2 ^ fuel →
      ((lineBasisM31Aux fuel m cur acc : ℕ) : M31) =
        (acc : M31) * PTOP.ProtocolRecords.lineBasis m (cur : M31)
  | 0, m, cur, acc, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; simp [lineBasisM31Aux, PTOP.ProtocolRecords.lineBasis]
  | fuel + 1, m, cur, acc, hm => by
      unfold lineBasisM31Aux
      by_cases hm0 : m = 0
      · subst hm0; simp [PTOP.ProtocolRecords.lineBasis]
      · have hb : (m == 0) = false := beq_false_of_ne hm0
        rw [hb, ite_eq_right Bool.false_ne_true]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        rw [lineBasisM31Aux_cast fuel (m / 2) _ _ (by omega)]
        have hcur' : ((subP (addP (mulP cur cur) (mulP cur cur)) 1 : ℕ) : M31) =
            2 * (cur : M31) * (cur : M31) - 1 := by
          simp only [subP_cast, addP_cast, mulP_cast, Nat.cast_one]; ring
        rw [hcur']
        conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
        rw [ite_eq_right hm0]
        by_cases hodd : m % 2 = 1
        · simp only [hodd, beq_self_eq_true, Nat.one_ne_zero, ↓reduceIte, mulP_cast]; ring
        · have hb2 : (m % 2 == 1) = false := beq_false_of_ne hodd
          have heven : m % 2 = 0 := by omega
          rw [hb2]; simp only [heven, ↓reduceIte, Bool.false_eq_true, one_mul]

private theorem lineBasisM31Aux_lt_P :
    ∀ (fuel m cur acc : ℕ), acc < AspisG36.PackedCore.P →
      lineBasisM31Aux fuel m cur acc < AspisG36.PackedCore.P
  | 0, _, _, _, hacc => hacc
  | fuel + 1, m, cur, acc, hacc => by
      unfold lineBasisM31Aux
      split_ifs
      · exact hacc
      · exact lineBasisM31Aux_lt_P _ _ _ _ (Nat.mod_lt _ (by decide))
      · exact lineBasisM31Aux_lt_P _ _ _ _ hacc

private theorem lineBasisM31_lt_P (m x : ℕ) : lineBasisM31 m x < AspisG36.PackedCore.P :=
  lineBasisM31Aux_lt_P 9 m _ 1 (by decide)

private def q4LtP (x : Q4) : Prop :=
  x.1 < AspisG36.PackedCore.P ∧ x.2.1 < AspisG36.PackedCore.P ∧
  x.2.2.1 < AspisG36.PackedCore.P ∧ x.2.2.2 < AspisG36.PackedCore.P

private theorem q4Mul_ltP (x y : Q4) : q4LtP (q4Mul x y) := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem q4Sub_ltP (x y : Q4) : q4LtP (q4Sub x y) := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem q4One_ltP : q4LtP q4One := ⟨by decide, by decide, by decide, by decide⟩
private theorem q4Zero_ltP : q4LtP q4Zero := ⟨by decide, by decide, by decide, by decide⟩

private theorem q4PowBinAux_ltP : ∀ (fuel : ℕ) (x : Q4) (n : ℕ), q4LtP (q4PowBinAux fuel x n)
  | 0, _, _ => q4One_ltP
  | _ + 1, _, 0 => q4One_ltP
  | _ + 1, _, 1 => q4Mul_ltP _ _
  | _ + 1, _, _ + 2 => by simp only [q4PowBinAux]; split_ifs <;> exact q4Mul_ltP _ _

private theorem q4Limb_ltP {x : Q4} (hx : q4LtP x) (l : ℕ) : q4Limb x l < AspisG36.PackedCore.P := by
  rcases l with _ | _ | _ | _ <;> simp [q4Limb]
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

private theorem eqPtNat_ltP (pts : ℕ → Q4) (row : ℕ) : q4LtP (eqPtNat pts row) := by
  unfold eqPtNat; exact q4Mul_ltP _ _

private theorem circleClearedNat_ltP (s0 m : ℕ) (ia : Bool) (zx zy u den512 : Q4) :
    q4LtP (circleClearedNat s0 m ia zx zy u den512) := by
  unfold circleClearedNat; cases ia <;> exact q4Mul_ltP _ _

private theorem extraNat_ltP (d : ℕ) : q4LtP (extraNat d) := by
  unfold extraNat; split_ifs
  · exact q4PowBinAux_ltP _ _ _
  · exact q4PowBinAux_ltP _ _ _
  · exact q4Zero_ltP

private theorem g4dWeightQNat_ltP (k row : ℕ) : q4LtP (g4dWeightQNat k row) := by
  unfold g4dWeightQNat
  rcases k with _ | _ | _ | _ | _ | _
  · dsimp only; cases isInactNat row <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact eqPtNat_ltP _ _
    · exact q4Sub_ltP _ _
  · dsimp only; cases isInactNat row <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact eqPtNat_ltP _ _
    · exact q4Sub_ltP _ _
  · dsimp only; cases isInactNat row <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact eqPtNat_ltP _ _
    · exact q4Sub_ltP _ _
  · dsimp only; cases isInactNat row <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact extraNat_ltP _
    · exact q4Sub_ltP _ _
  · exact circleClearedNat_ltP _ _ _ _ _ _ _
  · exact circleClearedNat_ltP _ _ _ _ _ _ _

private theorem g4dB0EntryNat_lt_P (i row : ℕ) : g4dB0EntryNat i row < AspisG36.PackedCore.P := by
  unfold g4dB0EntryNat; dsimp only
  split_ifs
  · exact q4Limb_ltP (g4dWeightQNat_ltP (i / 4) row) (i % 4)
  · unfold subP; exact Nat.mod_lt _ (by decide : 0 < AspisG36.PackedCore.P)
  · exact lineBasisM31_lt_P _ _
  · decide
  · decide

private theorem lineBasisM31_cast (m x : ℕ) (hm : m < 512) :
    ((lineBasisM31 m x : ℕ) : M31) = PTOP.ProtocolRecords.lineBasis m (x : M31) := by
  unfold lineBasisM31
  rw [lineBasisM31Aux_cast 9 m (x % AspisG36.PackedCore.P) 1 (by omega), natCast_modP, Nat.cast_one, one_mul]

private theorem lineBasisQ4Aux_cast :
    ∀ (fuel m : ℕ) (cur acc : Q4), m < 2 ^ fuel →
      qNatToQM31 (lineBasisQ4Aux fuel m cur acc) =
        qNatToQM31 acc * PTOP.ProtocolRecords.lineBasis m (qNatToQM31 cur)
  | 0, m, cur, acc, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; simp [lineBasisQ4Aux, PTOP.ProtocolRecords.lineBasis]
  | fuel + 1, m, cur, acc, hm => by
      unfold lineBasisQ4Aux
      by_cases hm0 : m = 0
      · subst hm0; simp [PTOP.ProtocolRecords.lineBasis]
      · have hb : (m == 0) = false := beq_false_of_ne hm0
        rw [hb, ite_eq_right Bool.false_ne_true]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        rw [lineBasisQ4Aux_cast fuel (m / 2) _ _ (by omega)]
        have hcur' : qNatToQM31 (q4Sub (q4Add (q4Mul cur cur) (q4Mul cur cur)) q4One) =
            2 * qNatToQM31 cur * qNatToQM31 cur - 1 := by
          rw [q4Sub_cast, q4Add_cast, q4Mul_cast, q4One_cast]; ring
        rw [hcur']
        conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
        rw [ite_eq_right hm0]
        by_cases hodd : m % 2 = 1
        · simp only [hodd, beq_self_eq_true, Nat.one_ne_zero, ↓reduceIte, q4Mul_cast]; ring
        · have hb2 : (m % 2 == 1) = false := beq_false_of_ne hodd
          have heven : m % 2 = 0 := by omega
          rw [hb2]; simp only [heven, ↓reduceIte, Bool.false_eq_true, one_mul]

private theorem lineBasisQ4_cast (m : ℕ) (x : Q4) (hm : m < 512) :
    qNatToQM31 (lineBasisQ4 m x) = PTOP.ProtocolRecords.lineBasis m (qNatToQM31 x) := by
  unfold lineBasisQ4
  rw [lineBasisQ4Aux_cast 9 m x q4One (by omega), q4One_cast, one_mul]

private theorem evalTwoWit_linePolyMv (m : ℕ) (q : Fin 22) :
    evalTwoWit (linePolyMv m (MvPolynomial.X q)) = PTOP.ProtocolRecords.lineBasis m (witU0 q) := by
  have hgen : ∀ (k : ℕ) (u : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)),
      evalTwoWit (linePolyMv k u) = PTOP.ProtocolRecords.lineBasis k (evalTwoWit u) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u
      conv_lhs => rw [linePolyMv]
      conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
      by_cases hk : k = 0
      · rw [dite_eq_left hk, ite_eq_left hk, map_one]
      · rw [dite_eq_right hk, ite_eq_right hk]
        have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
        rw [map_mul, ih (k / 2) hlt (2 * u * u - 1)]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        congr 1
        split_ifs <;> simp
  rw [hgen m (MvPolynomial.X q)]
  unfold evalTwoWit
  simp [MvPolynomial.map_X]

/-! ## 2. Witness Evaluations of `g4dWeightQ56`, `qGammaDet56`, `qCompNumAB56`, `qClearedComp56` -/

private theorem qEval56_wit_alpha (i : Fin 10) :
    qEval56 witY0 (qAlpha56 i) = qNatToQM31 (g4dA0 i.val) := by
  unfold qAlpha56 witY0
  rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]
  simp [witChal14, i.isLt]

private theorem qEval56_wit_t0 : qEval56 witY0 qT0_56 = qNatToQM31 g4dT0 := by
  unfold qT0_56 witY0; rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]; simp [witChal14]

private theorem qEval56_wit_t1 : qEval56 witY0 qT1_56 = qNatToQM31 g4dT1 := by
  unfold qT1_56 witY0; rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]; simp [witChal14]

private theorem qEval56_wit_gammaRe : qEval56 witY0 qGammaRe56 = qNatToQM31 g4dGamma.1 := by
  unfold qGammaRe56 witY0; rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]; simp [witChal14]

private theorem qEval56_wit_gammaIm : qEval56 witY0 qGammaIm56 = qNatToQM31 g4dGamma.2 := by
  unfold qGammaIm56 witY0; rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]; simp [witChal14]

private theorem qEvalM_wit_qAlpha (i : Fin 10) :
    qEvalM witY48 (qAlpha i) = qNatToQM31 (g4dA0 i.val) := by
  have h : lift48To56 (qAlpha i) = qAlpha56 i := by
    unfold lift48To56 qAlpha qAlpha56 qVar qVar56 QRing.map; simp
  unfold witY48
  rw [← qEval56_lift48To56 witY0 (qAlpha i), h, qEval56_wit_alpha]

private theorem qEvalM_wit_qT0 : qEvalM witY48 qT0 = qNatToQM31 g4dT0 := by
  have h : lift48To56 qT0 = qT0_56 := by unfold lift48To56 qT0 qT0_56 qVar qVar56 QRing.map; simp
  unfold witY48
  rw [← qEval56_lift48To56 witY0 qT0, h, qEval56_wit_t0]

private theorem qEvalM_wit_qT1 : qEvalM witY48 qT1 = qNatToQM31 g4dT1 := by
  have h : lift48To56 qT1 = qT1_56 := by unfold lift48To56 qT1 qT1_56 qVar qVar56 QRing.map; simp
  unfold witY48
  rw [← qEval56_lift48To56 witY0 qT1, h, qEval56_wit_t1]

private def witGammaE : WideE := ⟨qNatToQM31 g4dGamma.1, qNatToQM31 g4dGamma.2⟩

private theorem wideUNat_cast : qNatToQM31 wideUNat = wideU := by
  unfold wideUNat qNatToQM31 wideU; simp

private theorem wMulNat_cast (x y : Q4 × Q4) :
    (⟨qNatToQM31 (wMulNat x y).1, qNatToQM31 (wMulNat x y).2⟩ : WideE) =
      (⟨qNatToQM31 x.1, qNatToQM31 x.2⟩ : WideE) * ⟨qNatToQM31 y.1, qNatToQM31 y.2⟩ := by
  apply QuadraticAlgebra.ext
  · simp [wMulNat, q4Add_cast, q4Mul_cast, wideUNat_cast]; ring
  · simp [wMulNat, q4Add_cast, q4Mul_cast]

private theorem wPowBinAux_cast :
    ∀ (fuel : ℕ) (x : Q4 × Q4) (n : ℕ), n < 2 ^ fuel →
      (⟨qNatToQM31 (wPowBinAux fuel x n).1, qNatToQM31 (wPowBinAux fuel x n).2⟩ : WideE) =
        (⟨qNatToQM31 x.1, qNatToQM31 x.2⟩ : WideE) ^ n
  | 0, _, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0; apply QuadraticAlgebra.ext <;> simp [wPowBinAux, q4One_cast, q4Zero_cast] <;> rfl
  | _ + 1, _, 0, _ => by apply QuadraticAlgebra.ext <;> simp [wPowBinAux, q4One_cast, q4Zero_cast] <;> rfl
  | _ + 1, _, 1, _ => by simp [wPowBinAux]
  | fuel + 1, x, n + 2, hn => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have ih := wPowBinAux_cast fuel x ((n + 2) / 2) (by omega)
      simp only [wPowBinAux]
      split_ifs with he
      · have hmod : (n + 2) % 2 = 0 := by simpa using he
        rw [wMulNat_cast, ih, ← pow_add]; congr 1; omega
      · have hmod : (n + 2) % 2 = 1 := by simp only [beq_iff_eq] at he; omega
        rw [wMulNat_cast, wMulNat_cast, ih, ← pow_add, ← pow_succ]; congr 1; omega

private theorem wPowFast_witGamma (n : ℕ) (hn : n < 64) :
    qNatToQM31 (wPowFast g4dGamma n).1 = (witGammaE ^ n).re ∧
    qNatToQM31 (wPowFast g4dGamma n).2 = (witGammaE ^ n).im := by
  have h := wPowBinAux_cast 6 g4dGamma n (by omega)
  exact ⟨congrArg QuadraticAlgebra.re h, congrArg QuadraticAlgebra.im h⟩

private theorem witGamma_consts_cast :
    qEval56 witY0 qGammaDet56 = qNatToQM31 g4dGdet ∧
    (∀ ln : Fin 10, ln.val < 9 →
      qEval56 witY0 (qCompNumA56 ln) = qNatToQM31 (g4dCompA ln.val) ∧
      qEval56 witY0 (qCompNumB56 ln) = qNatToQM31 (g4dCompB ln.val)) := by
  have hok := g4dGammaConsts_ok
  dsimp only at hok
  rw [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hgd, hall⟩
  have h27 := wPow56_eval witY0 (qGammaRe56, qGammaIm56) witGammaE qEval56_wit_gammaRe qEval56_wit_gammaIm 27
  have h28 := wPow56_eval witY0 (qGammaRe56, qGammaIm56) witGammaE qEval56_wit_gammaRe qEval56_wit_gammaIm 28
  have hw27 := wPowFast_witGamma 27 (by decide)
  have hw28 := wPowFast_witGamma 28 (by decide)
  constructor
  · unfold qGammaDet56 qGammaPow56
    rw [hgd, map_sub, map_mul, map_mul, h27.1, h27.2, h28.1, h28.2,
      q4Sub_cast, q4Mul_cast, q4Mul_cast, hw27.1, hw27.2, hw28.1, hw28.2]
  · intro ln hln
    have hl := allRange_spec hall ln.val (Nat.zero_le _) hln
    dsimp only at hl
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hl
    have hL := wPow56_eval witY0 (qGammaRe56, qGammaIm56) witGammaE qEval56_wit_gammaRe qEval56_wit_gammaIm (16 + ln.val)
    have hwL := wPowFast_witGamma (16 + ln.val) (by omega)
    constructor
    · unfold qCompNumA56 qGammaPow56
      rw [hl.1, map_sub, map_mul, map_mul, hL.1, hL.2, h28.1, h28.2,
        q4Sub_cast, q4Mul_cast, q4Mul_cast, hwL.1, hwL.2, hw28.1, hw28.2]
    · unfold qCompNumB56 qGammaPow56
      rw [hl.2, map_sub, map_mul, map_mul, h27.1, h27.2, hL.1, hL.2,
        q4Sub_cast, q4Mul_cast, q4Mul_cast, hw27.1, hw27.2, hwL.1, hwL.2]

private theorem isInactNat_iff_not_active (row : Fin 1024) :
    isInactNat row.val = decide (¬ R0P.CopyActiveRow row) := by
  have h : allRange (fun k =>
      if hk : k < 1024 then isInactNat k == decide (¬ R0P.CopyActiveRow ⟨k, hk⟩)
      else true) 0 1024 = true := by decide
  have h1 := allRange_spec h row.val (Nat.zero_le _) row.isLt
  rw [dif_pos row.isLt, beq_iff_eq] at h1
  exact h1

private theorem bitNat_eq_bit (row j : ℕ) : bitNat row j = bit row j := rfl

private theorem eqPtNat_cast (pts : ℕ → Q4) (qpts : Fin 10 → ChalQPoly)
    (hpts : ∀ c : Fin 10, qEvalM witY48 (qpts c) = qNatToQM31 (pts c.val)) (row : ℕ) :
    qEvalM witY48 (qEqPoly row qpts) = qNatToQM31 (eqPtNat pts row) := by
  have hf : ∀ c : Fin 10,
      qEvalM witY48 (if row.testBit (9 - c.val) then qpts c else 1 - qpts c) =
        qNatToQM31 (if bitNat row c.val then pts c.val else q4Sub q4One (pts c.val)) := by
    intro c
    change qEvalM witY48 (if bitNat row c.val then qpts c else 1 - qpts c) = _
    split_ifs
    · exact hpts c
    · rw [map_sub, map_one, q4Sub_cast, q4One_cast, hpts c]
  unfold eqPtNat qEqPoly
  rw [map_prod]
  have hprod : (∏ c : Fin 10, qEvalM witY48 (if row.testBit (9 - c.val) then qpts c else 1 - qpts c)) =
      ∏ c : Fin 10, qNatToQM31 (if bitNat row c.val then pts c.val else q4Sub q4One (pts c.val)) :=
    Finset.prod_congr rfl fun c _ => hf c
  rw [hprod]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_one, Fin.val_zero, Fin.val_succ, q4Mul_cast]
  ring

private theorem succPtNat_cast (c : Fin 10) :
    qEvalM witY48 (qSuccPoint c) = qNatToQM31 (succPtNat c.val) := by
  have hcarry : ∀ k : ℕ, k ≤ 10 →
      qEvalM witY48 (qSuccCarry k) = qNatToQM31 (succCarryNat k) := by
    intro k
    induction k with
    | zero => intro _; simp [qSuccCarry, succCarryNat, q4One_cast]
    | succ k ih =>
      intro hk
      simp only [qSuccCarry, succCarryNat, map_mul, q4Mul_cast, ih (by omega)]
      have hlt : k < 10 := by omega
      simp [hlt, qEvalM_wit_qAlpha]
  unfold qSuccPoint succPtNat
  have hle : 9 - c.val ≤ 10 := by omega
  simp only [map_sub, map_add, map_mul, q4Sub_cast, q4Add_cast, q4Mul_cast,
    qEvalM_wit_qAlpha, hcarry (9 - c.val) hle]

private theorem xor12PtNat_cast (c : Fin 10) :
    qEvalM witY48 (qXor12Point c) = qNatToQM31 (xor12PtNat c.val) := by
  unfold qXor12Point xor12PtNat
  fin_cases c <;> simp [qEvalM_wit_qAlpha, q4Sub_cast, q4One_cast]

private theorem extraNat_cast (d : ℕ) :
    qEvalM witY48 (qExtraPoly d) = qNatToQM31 (extraNat d) := by
  unfold qExtraPoly extraNat
  by_cases h28 : d < 28
  · rw [if_pos h28, if_pos h28, map_pow, qEvalM_wit_qAlpha, q4PowFast_cast _ d (by omega)]
  · rw [if_neg h28, if_neg h28]
    by_cases h56 : d < 56
    · rw [if_pos h56, if_pos h56, map_pow, qEvalM_wit_qAlpha, q4PowFast_cast _ (d - 28) (by omega)]
    · rw [if_neg h56, if_neg h56, map_zero, q4Zero_cast]

private theorem circleClearedNat_cast (s0 m : ℕ) (hm : m < 256) (ia : Bool)
    (tP : ChalQPoly) (tNat den invDen zx zy u den512 : Q4)
    (ht : qEvalM witY48 tP = qNatToQM31 tNat)
    (hden : den = q4Add q4One (q4Mul tNat tNat))
    (hinv : q4Mul den invDen = q4One)
    (hzx : zx = q4Mul (q4Sub q4One (q4Mul tNat tNat)) invDen)
    (hzy : zy = q4Mul (q4Scale 2 tNat) invDen)
    (hu : u = q4Sub (q4Scale 2 (q4Mul zx zx)) q4One)
    (hd512 : den512 = q4PowFast den 512) :
    qEvalM witY48 (circleWeightCleared s0 m ia tP) =
      qNatToQM31 (circleClearedNat s0 m ia zx zy u den512) := by
  set tp := qNatToQM31 tNat
  have hden_eq : qNatToQM31 den = 1 + tp ^ 2 := by
    rw [hden, q4Add_cast, q4One_cast, q4Mul_cast, sq]
  have htp_ne : 1 + tp ^ 2 ≠ 0 := by
    intro h0
    have h1 := congrArg qNatToQM31 hinv
    rw [q4Mul_cast, q4One_cast, hden_eq, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hinv_eq : qNatToQM31 invDen = (1 + tp ^ 2)⁻¹ := by
    have h1 := congrArg qNatToQM31 hinv
    rw [q4Mul_cast, q4One_cast, hden_eq] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hzx_eq : qNatToQM31 zx = (1 - tp ^ 2) / (1 + tp ^ 2) := by
    rw [hzx, q4Mul_cast, q4Sub_cast, q4One_cast, q4Mul_cast, hinv_eq, div_eq_mul_inv, sq]
  have hzy_eq : qNatToQM31 zy = (2 * tp) / (1 + tp ^ 2) := by
    rw [hzy, q4Mul_cast, q4Scale_cast, hinv_eq, div_eq_mul_inv]; simp only [Nat.cast_ofNat]; rfl
  have hu_eq : qNatToQM31 u = (1 - 6 * tp ^ 2 + tp ^ 4) / (1 + tp ^ 2) ^ 2 := by
    rw [hu, q4Sub_cast, q4Scale_cast, q4Mul_cast, q4One_cast, hzx_eq]
    simp only [Nat.cast_ofNat]; field_simp [htp_ne]; ring
  have hu_eq' : 2 * ((1 - tp ^ 2) / (1 + tp ^ 2)) ^ 2 - 1 = qNatToQM31 u := by
    rw [hu_eq]; field_simp [htp_ne]; ring
  have hd512_eq : qNatToQM31 den512 = (1 + tp ^ 2) ^ 512 := by
    rw [hd512, q4PowFast_cast _ 512 (by decide), hden_eq]
  have hdm : (linePolyUniZ m).natDegree ≤ 255 := (linePolyUniZ_natDegree_le m).trans (by omega)
  have hcl : qEvalM witY48 (clearedLinePolyGen (linePolyUniZ m) 255 tP) =
      (1 + tp ^ 2) ^ (2 * 255) * PTOP.ProtocolRecords.lineBasis m (qNatToQM31 u) := by
    rw [clearedLinePolyGen_map, ht, clearedLinePolyGen_eval_field _ 255 hdm tp htp_ne, hu_eq',
      linePolyUniZ_eval_qm31]
  have hlb := lineBasisQ4_cast m u (by omega)
  have hpow512 : (1 + tp ^ 2) ^ 512 = (1 + tp ^ 2) ^ 2 * (1 + tp ^ 2) ^ (2 * 255) := by
    rw [← pow_add]
  have hbase : qEvalM witY48 ((match s0 with
        | 0 => (1 + tP ^ 2) ^ 2
        | 1 => (2 * tP) * (1 + tP ^ 2)
        | 2 => (1 - tP ^ 2) * (1 + tP ^ 2)
        | _ => (1 - tP ^ 2) * (2 * tP)) * clearedLinePolyGen (linePolyUniZ m) 255 tP) =
      qNatToQM31 den512 * qNatToQM31 (match s0 with
        | 0 => lineBasisQ4 m u
        | 1 => q4Mul zy (lineBasisQ4 m u)
        | 2 => q4Mul zx (lineBasisQ4 m u)
        | _ => q4Mul (q4Mul zx zy) (lineBasisQ4 m u)) := by
    rw [map_mul, hcl, hd512_eq, hpow512]
    rcases s0 with _ | _ | _ | _ <;>
      (simp only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, ht, q4Mul_cast, hlb, hzx_eq, hzy_eq];
       generalize (1 + tp ^ 2) ^ (2 * 255) = E;
       generalize PTOP.ProtocolRecords.lineBasis m (qNatToQM31 u) = L;
       field_simp [htp_ne])
  unfold circleWeightCleared circleClearedNat; dsimp only
  cases ia
  · simp only [Bool.false_eq_true, ↓reduceIte, q4Mul_cast]; exact hbase
  · simp only [↓reduceIte, map_sub]
    rw [q4Mul_cast, q4Sub_cast, q4One_cast, mul_sub, mul_one]
    apply congrArg₂ (· - ·)
    · exact hbase
    · rw [hd512_eq]; simp only [map_pow, map_add, map_one, ht]

private theorem g4dWeightQ56_wit_cast (k : Fin 6) (row : Fin 1024) :
    qEval56 witY0 (g4dWeightQ56 k row) = qNatToQM31 (g4dWeightQNat k.val row.val) := by
  have hc := g4dCircleConsts_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0, hi0⟩, hzx0⟩, hzy0⟩, hu0⟩, hd05⟩, hd1⟩, hi1⟩, hzx1⟩, hzy1⟩, hu1⟩, hd15⟩
  have hwc := g4dWeightConsts_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwc
  rcases hwc with ⟨⟨⟨hsuccTbl, heq0A0⟩, heq0Succ⟩, heq0Xor12⟩
  have hsuccFast_cast : ∀ c : Fin 10, qEvalM witY48 (qSuccPoint c) = qNatToQM31 (g4dSuccPtFast c.val) := by
    intro c
    have h := allRange_spec hsuccTbl c.val (Nat.zero_le _) c.isLt
    rw [beq_iff_eq] at h
    rw [h]; exact succPtNat_cast c
  have hia := isInactNat_iff_not_active row
  have hdlt : g4dInvTau row.val < 1024 := (tau_invTauNat row).1
  fin_cases k <;> dsimp only
  · rw [show g4dWeightQ56 ⟨0, _⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then qEqPoly row.val qAlpha - qEqPoly 0 qAlpha else qEqPoly row.val qAlpha) from rfl,
        show g4dWeightQNat 0 row.val = (if isInactNat row.val then q4Sub (eqPtNat g4dA0 row.val) g4dEq0A0 else eqPtNat g4dA0 row.val) from rfl,
        qEval56_lift48To56, ← hia, heq0A0]
    change qEvalM witY48 _ = _
    cases isInactNat row.val <;> simp [map_sub, q4Sub_cast, eqPtNat_cast _ _ qEvalM_wit_qAlpha]
  · rw [show g4dWeightQ56 ⟨1, _⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then qEqPoly row.val qSuccPoint - qEqPoly 0 qSuccPoint else qEqPoly row.val qSuccPoint) from rfl,
        show g4dWeightQNat 1 row.val = (if isInactNat row.val then q4Sub (eqPtNat g4dSuccPtFast row.val) g4dEq0Succ else eqPtNat g4dSuccPtFast row.val) from rfl,
        qEval56_lift48To56, ← hia, heq0Succ]
    change qEvalM witY48 _ = _
    cases isInactNat row.val <;> simp [map_sub, q4Sub_cast, eqPtNat_cast _ _ hsuccFast_cast]
  · rw [show g4dWeightQ56 ⟨2, _⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then qEqPoly row.val qXor12Point - qEqPoly 0 qXor12Point else qEqPoly row.val qXor12Point) from rfl,
        show g4dWeightQNat 2 row.val = (if isInactNat row.val then q4Sub (eqPtNat xor12PtNat row.val) g4dEq0Xor12 else eqPtNat xor12PtNat row.val) from rfl,
        qEval56_lift48To56, ← hia, heq0Xor12]
    change qEvalM witY48 _ = _
    cases isInactNat row.val <;> simp [map_sub, q4Sub_cast, eqPtNat_cast _ _ xor12PtNat_cast]
  · rw [show g4dWeightQ56 ⟨3, _⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then qExtraPoly (invTauNat row.val) - qExtraPoly 0 else qExtraPoly (invTauNat row.val)) from rfl,
        show g4dWeightQNat 3 row.val = (if isInactNat row.val then q4Sub (extraNat (g4dInvTau row.val)) q4One else extraNat (g4dInvTau row.val)) from rfl,
        qEval56_lift48To56, ← hia, show invTauNat row.val = g4dInvTau row.val from rfl]
    change qEvalM witY48 _ = _
    have hex0 : qEvalM witY48 (qExtraPoly 0) = qNatToQM31 q4One := by
      rw [extraNat_cast]; rfl
    cases isInactNat row.val <;> simp [map_sub, q4Sub_cast, extraNat_cast, hex0]
  · rw [show g4dWeightQ56 ⟨4, _⟩ row = lift48To56 (circleWeightCleared (invTauNat row.val % 4) (invTauNat row.val / 4) (decide (¬ R0P.CopyActiveRow row)) qT0) from rfl,
        show g4dWeightQNat 4 row.val = circleClearedNat (g4dInvTau row.val % 4) (g4dInvTau row.val / 4) (isInactNat row.val) g4dZx0 g4dZy0 g4dUT0 g4dDen0_512 from rfl,
        qEval56_lift48To56, ← hia, show invTauNat row.val = g4dInvTau row.val from rfl]
    change qEvalM witY48 _ = _
    exact circleClearedNat_cast _ _ (by omega) _ qT0 g4dT0 g4dDen0 g4dInvDen0 g4dZx0 g4dZy0 g4dUT0 g4dDen0_512
      qEvalM_wit_qT0 hd0 hi0 hzx0 hzy0 hu0 hd05
  · rw [show g4dWeightQ56 ⟨5, _⟩ row = lift48To56 (circleWeightCleared (invTauNat row.val % 4) (invTauNat row.val / 4) (decide (¬ R0P.CopyActiveRow row)) qT1) from rfl,
        show g4dWeightQNat 5 row.val = circleClearedNat (g4dInvTau row.val % 4) (g4dInvTau row.val / 4) (isInactNat row.val) g4dZx1 g4dZy1 g4dUT1 g4dDen1_512 from rfl,
        qEval56_lift48To56, ← hia, show invTauNat row.val = g4dInvTau row.val from rfl]
    change qEvalM witY48 _ = _
    exact circleClearedNat_cast _ _ (by omega) _ qT1 g4dT1 g4dDen1 g4dInvDen1 g4dZx1 g4dZy1 g4dUT1 g4dDen1_512
      qEvalM_wit_qT1 hd1 hi1 hzx1 hzy1 hu1 hd15

private theorem g4dB0EntryNat_cast (i : Fin 46) (row : Fin 1024) :
    ((g4dB0EntryNat i.val row.val : ℕ) : M31) =
      if h24 : i.val < 24 then
        limb (qEval56 witY0 (g4dWeightQ56 ⟨i.val / 4, by omega⟩ row)) ⟨i.val % 4, by omega⟩
      else
        let q : Fin 22 := ⟨i.val - 24, by omega⟩
        if invTauNat row.val % 4 = 0 then
          if decide (¬ R0P.CopyActiveRow row) then PTOP.ProtocolRecords.lineBasis (invTauNat row.val / 4) (witU0 q) - 1
          else PTOP.ProtocolRecords.lineBasis (invTauNat row.val / 4) (witU0 q)
        else
          if decide (¬ R0P.CopyActiveRow row) then -1 else 0 := by
  unfold g4dB0EntryNat
  by_cases h24 : i.val < 24
  · rw [if_pos h24, dif_pos h24, g4dWeightQ56_wit_cast ⟨i.val / 4, by omega⟩ row,
      q4Limb_cast _ ⟨i.val % 4, by omega⟩]
  · rw [if_neg h24, dif_neg h24]
    have hia := isInactNat_iff_not_active row
    have hdlt : g4dInvTau row.val < 1024 := (tau_invTauNat row).1
    have hdlt512 : g4dInvTau row.val / 4 < 512 := by omega
    rw [show invTauNat row.val = g4dInvTau row.val from rfl, ← hia]
    by_cases hs0 : g4dInvTau row.val % 4 = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte]
      cases isInactNat row.val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lineBasisM31_cast _ _ hdlt512
      · simp only [↓reduceIte, subP_cast, Nat.cast_one]
        rw [lineBasisM31_cast _ _ hdlt512]; rfl
    · have hb : (g4dInvTau row.val % 4 == 0) = false := beq_false_of_ne hs0
      simp only [hs0, hb, ↓reduceIte, Bool.false_eq_true]
      cases isInactNat row.val
      · simp
      · simp only [↓reduceIte]
        have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
        rw [Nat.cast_sub (by decide : 1 ≤ AspisG36.PackedCore.P), hP0, Nat.cast_one, zero_sub]

/-! ## 3. Packed-Nat Generic Helpers & Fast LU Soundness -/

private theorem allRangeAux_of_forall : ∀ (fuel : ℕ) (p : ℕ → Bool) (lo len : ℕ),
    len ≤ 2 ^ fuel → (∀ i, lo ≤ i → i < lo + len → p i = true) → allRangeAux (fuel + 1) p lo len = true
  | _, _, _, 0, _, _ => rfl
  | _, p, lo, 1, _, hp => hp lo (Nat.le_refl _) (by omega)
  | 0, _, _, n + 2, hlen, _ => by simp at hlen
  | fuel + 1, p, lo, n + 2, hlen, hp => by
      simp only [allRangeAux, Bool.and_eq_true]
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      exact ⟨allRangeAux_of_forall fuel p lo ((n + 2) / 2) (by omega) (fun i h1 h2 => hp i h1 (by omega)),
             allRangeAux_of_forall fuel p (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) (by omega)
               (fun i h1 h2 => hp i (by omega) (by omega))⟩

private theorem allRange_of_forall (p : ℕ → Bool) (lo len : ℕ) (hlen : len ≤ 32768)
    (hp : ∀ i, lo ≤ i → i < lo + len → p i = true) : allRange p lo len = true :=
  allRangeAux_of_forall 15 p lo len (by change len ≤ 32768; exact hlen) hp

private theorem allRange_zero_and_eq {p : ℕ → Bool} {b c : ℕ} (h : b + c ≤ 32768) :
    (allRange p 0 b && allRange p b c) = allRange p 0 (b + c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine allRange_of_forall p 0 (b + c) h fun i _ hi => ?_
    by_cases hlt : i < b
    · exact allRange_spec h1 i (Nat.zero_le _) (by omega)
    · exact allRange_spec h2 i (by omega) (by omega)
  · intro hall
    exact ⟨allRange_of_forall p 0 b (by omega) (fun i h1 h2 => allRange_spec hall i h1 (by omega)),
           allRange_of_forall p b c (by omega) (fun i h1 h2 => allRange_spec hall i (by omega) (by omega))⟩

private def lPackToBTree (len lPack : ℕ) : BTree ℕ :=
  .leaf ((List.range len).map (fun k => lSlot lPack k))

private theorem lSlot_eq_mod (x k : ℕ) : lSlot x k = (x / 2 ^ (32 * k)) % 2 ^ 32 := by
  unfold lSlot
  rw [Nat.shiftRight_eq_div_pow]
  have hmask : (4294967295 : ℕ) = 2 ^ 32 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem lSlot_zero (k : ℕ) : lSlot 0 k = 0 := by
  simp [lSlot_eq_mod]

private theorem lSlot_mod_low (x m j : ℕ) (hj : j < m) :
    lSlot (x % 2 ^ (32 * m)) j = lSlot x j := by
  rw [lSlot_eq_mod, lSlot_eq_mod]
  have hdiv : 2 ^ (32 * j + 32) ∣ 2 ^ (32 * m) := by
    apply Nat.pow_dvd_pow; omega
  have h1 : (x % 2 ^ (32 * m)) % (2 ^ (32 * j) * 2 ^ 32) = x % (2 ^ (32 * j) * 2 ^ 32) := by
    rw [← Nat.pow_add]; exact Nat.mod_mod_of_dvd x hdiv
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h1]

private theorem lSlot_div_high (x m j : ℕ) :
    lSlot (x / 2 ^ (32 * m)) j = lSlot x (m + j) := by
  rw [lSlot_eq_mod, lSlot_eq_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2; ring

private theorem sub_div_mul_eq_mod (x m : ℕ) : x - (x / m) * m = x % m := by
  have h := Nat.div_add_mod x m
  rw [Nat.mul_comm] at h; omega

private theorem checkLPackAux_spec (uShifted : BTree ℕ) :
    ∀ (fuel k len x : ℕ) (ok : Bool) (s : ℕ),
      x < 2 ^ (32 * len) →
      checkLPackAux uShifted fuel k len x = (ok, s) →
      ok = true →
      (∀ j < len, lSlot x j < 2147483648) ∧
      s = ∑ j : Fin len, lSlot x j.val * (uShifted.getD 0 (k + j.val) <<< (80 * (k + j.val)))
  | 0, _, _, _, _, _, _, h, hok => by
      simp [checkLPackAux] at h; rcases h with ⟨rfl, _⟩; cases hok
  | _ + 1, _, 0, _, _, _, _, h, _ => by
      simp [checkLPackAux] at h; rcases h with ⟨_, rfl⟩
      exact ⟨fun j hj => by omega, by simp⟩
  | _ + 1, k, 1, x, ok, s, hx, h, hok => by
      simp only [checkLPackAux] at h
      have hslot0 : lSlot x 0 = x := by
        rw [lSlot_eq_mod]; simp only [Nat.mul_zero, pow_zero, Nat.div_one]
        exact Nat.mod_eq_of_lt (by simpa using hx)
      by_cases hx0 : x = 0
      · subst hx0
        simp at h; rcases h with ⟨_, rfl⟩
        exact ⟨fun j hj => by rw [lSlot_zero]; decide, by simp [lSlot_zero]⟩
      · have hx0b : (x == 0) = false := beq_false_of_ne hx0
        rw [hx0b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : x < 2147483648
        · rw [if_pos hlt] at h
          simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          refine ⟨fun j hj => ?_, ?_⟩
          · have hj0 : j = 0 := by omega
            subst hj0; simpa [hslot0] using hlt
          · simp [hslot0]
        · rw [if_neg hlt] at h
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; cases hok
  | fuel + 1, k, len + 2, x, ok, s, hx, h, hok => by
      simp only [checkLPackAux] at h
      by_cases hx0 : x = 0
      · subst hx0
        simp at h; rcases h with ⟨_, rfl⟩
        exact ⟨fun j hj => by rw [lSlot_zero]; decide, by simp [lSlot_zero]⟩
      · have hx0b : (x == 0) = false := beq_false_of_ne hx0
        rw [hx0b] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        set half := (len + 2) / 2
        set hi := x >>> (32 * half)
        set lo := x - (hi <<< (32 * half))
        have hhi_eq : hi = x / 2 ^ (32 * half) := by
          simp only [hi, Nat.shiftRight_eq_div_pow]
        have hlo_eq : lo = x % 2 ^ (32 * half) := by
          simp only [lo, Nat.shiftLeft_eq, hhi_eq]
          exact sub_div_mul_eq_mod x (2 ^ (32 * half))
        have hhi_lt : hi < 2 ^ (32 * (len + 2 - half)) := by
          rw [hhi_eq, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity))]
          rw [← Nat.pow_add]
          have hexp : 32 * (len + 2 - half) + 32 * half = 32 * (len + 2) := by omega
          rw [hexp]; exact hx
        have hlo_lt : lo < 2 ^ (32 * half) := by
          rw [hlo_eq]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
        cases hL : checkLPackAux uShifted fuel k half lo with
        | mk okL sL =>
          rw [hL] at h
          cases okL with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩; cases hok
          | true =>
            simp only [↓reduceIte] at h
            cases hR : checkLPackAux uShifted fuel (k + half) (len + 2 - half) hi with
            | mk okR sR =>
              rw [hR] at h
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ihL := checkLPackAux_spec uShifted fuel k half lo true sL hlo_lt hL rfl
              have ihR := checkLPackAux_spec uShifted fuel (k + half) (len + 2 - half) hi okR sR hhi_lt hR hok
              refine ⟨fun j hj => ?_, ?_⟩
              · by_cases hjm : j < half
                · have := ihL.1 j hjm
                  rwa [hlo_eq, lSlot_mod_low x half j hjm] at this
                · have hjm' : j - half < len + 2 - half := by omega
                  have := ihR.1 (j - half) hjm'
                  rw [hhi_eq, lSlot_div_high x half (j - half)] at this
                  have heq : half + (j - half) = j := by omega
                  rwa [heq] at this
              · rw [ihL.2, ihR.2]
                have hsplit : len + 2 = half + (len + 2 - half) := by omega
                have hcast :
                    (∑ j : Fin (len + 2),
                      lSlot x j.val * (uShifted.getD 0 (k + j.val) <<< (80 * (k + j.val)))) =
                    (∑ j : Fin (half + (len + 2 - half)),
                      lSlot x j.val * (uShifted.getD 0 (k + j.val) <<< (80 * (k + j.val)))) := by
                  refine Fintype.sum_equiv (finCongr hsplit) _ _ fun j => by simp
                rw [hcast, Fin.sum_univ_add]
                congr 1
                · refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [Fin.val_castAdd]
                  rw [hlo_eq, lSlot_mod_low x half j.val j.isLt]
                · refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [Fin.val_natAdd]
                  rw [hhi_eq, lSlot_div_high x half j.val, Nat.add_assoc]

private theorem lPackToBTree_getD (len lPack k : ℕ) (hk : k < len) :
    (lPackToBTree len lPack).getD 0 k = lSlot lPack k := by
  simp only [lPackToBTree, BTree.getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]

private theorem checkLURowPack32_imp_checkLURow {n hi48 i : ℕ} (hi : i + 1 ≤ 32768)
    (uShifted : BTree ℕ) (lPack aP qP : ℕ)
    (h : checkLURowPack32 n hi48 uShifted i lPack aP qP = true) :
    checkLURow n hi48 uShifted i (lPackToBTree (i + 1) lPack) aP qP = true := by
  unfold checkLURowPack32 at h
  by_cases htop : (lPack >>> (32 * i) == 1) = true
  · rw [if_pos htop] at h
    have hdiv1 : lPack / 2 ^ (32 * i) = 1 := by
      have := beq_iff_eq.mp htop
      rwa [Nat.shiftRight_eq_div_pow] at this
    have hlPack_lt : lPack < 2 ^ (32 * (i + 1)) := by
      have hlt2 : lPack < 2 * 2 ^ (32 * i) := by
        have hdm := Nat.div_add_mod lPack (2 ^ (32 * i))
        rw [hdiv1, Nat.mul_one] at hdm
        have hmod := Nat.mod_lt lPack (Nat.pos_of_ne_zero (by positivity : 2 ^ (32 * i) ≠ 0))
        omega
      have h2le : 2 * 2 ^ (32 * i) ≤ 2 ^ (32 * (i + 1)) := by
        calc 2 * 2 ^ (32 * i) = 2 ^ (32 * i + 1) := by rw [pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (32 * (i + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdiag : lSlot lPack i = 1 := by
      rw [lSlot_eq_mod, hdiv1]; decide
    cases haux : checkLPackAux uShifted 12 0 (i + 1) lPack with
    | mk ok s =>
      rw [haux] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hok, hq1⟩, hq2⟩, hs_eq⟩
      have ⟨hbd, hsum⟩ := checkLPackAux_spec uShifted 12 0 (i + 1) lPack ok s hlPack_lt haux hok
      unfold checkLURow
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨?_, ?_⟩, hq1⟩, hq2⟩, ?_⟩
      · rw [lPackToBTree_getD (i + 1) lPack i (by omega), hdiag]; rfl
      · refine allRange_of_forall _ 0 (i + 1) hi fun k _ hk => ?_
        rw [lPackToBTree_getD (i + 1) lPack k (by omega)]
        exact decide_eq_true (hbd k (by omega))
      · have hsr : sumRange (fun k =>
            let v := (lPackToBTree (i + 1) lPack).getD 0 k
            if v == 0 then 0 else v * (uShifted.getD 0 k <<< (80 * k))) 0 (i + 1) = s := by
          rw [sumRange_eq_fin _ 0 (i + 1) (by omega), hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Nat.zero_add]
          rw [lPackToBTree_getD (i + 1) lPack j.val j.isLt]
          by_cases hv : lSlot lPack j.val = 0
          · simp [hv]
          · have hvb : (lSlot lPack j.val == 0) = false := beq_false_of_ne hv
            simp [hvb]
        rw [hsr]; exact hs_eq
  · rw [if_neg htop] at h; cases h

private theorem bounds32N_spec {n x : ℕ} (hn : n < 65536)
    (h : checkSlotBounds32N n (hiMaskFast n 32) x = true) :
    x >>> (80 * n) = 0 ∧ x &&& hiMask n 32 = 0 ∧ ∀ j : Fin n, slot x j.val < 2 ^ 32 := by
  unfold checkSlotBounds32N at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, hiMaskFast_eq hn 32] at h
  exact ⟨h.1, h.2, fun j => slot_lt_of_hiMask (by omega) x h.2 j⟩

private theorem bounds48N_spec {n x : ℕ} (hn : n < 65536)
    (h : checkSlotBounds48N n (hiMaskFast n 48) x = true) :
    x >>> (80 * n) = 0 ∧ x &&& hiMask n 48 = 0 ∧ ∀ j : Fin n, slot x j.val < 2 ^ 48 := by
  unfold checkSlotBounds48N at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, hiMaskFast_eq hn 48] at h
  exact ⟨h.1, h.2, fun j => slot_lt_of_hiMask (by omega) x h.2 j⟩

private theorem dotListTerm_eq (rhs : BTree ℕ) (k c : ℕ) :
    dotListTerm rhs k c = c * rhs.getD 0 k := by
  unfold dotListTerm
  by_cases hc : c = 0
  · subst hc; simp
  · rw [beq_false_of_ne hc]; rfl

private theorem sum_cons_shift (rhs : BTree ℕ) (c : ℕ) (rest : List ℕ) (k : ℕ) :
    (∑ j : Fin (c :: rest).length, (c :: rest).getD j.val 0 * rhs.getD 0 (k + j.val)) =
      c * rhs.getD 0 k + ∑ j : Fin rest.length, rest.getD j.val 0 * rhs.getD 0 ((k + 1) + j.val) := by
  rw [List.length_cons, Fin.sum_univ_succ]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [show k + (j.val + 1) = (k + 1) + j.val by omega]

private theorem dotListPacked_eq (rhs : BTree ℕ) (cs : List ℕ) (k acc : ℕ) :
    dotListPacked.go rhs k cs acc =
      acc + ∑ j : Fin cs.length, cs.getD j.val 0 * rhs.getD 0 (k + j.val) := by
  fun_induction dotListPacked.go rhs k cs acc with
  | case1 k c0 c1 c2 c3 c4 c5 c6 c7 rest acc s0 s1 ih =>
      rw [ih]
      simp only [s0, s1, dotListTerm_eq]
      repeat rw [sum_cons_shift]
      simp only [Nat.add_assoc, Nat.reduceAdd]
  | case2 k c rest acc _ ih =>
      rw [ih, dotListTerm_eq, sum_cons_shift]
      omega
  | case3 _ acc => simp

private theorem packed_sum_mod_P_general {n : ℕ} (f _g : Fin n → ℕ) (y q : ℕ)
    (hf : ∀ j : Fin n, f j < 2 ^ 80)
    (hy_top : y >>> (80 * n) = 0) (hy_hi : y &&& hiMask n 32 = 0)
    (hq_top : q >>> (80 * n) = 0) (hq_hi : q &&& hiMask n 48 = 0)
    (heq : packFin f = y + AspisG36.PackedCore.P * q) :
    ∀ j : Fin n, ((f j : ℕ) : M31) = ((slot y j.val : ℕ) : M31) := by
  intro j
  have hys : ∀ i : Fin n, slot y i.val < 2 ^ 32 := fun i => slot_lt_of_hiMask (by omega) y hy_hi i
  have hqs : ∀ i : Fin n, slot q i.val < 2 ^ 48 := fun i => slot_lt_of_hiMask (by omega) q hq_hi i
  have hrhs_lt : ∀ i : Fin n, slot y i.val + AspisG36.PackedCore.P * slot q i.val < 2 ^ 80 := by
    intro i; have := hys i; have := hqs i
    have hP : AspisG36.PackedCore.P < 2 ^ 31 := by decide
    have hmul : AspisG36.PackedCore.P * slot q i.val < 2 ^ 31 * 2 ^ 48 :=
      Nat.mul_lt_mul_of_lt_of_lt hP this
    omega
  have hrhs_pack : y + AspisG36.PackedCore.P * q =
      packFin (fun i : Fin n => slot y i.val + AspisG36.PackedCore.P * slot q i.val) := by
    have hy' := packFin_slot (n := n) y hy_top
    have hq' := packFin_slot (n := n) q hq_top
    conv_lhs => rw [← hy', ← hq']
    rw [packFin_mul_left, packFin_add]
  rw [hrhs_pack] at heq
  have hslot := packFin_injective hf hrhs_lt heq j
  have hmod := congrArg (fun u : ℕ => ((u : ℕ) : M31)) hslot
  have hP0 : ((AspisG36.PackedCore.P : ℕ) : M31) = 0 := ZMod.natCast_self FieldInstance54.P
  simpa [Nat.cast_add, Nat.cast_mul, hP0] using hmod

private theorem checkMatMulRowN_spec {n m : ℕ} (hn : n < 65536) (hm : m ≤ 2048)
    (cs : List ℕ) (rhs : BTree ℕ) (y q : ℕ)
    (hlen : cs.length = m)
    (hcs : ∀ k : Fin m, cs.getD k.val 0 < 2 ^ 31)
    (hrhs : ∀ k : Fin m, checkSlotBounds32N n (hiMaskFast n 32) (rhs.getD 0 k.val) = true)
    (hy : y >>> (80 * n) = 0 ∧ y &&& hiMask n 32 = 0)
    (hchk : checkMatMulRowN n (hiMaskFast n 48) cs rhs y q = true) :
    ∀ j : Fin n,
      ∑ k : Fin m, ((cs.getD k.val 0 : ℕ) : M31) * ((slot (rhs.getD 0 k.val) j.val : ℕ) : M31) =
        ((slot y j.val : ℕ) : M31) := by
  unfold checkMatMulRowN at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases bounds48N_spec hn hchk.1 with ⟨hqtop, hqhi, _⟩
  have hsum : ∑ k : Fin m, cs.getD k.val 0 * rhs.getD 0 k.val = y + AspisG36.PackedCore.P * q := by
    have hgo := dotListPacked_eq rhs cs 0 0
    unfold dotListPacked at hchk
    rw [hgo, Nat.zero_add] at hchk
    subst hlen
    simpa [Nat.zero_add] using hchk.2
  have hpack : ∑ k : Fin m, cs.getD k.val 0 * rhs.getD 0 k.val =
      packFin (fun j : Fin n => ∑ k : Fin m, cs.getD k.val 0 * slot (rhs.getD 0 k.val) j.val) := by
    calc _ = ∑ k : Fin m, packFin (fun j : Fin n => cs.getD k.val 0 * slot (rhs.getD 0 k.val) j.val) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have htop := (bounds32N_spec hn (hrhs k)).1
          have hps := packFin_slot (n := n) (rhs.getD 0 k.val) htop
          conv_lhs => rw [← hps]
          exact packFin_mul_left _ _
      _ = _ := packFin_sum Finset.univ _
  have hlt : ∀ j : Fin n, ∑ k : Fin m, cs.getD k.val 0 * slot (rhs.getD 0 k.val) j.val < 2 ^ 80 := by
    intro j
    have hterm : ∀ k : Fin m, cs.getD k.val 0 * slot (rhs.getD 0 k.val) j.val < 2 ^ 63 := fun k => by
      have h1 := hcs k
      have h2 := (bounds32N_spec hn (hrhs k)).2.2 j
      calc _ < 2 ^ 31 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 2 ^ 63 := by norm_num
    have hle : ∑ k : Fin m, cs.getD k.val 0 * slot (rhs.getD 0 k.val) j.val ≤ ∑ _k : Fin m, 2 ^ 63 :=
      Finset.sum_le_sum fun k _ => Nat.le_of_lt (hterm k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    calc _ ≤ m * 2 ^ 63 := hle
      _ ≤ 2048 * 2 ^ 63 := Nat.mul_le_mul_right _ hm
      _ < 2 ^ 80 := by norm_num
  intro j
  have hmod := packed_sum_mod_P_general
    (fun j : Fin n => ∑ k : Fin m, cs.getD k.val 0 * slot (rhs.getD 0 k.val) j.val)
    (fun _ => 0) y q hlt hy.1 hy.2 hqtop hqhi (hpack.symm.trans hsum) j
  simpa [Nat.cast_sum, Nat.cast_mul] using hmod

/-! ## 4. Bijection `Fin 744 ≃ Σ ln : Fin 9, Fin (g4dLaneDim ln)` & `D_own * K = B_sem` -/

private theorem g4dIdx_eq :
    g4dS0Idx = g4bS0Idx ∧ g4dS1Idx = g4bS1Idx ∧ g4dS2Idx = g4bS2Idx ∧ g4dS3Idx = g4bS3Idx := by
  decide

private theorem g4dOwnRow_eq (p : ℕ) (hp : p < 112) :
    g4dOwnRow p = (ownRows ⟨(g4bS0Idx ++ g4bS1Idx ++ g4bS2Idx ++ g4bS3Idx).getD p 0 % 112, Nat.mod_lt _ (by decide)⟩).val := by
  have h := allRange_spec g4dOwnRowsOrd_ok p (Nat.zero_le _) hp
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases g4dIdx_eq with ⟨h0, h1, h2, h3⟩
  have hlt112 : (g4dS0Idx ++ g4dS1Idx ++ g4dS2Idx ++ g4dS3Idx).getD p 0 < 112 := by
    have hall : allRange (fun j => (g4dS0Idx ++ g4dS1Idx ++ g4dS2Idx ++ g4dS3Idx).getD j 0 < 112) 0 112 = true := by decide
    exact of_decide_eq_true (allRange_spec hall p (Nat.zero_le _) hp)
  have hlt112' : (g4bS0Idx ++ g4bS1Idx ++ g4bS2Idx ++ g4bS3Idx).getD p 0 < 112 := by
    rwa [← h0, ← h1, ← h2, ← h3]
  unfold g4dOwnRow ownRows
  rw [h.2, g4dOwnTree_eq _ hlt112]
  simp only [h0, h1, h2, h3, Nat.mod_eq_of_lt hlt112']

private theorem g4dSemRow_eq (j : Fin 1080) :
    g4dSemRow j.val = (semanticCell j).2.val ∧ g4dSemLane j.val = (semanticCell j).1.val := by
  unfold g4dSemRow g4dSemLane g4dSemEntry semanticCell
  rw [g4dSemTree_eq j.val j.isLt]
  exact ⟨rfl, rfl⟩

/-- Map `(ln, p)` (`ln < 9`, `p < g4dLaneDim ln`) to its exact column/row index in `Fin 744`. -/
private def blockIdx744 (ln p : ℕ) : ℕ :=
  if p < 46 then 46 * ln + p
  else if p < 68 then
    let u := ([0, 3, 6, 9, 12, 13, 14]).getD ln 0
    414 + 22 * u + (p - 46)
  else if p < 90 then
    let u := ([1, 4, 7, 10]).getD ln 0
    414 + 22 * u + (p - 68)
  else
    let u := ([2, 5, 8, 11]).getD ln 0
    414 + 22 * u + (p - 90)

/-- Inverse of `blockIdx744`: returns `(ln, p)` for `r < 744`. -/
private def invBlockIdx744 (r : ℕ) : ℕ × ℕ :=
  if r < 414 then (r / 46, r % 46)
  else
    let u := (r - 414) / 22
    let q := (r - 414) % 22
    let b := g4dS123Blocks.getD u (0, 1)
    let base := if b.2 == 1 then 46 else if b.2 == 2 then 68 else 90
    (b.1, base + q)

private theorem blockIdx744_bij_check :
    allRange (fun r =>
      let (ln, p) := invBlockIdx744 r
      ln < 9 && p < g4dLaneDim ln && blockIdx744 ln p == r) 0 744 &&
    allRange (fun ln =>
      allRange (fun p =>
        let r := blockIdx744 ln p
        r < 744 && invBlockIdx744 r == (ln, p)) 0 (g4dLaneDim ln)) 0 9 = true := by
  decide

private theorem g4dCol_of_blockIdx744 (ln p : ℕ) (hln : ln < 9) (hp : p < g4dLaneDim ln) :
    let r : Fin 1824 := ⟨blockIdx744 ln p, by
      have h := allRange_spec (allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).2 ln (Nat.zero_le _) hln) p (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega⟩
    (g4dColLane r).val = ln ∧ (g4dColRow r).val = g4dOwnRow p := by
  have hall : allRange (fun ln' =>
      allRange (fun p' =>
        let r := blockIdx744 ln' p'
        let colLn := if r < 414 then r / 46 else (g4dS123Blocks.getD ((r - 414) / 22) (0, 1)).1 % 10
        let colIdx := if r < 414 then g4dS0Idx.getD (r % 46) 0 % 112
          else
            let b := g4dS123Blocks.getD ((r - 414) / 22) (0, 1)
            let lst := if b.2 == 1 then g4dS1Idx else if b.2 == 2 then g4dS2Idx else g4dS3Idx
            lst.getD ((r - 414) % 22) 0 % 112
        colLn == ln' && g4dOwnTree.getD 0 colIdx % 1024 == g4dOwnRow p') 0 (g4dLaneDim ln')) 0 9 = true := by
    decide
  have h := allRange_spec (allRange_spec hall ln (Nat.zero_le _) hln) p (Nat.zero_le _) (by omega)
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have hrlt : blockIdx744 ln p < 744 := by
    have h2 := allRange_spec (allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).2 ln (Nat.zero_le _) hln) p (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
  rcases g4dIdx_eq with ⟨h0, h1, h2, h3⟩
  dsimp only
  unfold g4dColLane g4dColRow ownRows
  by_cases h414 : blockIdx744 ln p < 414
  · simp only [h414, ↓reduceDIte, ↓reduceIte] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← h.2, g4dOwnTree_eq _ (Nat.mod_lt _ (by decide)), h0]
  · simp only [h414, hrlt, ↓reduceDIte, ↓reduceIte] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← h.2, g4dOwnTree_eq _ (Nat.mod_lt _ (by decide))]
    simp only [h1, h2, h3, beq_iff_eq]

/-! ### Block decomposition of `M_wit` (`D_own`, `B_sem`, `C_own`, `Y_sem`) -/

private noncomputable def D_own : Matrix (Fin 744) (Fin 744) M31 :=
  Matrix.of fun i j => M_wit ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private noncomputable def B_sem : Matrix (Fin 744) (Fin 1080) M31 :=
  Matrix.of fun i j => M_wit ⟨i.val, by omega⟩ ⟨744 + j.val, by omega⟩

private noncomputable def C_own : Matrix (Fin 1080) (Fin 744) M31 :=
  Matrix.of fun i j => M_wit ⟨744 + i.val, by omega⟩ ⟨j.val, by omega⟩

private noncomputable def Y_sem : Matrix (Fin 1080) (Fin 1080) M31 :=
  Matrix.of fun i j => M_wit ⟨744 + i.val, by omega⟩ ⟨744 + j.val, by omega⟩

private theorem M_wit_entry_lt414 (i : Fin 414) (j : Fin 1824) :
    M_wit ⟨i.val, by omega⟩ j =
      if i.val / 46 = (g4dColLane j).val then
        ((g4dB0EntryNat (i.val % 46) (g4dColRow j).val : ℕ) : M31)
      else 0 := by
  unfold M_wit g4dSchurPoly
  simp only [Matrix.map_apply, Matrix.of_apply, show i.val < 414 from i.isLt, ↓reduceDIte]
  by_cases hln : i.val / 46 = (g4dColLane j).val
  · rw [if_pos hln, if_pos hln, g4dB0EntryNat_cast ⟨i.val % 46, by omega⟩ (g4dColRow j)]
    by_cases h24 : i.val % 46 < 24
    · rw [dif_pos h24, dif_pos h24]
      unfold evalTwoWit
      simp [MvPolynomial.map_C, limb_qEval56]
    · rw [dif_neg h24, dif_neg h24]
      split_ifs <;> simp [evalTwoWit_linePolyMv]
  · rw [if_neg hln, if_neg hln, map_zero]

private theorem M_wit_entry_414_744 (i : Fin 330) (j : Fin 1824) :
    M_wit ⟨414 + i.val, by omega⟩ j =
      let b := g4dS123Blocks.getD (i.val / 22) (0, 1)
      if b.1 = (g4dColLane j).val ∧ b.2 = invTauNat (g4dColRow j).val % 4 then
        ((lineBasisM31 (g4dInvTau (g4dColRow j).val / 4) (g4dU0 (i.val % 22)) : ℕ) : M31)
      else 0 := by
  unfold M_wit g4dSchurPoly
  have hge : ¬ (414 + i.val < 414) := by omega
  have hlt : 414 + i.val < 744 := by omega
  have hsub : 414 + i.val - 414 = i.val := by omega
  simp only [Matrix.map_apply, Matrix.of_apply, hge, hlt, hsub, ↓reduceDIte]
  split_ifs
  · rw [evalTwoWit_linePolyMv]
    have hdlt : g4dInvTau (g4dColRow j).val < 1024 := (tau_invTauNat (g4dColRow j)).1
    rw [show invTauNat (g4dColRow j).val = g4dInvTau (g4dColRow j).val from rfl]
    exact (lineBasisM31_cast _ _ (by omega)).symm
  · exact map_zero _

private theorem M_wit_entry_ge744 (i : Fin 1080) (j : Fin 1824) :
    M_wit ⟨744 + i.val, by omega⟩ j =
      limb (qEval56 witY0 (qClearedComp56 (g4dColLane j) (g4dColRow j) ⟨i.val / 4, by omega⟩))
        ⟨i.val % 4, by omega⟩ := by
  unfold M_wit g4dSchurPoly
  have hge1 : ¬ (744 + i.val < 414) := by omega
  have hge2 : ¬ (744 + i.val < 744) := by omega
  have hsub : 744 + i.val - 744 = i.val := by omega
  simp only [Matrix.map_apply, Matrix.of_apply, hge1, hge2, hsub, ↓reduceDIte]
  unfold evalTwoWit
  simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C, limb_qEval56]

/-! ### `B0 * B0_inv = 1`, `V1 * V1_inv = 1`, `D_own.det ≠ 0`, and `D_own * K_mat = B_sem` -/

private def g4dB0Mat : Matrix (Fin 46) (Fin 46) M31 :=
  Matrix.of fun i j => ((g4dB0EntryNat i.val (g4dOwnRow j.val) : ℕ) : M31)

private def g4dB0InvMat : Matrix (Fin 46) (Fin 46) M31 :=
  Matrix.of fun i j => ((slot (g4dB0Inv.getD 0 i.val) j.val : ℕ) : M31)

private def g4dV1Mat : Matrix (Fin 22) (Fin 22) M31 :=
  Matrix.of fun q j => ((lineBasisM31 (g4dInvTau (g4dOwnRow (46 + j.val)) / 4) (g4dU0 q.val) : ℕ) : M31)

private def g4dV1InvMat : Matrix (Fin 22) (Fin 22) M31 :=
  Matrix.of fun q j => ((slot (g4dV1Inv.getD 0 q.val) j.val : ℕ) : M31)

private theorem g4dB0_mul_inv : g4dB0Mat * g4dB0InvMat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hotop_all : allRange g4dOTopEvalPred 0 46 = true := by
    have h := g4dOTop_eval_ok; unfold g4dOTop_eval_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hotop := allRange_spec hotop_all i.val (Nat.zero_le _) i.isLt
  unfold g4dOTopEvalPred at hotop; rw [Bool.and_eq_true, beq_iff_eq] at hotop
  have hb0e := allRange_spec g4dB0_eval_ok i.val (Nat.zero_le _) i.isLt
  rw [Bool.and_eq_true, beq_iff_eq] at hb0e
  have hev : ∀ k : Fin 46, (g4dB0Rows.getD [] i.val).getD k.val 0 = g4dB0EntryNat i.val (g4dOwnRow k.val) := fun k => by
    have h1 := beq_iff_eq.mp (allRange_spec hb0e.2 k.val (Nat.zero_le _) k.isLt)
    have h2 := beq_iff_eq.mp (allRange_spec hotop.2 k.val (Nat.zero_le _) (by omega))
    exact h1.trans h2
  have hlen : (g4dB0Rows.getD [] i.val).length = 46 := hb0e.1
  have hbd : ∀ k : Fin 46, (g4dB0Rows.getD [] i.val).getD k.val 0 < 2 ^ 31 := fun k => by
    rw [hev k]; exact (g4dB0EntryNat_lt_P i.val (g4dOwnRow k.val)).trans (by decide)
  have hinv_bd : ∀ k : Fin 46, checkSlotBounds32N 46 (hiMaskFast 46 32) (g4dB0Inv.getD 0 k.val) = true := fun k =>
    (Bool.and_eq_true _ _ |>.mp (allRange_spec g4dB0Inv_ok k.val (Nat.zero_le _) k.isLt)).1
  have hchk := (Bool.and_eq_true _ _ |>.mp (allRange_spec g4dB0Inv_ok i.val (Nat.zero_le _) i.isLt)).2
  have hy_bd : (1 <<< (80 * i.val)) >>> (80 * 46) = 0 ∧ (1 <<< (80 * i.val)) &&& hiMask 46 32 = 0 := by
    have hall : allRange (fun r => checkSlotBounds32N 46 g4dHi32_46 (1 <<< (80 * r))) 0 46 = true := by decide
    have hb := bounds32N_spec (by decide : 46 < 65536) (allRange_spec hall i.val (Nat.zero_le _) i.isLt)
    exact ⟨hb.1, hb.2.1⟩
  have hmul := checkMatMulRowN_spec (by decide) (by decide) (g4dB0Rows.getD [] i.val) g4dB0Inv
    (1 <<< (80 * i.val)) (g4dQB0Inv.getD 0 i.val) hlen hbd hinv_bd hy_bd hchk j
  have hlhs : ∑ k : Fin 46, g4dB0Mat i k * g4dB0InvMat k j =
      ∑ k : Fin 46, ((g4dB0Rows.getD [] i.val).getD k.val 0 : M31) * ((slot (g4dB0Inv.getD 0 k.val) j.val : ℕ) : M31) := by
    refine Finset.sum_congr rfl fun k _ => by rw [hev k]; rfl
  rw [hlhs, hmul]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, slot_shiftLeft_self, show (1 &&& SLOT_MASK) = 1 from by decide, Nat.cast_one]
  · rw [ite_eq_right hij]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : j.val < i.val
    · rw [slot_shiftLeft_lt 1 i.val j.val hlt]; simp
    · have hgt : i.val < j.val := by omega
      have hslot0 : slot (1 <<< (80 * i.val)) j.val = 0 := by
        rw [slot_eq_div_mod, Nat.shiftLeft_eq, one_mul]
        have hltp : 2 ^ (80 * i.val) < 2 ^ (80 * j.val) := Nat.pow_lt_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt hltp]; rfl
      rw [hslot0]; simp

private theorem g4dV1_mul_inv : g4dV1Mat * g4dV1InvMat = 1 := by
  ext q j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hv1e := allRange_spec g4dV1_eval_ok q.val (Nat.zero_le _) q.isLt
  rw [Bool.and_eq_true, beq_iff_eq] at hv1e
  have hev : ∀ k : Fin 22, (g4dV1Rows.getD [] q.val).getD k.val 0 =
      lineBasisM31 (g4dInvTau (g4dOwnRow (46 + k.val)) / 4) (g4dU0 q.val) := fun k =>
    beq_iff_eq.mp (allRange_spec hv1e.2 k.val (Nat.zero_le _) k.isLt)
  have hlen : (g4dV1Rows.getD [] q.val).length = 22 := hv1e.1
  have hbd : ∀ k : Fin 22, (g4dV1Rows.getD [] q.val).getD k.val 0 < 2 ^ 31 := fun k => by
    rw [hev k]; exact (lineBasisM31_lt_P _ _).trans (by decide)
  have hinv_bd : ∀ k : Fin 22, checkSlotBounds32N 22 (hiMaskFast 22 32) (g4dV1Inv.getD 0 k.val) = true := fun k =>
    (Bool.and_eq_true _ _ |>.mp (allRange_spec g4dV1Inv_ok k.val (Nat.zero_le _) k.isLt)).1
  have hchk := (Bool.and_eq_true _ _ |>.mp (allRange_spec g4dV1Inv_ok q.val (Nat.zero_le _) q.isLt)).2
  have hy_bd : (1 <<< (80 * q.val)) >>> (80 * 22) = 0 ∧ (1 <<< (80 * q.val)) &&& hiMask 22 32 = 0 := by
    have hall : allRange (fun r => checkSlotBounds32N 22 g4dHi32_22 (1 <<< (80 * r))) 0 22 = true := by decide
    have hb := bounds32N_spec (by decide : 22 < 65536) (allRange_spec hall q.val (Nat.zero_le _) q.isLt)
    exact ⟨hb.1, hb.2.1⟩
  have hmul := checkMatMulRowN_spec (by decide) (by decide) (g4dV1Rows.getD [] q.val) g4dV1Inv
    (1 <<< (80 * q.val)) (g4dQV1Inv.getD 0 q.val) hlen hbd hinv_bd hy_bd hchk j
  have hlhs : ∑ k : Fin 22, g4dV1Mat q k * g4dV1InvMat k j =
      ∑ k : Fin 22, ((g4dV1Rows.getD [] q.val).getD k.val 0 : M31) * ((slot (g4dV1Inv.getD 0 k.val) j.val : ℕ) : M31) := by
    refine Finset.sum_congr rfl fun k _ => by rw [hev k]; rfl
  rw [hlhs, hmul]
  by_cases hqj : q = j
  · subst hqj; rw [ite_eq_left rfl, slot_shiftLeft_self, show (1 &&& SLOT_MASK) = 1 from by decide, Nat.cast_one]
  · rw [ite_eq_right hqj]
    have hne : q.val ≠ j.val := fun h => hqj (Fin.ext h)
    by_cases hlt : j.val < q.val
    · rw [slot_shiftLeft_lt 1 q.val j.val hlt]; simp
    · have hgt : q.val < j.val := by omega
      have hslot0 : slot (1 <<< (80 * q.val)) j.val = 0 := by
        rw [slot_eq_div_mod, Nat.shiftLeft_eq, one_mul]
        rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]; rfl
      rw [hslot0]; simp

private theorem D_own_entry_lt414 (i : Fin 414) (j : Fin 744) :
    D_own ⟨i.val, by omega⟩ j =
      if i.val / 46 = (invBlockIdx744 j.val).1 then
        ((g4dB0EntryNat (i.val % 46) (g4dOwnRow (invBlockIdx744 j.val).2) : ℕ) : M31)
      else 0 := by
  unfold D_own; simp only [Matrix.of_apply]
  have hbij := allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).1 j.val (Nat.zero_le _) j.isLt
  dsimp only at hbij
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hbij
  have hcol := g4dCol_of_blockIdx744 (invBlockIdx744 j.val).1 (invBlockIdx744 j.val).2 hbij.1.1 hbij.1.2
  have hj_eq : (⟨blockIdx744 (invBlockIdx744 j.val).1 (invBlockIdx744 j.val).2, by omega⟩ : Fin 1824) = ⟨j.val, by omega⟩ :=
    Fin.ext hbij.2
  rw [hj_eq] at hcol
  rw [M_wit_entry_lt414 i ⟨j.val, by omega⟩, hcol.1, hcol.2]

private theorem g4dLaneDim_le_112 (ln : ℕ) : g4dLaneDim ln ≤ 112 := by
  by_cases h : ln < 9
  · interval_cases ln <;> decide
  · unfold g4dLaneDim
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp

private theorem g4dOwnRow_lt_1024 (k : ℕ) (hk : k < 112) : g4dOwnRow k < 1024 := by
  have hall : allRange (fun i => g4dOwnRow i < 1024) 0 112 = true := by decide
  exact of_decide_eq_true (allRange_spec hall k (Nat.zero_le _) hk)

private theorem g4dLaneDim_cases (ln : ℕ) (hln : ln < 9) :
    (ln ≤ 3 ∧ g4dLaneDim ln = 112) ∨ (4 ≤ ln ∧ ln ≤ 6 ∧ g4dLaneDim ln = 68) ∨ (7 ≤ ln ∧ g4dLaneDim ln = 46) := by
  interval_cases ln <;> decide

private theorem g4dS123Blocks_snd (u : ℕ) (hu : u < 15) :
    (g4dS123Blocks.getD u (0, 1)).2 = 1 ∨ (g4dS123Blocks.getD u (0, 1)).2 = 2 ∨ (g4dS123Blocks.getD u (0, 1)).2 = 3 := by
  interval_cases u <;> decide

private theorem D_own_entry_ge414 (i : Fin 330) (j : Fin 744) :
    D_own ⟨414 + i.val, by omega⟩ j =
      if h2 : 414 ≤ j.val ∧ i.val / 22 = (j.val - 414) / 22 then
        g4dV1Mat ⟨i.val % 22, by omega⟩ ⟨(j.val - 414) % 22, by omega⟩
      else 0 := by
  unfold D_own; simp only [Matrix.of_apply]
  have hbij := allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).1 j.val (Nat.zero_le _) j.isLt
  dsimp only at hbij
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hbij
  set lnJ := (invBlockIdx744 j.val).1
  set pJ := (invBlockIdx744 j.val).2
  have hcol := g4dCol_of_blockIdx744 lnJ pJ hbij.1.1 hbij.1.2
  have hj_eq : (⟨blockIdx744 lnJ pJ, by omega⟩ : Fin 1824) = ⟨j.val, by omega⟩ := Fin.ext hbij.2
  rw [hj_eq] at hcol
  rw [M_wit_entry_414_744 i ⟨j.val, by omega⟩]
  dsimp only
  have hown_ch : ∀ p : ℕ, p < 112 → g4dInvTau (g4dOwnRow p) % 4 =
      if p < 46 then 0 else if p < 68 then 1 else if p < 90 then 2 else 3 := fun p hp => by
    have hall : allRange (fun k => g4dInvTau (g4dOwnRow k) % 4 ==
        (if k < 46 then 0 else if k < 68 then 1 else if k < 90 then 2 else 3)) 0 112 = true := by decide
    simpa [beq_iff_eq] using allRange_spec hall p (Nat.zero_le _) hp
  have hd123 : ∀ q : Fin 22,
      g4dInvTau (g4dOwnRow (46 + q.val)) / 4 = g4dInvTau (g4dOwnRow (68 + q.val)) / 4 ∧
      g4dInvTau (g4dOwnRow (46 + q.val)) / 4 = g4dInvTau (g4dOwnRow (90 + q.val)) / 4 := fun q => by
    have h := allRange_spec g4dD1EqD2D3_ok q.val (Nat.zero_le _) q.isLt
    simpa [Bool.and_eq_true, beq_iff_eq] using h
  by_cases hj2 : 414 ≤ j.val ∧ i.val / 22 = (j.val - 414) / 22
  · rw [dif_pos hj2]
    have hnot414 : ¬ (j.val < 414) := by omega
    have hinvj : invBlockIdx744 j.val =
        let b := g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)
        (b.1, (if b.2 == 1 then 46 else if b.2 == 2 then 68 else 90) + (j.val - 414) % 22) := by
      simp [invBlockIdx744, hnot414]
    have hlnj : lnJ = (g4dS123Blocks.getD (i.val / 22) (0, 1)).1 := by simp [lnJ, hinvj, hj2.2]
    have hb_s : (g4dS123Blocks.getD (i.val / 22) (0, 1)).2 ∈ ({1, 2, 3} : Finset ℕ) := by
      have hu : i.val / 22 < 15 := by omega
      set u := i.val / 22; interval_cases u <;> decide
    have hpj : pJ = (if (g4dS123Blocks.getD (i.val / 22) (0, 1)).2 == 1 then 46
        else if (g4dS123Blocks.getD (i.val / 22) (0, 1)).2 == 2 then 68 else 90) + (j.val - 414) % 22 := by
      simp [pJ, hinvj, hj2.2]
    have hsj : invTauNat (g4dColRow ⟨j.val, by omega⟩).val % 4 =
        (g4dS123Blocks.getD (i.val / 22) (0, 1)).2 := by
      rw [show invTauNat _ = g4dInvTau _ from rfl, hcol.2,
        hown_ch pJ (lt_of_lt_of_le hbij.1.2 (g4dLaneDim_le_112 lnJ))]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_s
      rcases hb_s with hs | hs | hs <;> rw [hpj, hs] <;> simp only [beq_iff_eq] <;> split_ifs <;> omega
    rw [if_pos ⟨by rw [hcol.1, hlnj], hsj.symm⟩]
    unfold g4dV1Mat; simp only [Matrix.of_apply]; rw [hcol.2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_s
    rcases hb_s with hs | hs | hs
    · simp only [hpj, hs, beq_self_eq_true, ↓reduceIte]
    · simp only [hpj, hs, show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [← (hd123 ⟨(j.val - 414) % 22, by omega⟩).1]
    · simp only [hpj, hs, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [← (hd123 ⟨(j.val - 414) % 22, by omega⟩).2]
  · rw [dif_neg hj2, if_neg]
    rintro ⟨hln_eq, hs_eq⟩; apply hj2
    by_cases hj414 : j.val < 414
    · have hpj : pJ = j.val % 46 := by simp [pJ, invBlockIdx744, hj414]
      have hs0 : invTauNat (g4dColRow ⟨j.val, by omega⟩).val % 4 = 0 := by
        rw [show invTauNat _ = g4dInvTau _ from rfl, hcol.2, hown_ch pJ (by omega)]
        simp [hpj, show j.val % 46 < 46 by omega]
      rw [hs0] at hs_eq
      have hu : i.val / 22 < 15 := by omega
      set u := i.val / 22; interval_cases u <;> simp [g4dS123Blocks] at hs_eq
    · refine ⟨by omega, ?_⟩
      have hinvj : invBlockIdx744 j.val =
          let b := g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)
          (b.1, (if b.2 == 1 then 46 else if b.2 == 2 then 68 else 90) + (j.val - 414) % 22) := by
        simp [invBlockIdx744, hj414]
      have hlnj : lnJ = (g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)).1 := by simp [lnJ, hinvj]
      have hpj : pJ = (if (g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)).2 == 1 then 46
          else if (g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)).2 == 2 then 68 else 90) + (j.val - 414) % 22 := by
        simp [pJ, hinvj]
      have hjb_s : (g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)).2 ∈ ({1, 2, 3} : Finset ℕ) := by
        have hu : (j.val - 414) / 22 < 15 := by omega
        set u := (j.val - 414) / 22; interval_cases u <;> decide
      have hsj : invTauNat (g4dColRow ⟨j.val, by omega⟩).val % 4 =
          (g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)).2 := by
        rw [show invTauNat _ = g4dInvTau _ from rfl, hcol.2,
          hown_ch pJ (lt_of_lt_of_le hbij.1.2 (g4dLaneDim_le_112 lnJ))]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjb_s
        rcases hjb_s with hs | hs | hs <;> rw [hpj, hs] <;> simp only [beq_iff_eq] <;> split_ifs <;> omega
      rw [hcol.1, hlnj] at hln_eq; rw [hsj] at hs_eq
      have hpair : g4dS123Blocks.getD (i.val / 22) (0, 1) = g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1) :=
        Prod.ext hln_eq hs_eq
      have hinj : allRange (fun u1 => allRange (fun u2 =>
          (g4dS123Blocks.getD u1 (0, 1) == g4dS123Blocks.getD u2 (0, 1)) → u1 == u2) 0 15) 0 15 = true := by decide
      have h1 := allRange_spec (allRange_spec hinj (i.val / 22) (Nat.zero_le _) (by omega))
        ((j.val - 414) / 22) (Nat.zero_le _) (by omega)
      rw [hpair] at h1
      simpa [beq_iff_eq] using h1

private theorem D_own_det_ne_zero : D_own.det ≠ 0 := by
  let e744 : _root_.Equiv (Fin 744) (Fin 414 ⊕ Fin 330) :=
    (finSumFinEquiv (m := 414) (n := 330)).symm
  have hdet_eq : D_own.det = (D_own.submatrix e744.symm e744.symm).det :=
    (Matrix.det_submatrix_equiv_self e744.symm D_own).symm
  rw [hdet_eq]
  let TL : Matrix (Fin 414) (Fin 414) M31 := Matrix.of fun i j => D_own ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let TR : Matrix (Fin 414) (Fin 330) M31 := Matrix.of fun i j => D_own ⟨i.val, by omega⟩ ⟨414 + j.val, by omega⟩
  let BR : Matrix (Fin 330) (Fin 330) M31 := Matrix.of fun i j => D_own ⟨414 + i.val, by omega⟩ ⟨414 + j.val, by omega⟩
  have hblk : D_own.submatrix e744.symm e744.symm = Matrix.fromBlocks TL TR 0 BR := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [e744, TL, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
          Equiv.symm_symm, finSumFinEquiv_apply_left]; rfl
      | inr j =>
        simp only [e744, TR, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
          Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]; rfl
    | inr i =>
      cases j with
      | inl j =>
        simp only [e744, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        have h := D_own_entry_ge414 i ⟨j.val, by omega⟩
        simp only [show ¬ (414 ≤ j.val) by omega, false_and, ↓reduceDIte] at h
        exact h
      | inr j =>
        simp only [e744, BR, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Equiv.symm_symm, finSumFinEquiv_apply_right]; rfl
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  have hTL_ne : TL.det ≠ 0 := by
    let TLinv : Matrix (Fin 414) (Fin 414) M31 := Matrix.of fun i j =>
      if i.val / 46 = j.val / 46 then g4dB0InvMat ⟨i.val % 46, by omega⟩ ⟨j.val % 46, by omega⟩ else 0
    have hmul : TL * TLinv = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsub : ∑ k : Fin 414, TL i k * TLinv k j =
          ∑ r : Fin 46, g4dB0Mat ⟨i.val % 46, by omega⟩ r *
            (if i.val / 46 = j.val / 46 then g4dB0InvMat r ⟨j.val % 46, by omega⟩ else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun r : Fin 46 => (⟨46 * (i.val / 46) + r.val, by omega⟩ : Fin 414)))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr := r.isLt
          have h1 := D_own_entry_lt414 i ⟨46 * (i.val / 46) + r.val, by omega⟩
          have hinv : invBlockIdx744 (46 * (i.val / 46) + r.val) = (i.val / 46, r.val) := by
            unfold invBlockIdx744
            rw [ite_eq_left (by omega)]
            exact Prod.ext (by omega) (by omega)
          rw [hinv] at h1
          simp only [TL, TLinv, Matrix.of_apply, h1, ↓reduceIte, g4dB0Mat]
          have hdiv : (46 * (i.val / 46) + r.val) / 46 = i.val / 46 := by omega
          have hmod : (⟨(46 * (i.val / 46) + r.val) % 46, by omega⟩ : Fin 46) = r := Fin.ext (by dsimp; omega)
          rw [hdiv, hmod]
        · intro k _ hk
          have h1 := D_own_entry_lt414 i ⟨k.val, by omega⟩
          have hinv : (invBlockIdx744 k.val).1 = k.val / 46 := by simp [invBlockIdx744, k.isLt]
          have hne : i.val / 46 ≠ k.val / 46 := fun h => hk (Finset.mem_image.mpr
            ⟨⟨k.val % 46, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          simp only [TL, Matrix.of_apply, h1, hinv, hne, ↓reduceIte, zero_mul]
      rw [hsub]
      by_cases hdiv : i.val / 46 = j.val / 46
      · simp only [hdiv, ↓reduceIte]
        have hent := congrFun (congrFun g4dB0_mul_inv ⟨i.val % 46, by omega⟩) ⟨j.val % 46, by omega⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at hent; rw [hent]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val % 46, by omega⟩ : Fin 46) ≠ ⟨j.val % 46, by omega⟩ := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hij, hne]
      · simp [hdiv, show i ≠ j from fun h => hdiv (by subst h; rfl)]
    intro h0; have h1 := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
  have hBR_ne : BR.det ≠ 0 := by
    let BRinv : Matrix (Fin 330) (Fin 330) M31 := Matrix.of fun i j =>
      if i.val / 22 = j.val / 22 then g4dV1InvMat ⟨i.val % 22, by omega⟩ ⟨j.val % 22, by omega⟩ else 0
    have hmul : BR * BRinv = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsub : ∑ k : Fin 330, BR i k * BRinv k j =
          ∑ r : Fin 22, g4dV1Mat ⟨i.val % 22, by omega⟩ r *
            (if i.val / 22 = j.val / 22 then g4dV1InvMat r ⟨j.val % 22, by omega⟩ else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun r : Fin 22 => (⟨22 * (i.val / 22) + r.val, by omega⟩ : Fin 330)))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr := r.isLt
          have h1 := D_own_entry_ge414 i ⟨414 + (22 * (i.val / 22) + r.val), by omega⟩
          have hcond : 414 ≤ 414 + (22 * (i.val / 22) + r.val) ∧ i.val / 22 = (414 + (22 * (i.val / 22) + r.val) - 414) / 22 :=
            ⟨by omega, by omega⟩
          rw [dite_eq_left hcond] at h1
          have hdiv : (22 * (i.val / 22) + r.val) / 22 = i.val / 22 := by omega
          have hmod1 : (⟨(414 + (22 * (i.val / 22) + r.val) - 414) % 22, by omega⟩ : Fin 22) = r := Fin.ext (by dsimp; omega)
          have hmod2 : (⟨(22 * (i.val / 22) + r.val) % 22, by omega⟩ : Fin 22) = r := Fin.ext (by dsimp; omega)
          simp only [BR, BRinv, Matrix.of_apply, h1, hdiv, hmod1, hmod2]
        · intro k _ hk
          have h1 := D_own_entry_ge414 i ⟨414 + k.val, by omega⟩
          have hne : ¬ (414 ≤ 414 + k.val ∧ i.val / 22 = (414 + k.val - 414) / 22) := fun ⟨_, h⟩ =>
            hk (Finset.mem_image.mpr ⟨⟨k.val % 22, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          simp only [BR, Matrix.of_apply, h1, hne, ↓reduceDIte, zero_mul]
      rw [hsub]
      by_cases hdiv : i.val / 22 = j.val / 22
      · simp only [hdiv, ↓reduceIte]
        have hent := congrFun (congrFun g4dV1_mul_inv ⟨i.val % 22, by omega⟩) ⟨j.val % 22, by omega⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at hent; rw [hent]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val % 22, by omega⟩ : Fin 22) ≠ ⟨j.val % 22, by omega⟩ := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hij, hne]
      · simp [hdiv, show i ≠ j from fun h => hdiv (by subst h; rfl)]
    intro h0; have h1 := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_ne_zero hTL_ne hBR_ne

private def K_mat : Matrix (Fin 744) (Fin 1080) M31 :=
  Matrix.of fun r j =>
    let (ln, p) := invBlockIdx744 r.val
    if g4dSemLane j.val = ln then
      ((slot (g4dK_480.getD 0 p) (g4dSemTo480Tree.getD 0 j.val) : ℕ) : M31)
    else 0

private theorem g4dK_480_off_channel_zero (s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 3)
    (q : Fin 22) (j480 : Fin 480) (hne : g4dInvTau (g4dRow480 j480.val) % 4 ≠ s) :
    slot (g4dK_480.getD 0 (46 + 22 * (s - 1) + q.val)) j480.val = 0 := by
  have hstep : ∀ (kTree : BTree ℕ) (nmask : ℕ),
      nmask = selectMaskFast 480 (fun j => g4dInvTau (g4dRow480 j) % 4 != s) →
      kTree.getD 0 q.val = g4dK_480.getD 0 (46 + 22 * (s - 1) + q.val) →
      kTree.getD 0 q.val &&& nmask = 0 →
      slot (g4dK_480.getD 0 (46 + 22 * (s - 1) + q.val)) j480.val = 0 := by
    intro kTree nmask hm hk hz
    rw [← hk]
    have h0 := congrArg (fun x => slot x j480.val) hz
    rw [hm, selectMaskFast_eq (by decide), slot_land_selectMask] at h0
    have htrue : (g4dInvTau (g4dRow480 j480.val) % 4 != s) = true := by simp [bne_iff_ne, hne]
    simpa [htrue, slot] using h0
  rcases hs with rfl | rfl | rfl
  · have h := allRange_spec g4dVK1_480_ok q.val (Nat.zero_le _) q.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hstep g4dK1_480 g4dS1NotMask480 (by simpa [beq_iff_eq] using g4dS1NotMask480_ok) h.1.1 h.1.2
  · have h := allRange_spec g4dVK2_480_ok q.val (Nat.zero_le _) q.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hstep g4dK2_480 g4dS2NotMask480 (by simpa [beq_iff_eq] using g4dS2NotMask480_ok) h.1.1 h.1.2
  · have h := allRange_spec g4dVK3_480_ok q.val (Nat.zero_le _) q.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hstep g4dK3_480 g4dS3NotMask480 (by simpa [beq_iff_eq] using g4dS3NotMask480_ok) h.1.1 h.1.2

private theorem D_own_mul_K_eq_B_sem : D_own * K_mat = B_sem := by
  ext i j
  rw [Matrix.mul_apply]
  have hj480_spec := allRange_spec g4dSemTo480_ok j.val (Nat.zero_le _) j.isLt
  dsimp only at hj480_spec
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj480_spec
  set j480 : Fin 480 := ⟨g4dSemTo480Tree.getD 0 j.val, hj480_spec.1⟩
  have hjrow : g4dRow480 j480.val = (g4dColRow ⟨744 + j.val, by omega⟩).val := by
    rw [hj480_spec.2]; unfold g4dColRow; simp [show ¬ (744 + j.val < 414) by omega, show ¬ (744 + j.val < 744) by omega]
    exact (g4dSemRow_eq j).1
  have hjln : g4dSemLane j.val = (g4dColLane ⟨744 + j.val, by omega⟩).val := by
    unfold g4dColLane; simp [show ¬ (744 + j.val < 414) by omega, show ¬ (744 + j.val < 744) by omega]
    exact (g4dSemRow_eq j).2
  have hj_active : g4dSemLane j.val < 9 ∧
      (g4dInvTau (g4dRow480 j480.val) % 4 = 0 ∨
       (g4dSemLane j.val ≤ 6 ∧ g4dInvTau (g4dRow480 j480.val) % 4 = 1) ∨
       (g4dSemLane j.val ≤ 3 ∧ (g4dInvTau (g4dRow480 j480.val) % 4 = 2 ∨ g4dInvTau (g4dRow480 j480.val) % 4 = 3))) := by
    have hall : allRange (fun c =>
        let ln := g4dSemLane c; let s := g4dInvTau (g4dSemRow c) % 4
        ln < 9 && (s == 0 || (ln ≤ 6 && s == 1) || (ln ≤ 3 && (s == 2 || s == 3)))) 0 1080 = true := by decide
    have h := allRange_spec hall j.val (Nat.zero_le _) j.isLt
    dsimp only at h; rw [hj480_spec.2]
    simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc] using h
  by_cases hi1 : i.val < 414
  · unfold B_sem; simp only [Matrix.of_apply]
    rw [M_wit_entry_lt414 ⟨i.val, hi1⟩ ⟨744 + j.val, by omega⟩, ← hjln, ← hjrow]
    by_cases hln : i.val / 46 = g4dSemLane j.val
    · rw [ite_eq_left hln]
      set ln := i.val / 46
      have hln9 : ln < 9 := by omega
      -- Sum over k : Fin 744 reduces to p < g4dLaneDim ln via blockIdx744 ln p, and p >= g4dLaneDim ln has K_480 = 0!
      have hsub : ∑ k : Fin 744, D_own i k * K_mat k j =
          ∑ p : Fin 112, ((g4dB0EntryNat (i.val % 46) (g4dOwnRow p.val) : ℕ) : M31) *
            ((slot (g4dK_480.getD 0 p.val) j480.val : ℕ) : M31) := by
        let d := g4dLaneDim ln
        have hd_le : d ≤ 112 := g4dLaneDim_le_112 ln
        have hstep1 : ∑ k : Fin 744, D_own i k * K_mat k j =
            ∑ p : Fin d, ((g4dB0EntryNat (i.val % 46) (g4dOwnRow p.val) : ℕ) : M31) *
              ((slot (g4dK_480.getD 0 p.val) j480.val : ℕ) : M31) := by
          have hb_ok := allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).2 ln (Nat.zero_le _) hln9
          let emb : Fin d → Fin 744 := fun p => ⟨blockIdx744 ln p.val, by
            have h := allRange_spec hb_ok p.val (Nat.zero_le _) (by have := p.isLt; dsimp [d] at this; omega)
            exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1⟩
          have hemb_inj : Function.Injective emb := by
            intro p₁ p₂ h
            have h1 := (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p₁.val (Nat.zero_le _) (by have := p₁.isLt; dsimp [d] at this; omega))).2
            have h2 := (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p₂.val (Nat.zero_le _) (by have := p₂.isLt; dsimp [d] at this; omega))).2
            rw [beq_iff_eq] at h1 h2
            have hv : (emb p₁).val = (emb p₂).val := congrArg Fin.val h
            have hpair : (ln, p₁.val) = (ln, p₂.val) := by rw [← h1, ← h2]; exact congrArg invBlockIdx744 hv
            exact Fin.ext (congrArg Prod.snd hpair)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
          · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun p _ => ?_
            have h2 := (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p.val (Nat.zero_le _) (by have := p.isLt; dsimp [d] at this; omega))).2
            rw [beq_iff_eq] at h2
            have hD := D_own_entry_lt414 ⟨i.val, hi1⟩ (emb p)
            simp only [emb, h2] at hD
            rw [show (⟨i.val, by omega⟩ : Fin 744) = i from rfl] at hD
            rw [hD, ite_eq_left rfl]
            unfold K_mat; simp only [Matrix.of_apply, emb, h2, ← hln, ↓reduceIte]; rfl
          · intro k _ hk
            have hD := D_own_entry_lt414 ⟨i.val, hi1⟩ k
            rw [show (⟨i.val, by omega⟩ : Fin 744) = i from rfl] at hD
            rw [hD]
            by_cases hln_k : ln = (invBlockIdx744 k.val).1
            · exfalso; apply hk
              have hbij := allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).1 k.val (Nat.zero_le _) k.isLt
              dsimp only at hbij; rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hbij
              refine Finset.mem_image.mpr ⟨⟨(invBlockIdx744 k.val).2, by
                change (invBlockIdx744 k.val).2 < g4dLaneDim ln
                rw [hln_k]; exact hbij.1.2⟩, Finset.mem_univ _, ?_⟩
              apply Fin.ext; dsimp [emb]; rw [hln_k]; exact hbij.2
            · change (if ln = (invBlockIdx744 k.val).1 then _ else 0) * K_mat k j = 0
              rw [ite_eq_right hln_k, zero_mul]
        rw [hstep1]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Fin d => (⟨p.val, by omega⟩ : Fin 112)))]
        · exact Finset.sum_image (f := fun p : Fin 112 =>
            ((g4dB0EntryNat (i.val % 46) (g4dOwnRow p.val) : ℕ) : M31) *
              ((slot (g4dK_480.getD 0 p.val) j480.val : ℕ) : M31))
            (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
        · intro p _ hp
          have hge : d ≤ p.val := by
            by_contra hlt; apply hp
            exact Finset.mem_image.mpr ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩
          have hk0 : slot (g4dK_480.getD 0 p.val) j480.val = 0 := by
            have hcases := g4dLaneDim_cases ln hln9
            by_cases hp68 : p.val < 68
            · have hp46 : 46 ≤ p.val := by rcases hcases with ⟨_, hd⟩ | ⟨_, _, hd⟩ | ⟨_, hd⟩ <;> omega
              have hln7 : 7 ≤ g4dSemLane j.val := by rcases hcases with ⟨_, hd⟩ | ⟨_, _, hd⟩ | ⟨_, hd⟩ <;> omega
              have hne1 : g4dInvTau (g4dRow480 j480.val) % 4 ≠ 1 := by rcases hj_active.2 with h | h | h <;> omega
              simpa [show 46 + 22 * (1 - 1) + (p.val - 46) = p.val by omega] using
                g4dK_480_off_channel_zero 1 (Or.inl rfl) ⟨p.val - 46, by omega⟩ j480 hne1
            · by_cases hp90 : p.val < 90
              · have hln4 : 4 ≤ g4dSemLane j.val := by rcases hcases with ⟨_, hd⟩ | ⟨_, _, hd⟩ | ⟨_, hd⟩ <;> omega
                have hne2 : g4dInvTau (g4dRow480 j480.val) % 4 ≠ 2 := by rcases hj_active.2 with h | h | h <;> omega
                simpa [show 46 + 22 * (2 - 1) + (p.val - 68) = p.val by omega] using
                  g4dK_480_off_channel_zero 2 (Or.inr (Or.inl rfl)) ⟨p.val - 68, by omega⟩ j480 hne2
              · have hln4 : 4 ≤ g4dSemLane j.val := by rcases hcases with ⟨_, hd⟩ | ⟨_, _, hd⟩ | ⟨_, hd⟩ <;> omega
                have hne3 : g4dInvTau (g4dRow480 j480.val) % 4 ≠ 3 := by rcases hj_active.2 with h | h | h <;> omega
                simpa [show 46 + 22 * (3 - 1) + (p.val - 90) = p.val by omega] using
                  g4dK_480_off_channel_zero 3 (Or.inr (Or.inr rfl)) ⟨p.val - 90, by omega⟩ j480 hne3
          rw [hk0]; simp
      rw [hsub]
      -- Now use g4dOK_480_ok and g4dOTop_eval_ok and g4dB0_480_eval_ok!
      set rI : Fin 46 := ⟨i.val % 46, by omega⟩
      have hotop_all : allRange g4dOTopEvalPred 0 46 = true := by
        have h := g4dOTop_eval_ok; unfold g4dOTop_eval_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
      have hotop := allRange_spec hotop_all rI.val (Nat.zero_le _) rI.isLt
      unfold g4dOTopEvalPred at hotop; rw [Bool.and_eq_true, beq_iff_eq] at hotop
      have hb0_all : allRange g4dB0_480EvalPred 0 46 = true := by
        have h := g4dB0_480_eval_ok; unfold g4dB0_480_eval_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
      have hb0 := allRange_spec hb0_all rI.val (Nat.zero_le _) rI.isLt
      unfold g4dB0_480EvalPred at hb0; rw [Bool.and_eq_true, beq_iff_eq] at hb0
      have hok_all : allRange g4dOK_480Pred 0 46 = true := by
        have h := g4dOK_480_ok; unfold g4dOK_480_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
      have hok := allRange_spec hok_all rI.val (Nat.zero_le _) rI.isLt
      have hcs_lt : ∀ p : Fin 112, (g4dOTopRows.getD [] rI.val).getD p.val 0 < 2 ^ 31 := fun p => by
        have hp := beq_iff_eq.mp (allRange_spec hotop.2 p.val (Nat.zero_le _) p.isLt)
        rw [hp]; exact (g4dB0EntryNat_lt_P rI.val (g4dOwnRow p.val)).trans (by decide)
      have hb0_bd := bounds32N_spec (by decide : 480 < 65536) hb0.1
      have hmul := checkMatMulRowN_spec (by decide) (by decide) (g4dOTopRows.getD [] rI.val) g4dK_480
        (g4dB0_480.getD 0 rI.val) (g4dQOK.getD 0 rI.val) hotop.1 hcs_lt
        (fun p => allRange_spec g4dK_480_bounds_ok p.val (Nat.zero_le _) p.isLt)
        ⟨hb0_bd.1, hb0_bd.2.1⟩ hok j480
      have hsum_eq : ∑ p : Fin 112, ((g4dB0EntryNat rI.val (g4dOwnRow p.val) : ℕ) : M31) * ((slot (g4dK_480.getD 0 p.val) j480.val : ℕ) : M31) =
          ∑ p : Fin 112, (((g4dOTopRows.getD [] rI.val).getD p.val 0 : ℕ) : M31) * ((slot (g4dK_480.getD 0 p.val) j480.val : ℕ) : M31) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hp := allRange_spec hotop.2 p.val (Nat.zero_le _) p.isLt
        rw [beq_iff_eq] at hp; rw [hp]
      rw [hsum_eq, hmul, hb0.2]
      have hslot := slot_packRange_zero (by decide : 480 ≤ 2 ^ 15) (fun c => g4dB0EntryNat rI.val (g4dRow480 c))
        (fun c => (g4dB0EntryNat_lt_P rI.val (g4dRow480 c.val)).trans (by decide)) j480
      rw [hslot]
    · rw [if_neg hln]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hD := D_own_entry_lt414 ⟨i.val, hi1⟩ k
      rw [show (⟨i.val, by omega⟩ : Fin 744) = i from rfl] at hD
      rw [hD]; unfold K_mat; simp only [Matrix.of_apply]
      by_cases h1 : i.val / 46 = (invBlockIdx744 k.val).1
      · rw [if_pos h1, if_neg (by omega), mul_zero]
      · rw [if_neg h1, zero_mul]
  · -- Case 414 ≤ i < 744: V1 * K_s = V_s
    unfold B_sem; simp only [Matrix.of_apply]
    have hi_sub : (⟨i.val, by omega⟩ : Fin 1824) = ⟨414 + (i.val - 414), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_sub, M_wit_entry_414_744 ⟨i.val - 414, by omega⟩ ⟨744 + j.val, by omega⟩]
    dsimp only; rw [← hjln, show invTauNat _ = g4dInvTau _ from rfl, ← hjrow]
    set u := (i.val - 414) / 22
    set q : Fin 22 := ⟨(i.val - 414) % 22, by omega⟩
    set b := g4dS123Blocks.getD u (0, 1)
    have hsub : ∑ k : Fin 744, D_own i k * K_mat k j =
        ∑ t : Fin 22, g4dV1Mat q t * K_mat ⟨414 + 22 * u + t.val, by omega⟩ j := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun t : Fin 22 => (⟨414 + 22 * u + t.val, by omega⟩ : Fin 744)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        refine Finset.sum_congr rfl fun t _ => ?_
        have ht := t.isLt
        have hD := D_own_entry_ge414 ⟨i.val - 414, by omega⟩ ⟨414 + 22 * u + t.val, by omega⟩
        rw [show (⟨414 + (i.val - 414), by omega⟩ : Fin 744) = i from Fin.ext (by dsimp; omega)] at hD
        have hcond : 414 ≤ (⟨414 + 22 * u + t.val, by omega⟩ : Fin 744).val ∧
            (⟨i.val - 414, by omega⟩ : Fin 330).val / 22 = ((⟨414 + 22 * u + t.val, by omega⟩ : Fin 744).val - 414) / 22 := by
          dsimp; omega
        rw [hD, dite_eq_left hcond]
        have ht_eq : (⟨((⟨414 + 22 * u + t.val, by omega⟩ : Fin 744).val - 414) % 22, by omega⟩ : Fin 22) = t :=
          Fin.ext (by dsimp; omega)
        rw [ht_eq]
      · intro k _ hk
        have hD := D_own_entry_ge414 ⟨i.val - 414, by omega⟩ k
        rw [show (⟨414 + (i.val - 414), by omega⟩ : Fin 744) = i from Fin.ext (by dsimp; omega)] at hD
        rw [hD, dite_eq_right, zero_mul]
        rintro ⟨hge, hdiv⟩; apply hk
        refine Finset.mem_image.mpr ⟨⟨(k.val - 414) % 22, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp at hdiv ⊢; omega
    rw [hsub]
    have hinv_k : ∀ t : Fin 22, invBlockIdx744 (414 + 22 * u + t.val) =
        (b.1, (if b.2 == 1 then 46 else if b.2 == 2 then 68 else 90) + t.val) := fun t => by
      have ht := t.isLt
      simp only [invBlockIdx744, show ¬ (414 + 22 * u + t.val < 414) by omega, ↓reduceIte,
        show (414 + 22 * u + t.val - 414) / 22 = u by omega,
        show (414 + 22 * u + t.val - 414) % 22 = t.val by omega, b]
    by_cases hln : b.1 = g4dSemLane j.val
    · have hb_s : b.2 = 1 ∨ b.2 = 2 ∨ b.2 = 3 := g4dS123Blocks_snd u (by omega)
      have hv1e := allRange_spec g4dV1_eval_ok q.val (Nat.zero_le _) q.isLt
      rw [Bool.and_eq_true, beq_iff_eq] at hv1e
      have hv1_eval : ∀ t : Fin 22, (g4dV1Rows.getD [] q.val).getD t.val 0 =
          lineBasisM31 (g4dInvTau (g4dOwnRow (46 + t.val)) / 4) (g4dU0 q.val) := fun t =>
        beq_iff_eq.mp (allRange_spec hv1e.2 t.val (Nat.zero_le _) t.isLt)
      have hv1_len : (g4dV1Rows.getD [] q.val).length = 22 := hv1e.1
      have hv1_bd : ∀ t : Fin 22, (g4dV1Rows.getD [] q.val).getD t.val 0 < 2 ^ 31 := fun t => by
        rw [hv1_eval t]; exact (lineBasisM31_lt_P _ _).trans (by decide)
      have hcheck_s : ∀ (s : ℕ) (_hs1 : 1 ≤ s) (_hs3 : s ≤ 3) (kTree vTree qTree : BTree ℕ),
          (∀ t : Fin 22, kTree.getD 0 t.val = g4dK_480.getD 0 (46 + 22 * (s - 1) + t.val)) →
          checkSlotBounds32N 480 g4dHi32_480 (vTree.getD 0 q.val) = true →
          vTree.getD 0 q.val = packRange (fun c => if g4dInvTau (g4dRow480 c) % 4 == s then lineBasisM31 (g4dInvTau (g4dRow480 c) / 4) (g4dU0 q.val) else 0) 0 480 →
          checkMatMulRowN 480 g4dHi48_480 (g4dV1Rows.getD [] q.val) kTree (vTree.getD 0 q.val) (qTree.getD 0 q.val) = true →
          ∑ t : Fin 22, g4dV1Mat q t * ((slot (g4dK_480.getD 0 (46 + 22 * (s - 1) + t.val)) j480.val : ℕ) : M31) =
            if s = g4dInvTau (g4dRow480 j480.val) % 4 then ((lineBasisM31 (g4dInvTau (g4dRow480 j480.val) / 4) (g4dU0 q.val) : ℕ) : M31) else 0 := by
        intro s hs1 hs3 kTree vTree qTree hk_eq hv_bd hv_eq hmul_ok
        have hvb := bounds32N_spec (by decide : 480 < 65536) hv_bd
        have hmul := checkMatMulRowN_spec (by decide) (by decide) (g4dV1Rows.getD [] q.val) kTree
          (vTree.getD 0 q.val) (qTree.getD 0 q.val) hv1_len hv1_bd
          (fun t => by rw [hk_eq t]; exact allRange_spec g4dK_480_bounds_ok (46 + 22 * (s - 1) + t.val) (Nat.zero_le _) (by omega))
          ⟨hvb.1, hvb.2.1⟩ hmul_ok j480
        have hlhs : ∑ t : Fin 22, g4dV1Mat q t * ((slot (g4dK_480.getD 0 (46 + 22 * (s - 1) + t.val)) j480.val : ℕ) : M31) =
            ∑ t : Fin 22, (((g4dV1Rows.getD [] q.val).getD t.val 0 : ℕ) : M31) * ((slot (kTree.getD 0 t.val) j480.val : ℕ) : M31) := by
          refine Finset.sum_congr rfl fun t _ => by rw [hv1_eval t, hk_eq t]; rfl
        rw [hlhs, hmul, hv_eq]
        have hlt80 : ∀ c : Fin 480, (if g4dInvTau (g4dRow480 c.val) % 4 == s then lineBasisM31 (g4dInvTau (g4dRow480 c.val) / 4) (g4dU0 q.val) else 0) < 2 ^ 80 := by
          intro c; split_ifs
          · exact (lineBasisM31_lt_P _ _).trans (by decide)
          · decide
        rw [slot_packRange_zero (by decide) _ hlt80 j480]
        by_cases hs : s = g4dInvTau (g4dRow480 j480.val) % 4
        · simp [hs]
        · simp [hs, beq_false_of_ne (Ne.symm hs)]
      rcases hb_s with hs1 | hs2 | hs3
      · have heval : allRange g4dV1_480EvalPred 0 22 = true := by
          have h := g4dV1_480_eval_ok; unfold g4dV1_480_eval_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have hv := Bool.and_eq_true _ _ |>.mp (allRange_spec heval q.val (Nat.zero_le _) q.isLt)
        have hvk := allRange_spec g4dVK1_480_ok q.val (Nat.zero_le _) q.isLt
        simp only [Bool.and_eq_true, beq_iff_eq] at hvk
        have hsum_k : ∑ t : Fin 22, g4dV1Mat q t * K_mat ⟨414 + 22 * u + t.val, by omega⟩ j =
            ∑ t : Fin 22, g4dV1Mat q t * ((slot (g4dK_480.getD 0 (46 + 22 * (1 - 1) + t.val)) j480.val : ℕ) : M31) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold K_mat; simp only [Matrix.of_apply, hinv_k t, hs1, hln, beq_self_eq_true, ↓reduceIte]; rfl
        rw [hsum_k, hcheck_s 1 (by decide) (by decide) g4dK1_480 g4dV1_480 g4dQVK1
          (fun t => by have h := allRange_spec g4dVK1_480_ok t.val (Nat.zero_le _) t.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1)
          hv.1 (beq_iff_eq.mp hv.2) hvk.2]
        simp only [hln, hs1, true_and]; rfl
      · have heval : allRange g4dV2_480EvalPred 0 22 = true := by
          have h := g4dV2_480_eval_ok; unfold g4dV2_480_eval_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have hv := Bool.and_eq_true _ _ |>.mp (allRange_spec heval q.val (Nat.zero_le _) q.isLt)
        have hvk := allRange_spec g4dVK2_480_ok q.val (Nat.zero_le _) q.isLt
        simp only [Bool.and_eq_true, beq_iff_eq] at hvk
        have hsum_k : ∑ t : Fin 22, g4dV1Mat q t * K_mat ⟨414 + 22 * u + t.val, by omega⟩ j =
            ∑ t : Fin 22, g4dV1Mat q t * ((slot (g4dK_480.getD 0 (46 + 22 * (2 - 1) + t.val)) j480.val : ℕ) : M31) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold K_mat
          simp only [Matrix.of_apply, hinv_k t, hs2, hln, show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hsum_k, hcheck_s 2 (by decide) (by decide) g4dK2_480 g4dV2_480 g4dQVK2
          (fun t => by have h := allRange_spec g4dVK2_480_ok t.val (Nat.zero_le _) t.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1)
          hv.1 (beq_iff_eq.mp hv.2) hvk.2]
        simp only [hln, hs2, true_and]; rfl
      · have heval : allRange g4dV3_480EvalPred 0 22 = true := by
          have h := g4dV3_480_eval_ok; unfold g4dV3_480_eval_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have hv := Bool.and_eq_true _ _ |>.mp (allRange_spec heval q.val (Nat.zero_le _) q.isLt)
        have hvk := allRange_spec g4dVK3_480_ok q.val (Nat.zero_le _) q.isLt
        simp only [Bool.and_eq_true, beq_iff_eq] at hvk
        have hsum_k : ∑ t : Fin 22, g4dV1Mat q t * K_mat ⟨414 + 22 * u + t.val, by omega⟩ j =
            ∑ t : Fin 22, g4dV1Mat q t * ((slot (g4dK_480.getD 0 (46 + 22 * (3 - 1) + t.val)) j480.val : ℕ) : M31) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold K_mat
          simp only [Matrix.of_apply, hinv_k t, hs3, hln, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hsum_k, hcheck_s 3 (by decide) (by decide) g4dK3_480 g4dV3_480 g4dQVK3
          (fun t => by have h := allRange_spec g4dVK3_480_ok t.val (Nat.zero_le _) t.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1)
          hv.1 (beq_iff_eq.mp hv.2) hvk.2]
        simp only [hln, hs3, true_and]; rfl
    · rw [if_neg (fun h => hln h.1)]
      refine Finset.sum_eq_zero fun t _ => ?_
      unfold K_mat; simp [hinv_k t, Ne.symm hln]

/-! ## 5. Packed Recurrence Soundness: `S_own → C_own` and `S_sem → Y_sem` -/

private noncomputable def witSemPref (row rnd : ℕ) : QM31 :=
  qEval56 witY0 (qSemPrefix56 row rnd)

private noncomputable def witSemLin (lane row rnd : ℕ) : QM31 :=
  qEval56 witY0 (qSemLinear56 lane row rnd)

private def qSlot4 (f : ℕ → ℕ) (j : ℕ) : QM31 :=
  qNatToQM31 (slot (f 0) j, slot (f 1) j, slot (f 2) j, slot (f 3) j)

private theorem limb_qSlot4 (f : ℕ → ℕ) (j : ℕ) (l : Fin 4) :
    limb (qSlot4 f j) l = ((slot (f l.val) j : ℕ) : M31) := by
  fin_cases l <;> rfl

private theorem qMulCoeff_g4d_eq (z : Q4) (l lp : Fin 4) :
    AspisG36.G4dEvalCore.qMulCoeff z l.val lp.val = AspisG36.PackedCore.qMulCoeff z l.val lp.val := by
  rcases z with ⟨a, b, c, d⟩
  fin_cases l <;> fin_cases lp <;>
    simp [AspisG36.G4dEvalCore.qMulCoeff, AspisG36.PackedCore.qMulCoeff,
      addP, subP, negP, AspisG36.PackedCore.P]

private theorem witSemPref_zero (row : ℕ) : witSemPref row 0 = 1 := by
  unfold witSemPref qSemPrefix56; simp

private theorem witSemPref_succ (row rnd : ℕ) (hr : rnd < 10) :
    witSemPref row (rnd + 1) =
      (if bit row rnd then qNatToQM31 (g4dA0 rnd) else 1 - qNatToQM31 (g4dA0 rnd)) *
        witSemPref row rnd := by
  unfold witSemPref qSemPrefix56
  rw [map_prod, map_prod]
  let rF : Fin 10 := ⟨rnd, hr⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rF)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rF)]
  have h1 : qEval56 witY0 (if rF.val < rnd + 1 then (if bit row rF.val then qAlpha56 rF else 1 - qAlpha56 rF) else 1) =
      if bit row rnd then qNatToQM31 (g4dA0 rnd) else 1 - qNatToQM31 (g4dA0 rnd) := by
    simp only [rF, show rnd < rnd + 1 by omega, ↓reduceIte]
    split_ifs <;> simp [qEval56_wit_alpha]
  have h2 : qEval56 witY0 (if rF.val < rnd then (if bit row rF.val then qAlpha56 rF else 1 - qAlpha56 rF) else 1) = 1 := by
    simp [rF]
  rw [h1, h2, one_mul]
  congr 1; refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j.val ≠ rnd := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : (j.val < rnd + 1) ↔ (j.val < rnd) := by omega
  simp [hiff]

private theorem alphaSumNat_cast (is27 : Bool) :
    ∀ rnd : ℕ, rnd ≤ 10 →
      qNatToQM31 (alphaSumNat is27 rnd) =
        ∑ j : Fin 10, if j.val < rnd then
          qNatToQM31 (g4dA0 j.val) * ((semWeightNat (if is27 then 27 else 16) j.val : ℕ) : QM31)
        else 0
  | 0, _ => by simp [alphaSumNat, q4Zero_cast]
  | rnd + 1, hr => by
      simp only [alphaSumNat, q4Add_cast, q4Scale_cast, alphaSumNat_cast is27 rnd (by omega)]
      let rF : Fin 10 := ⟨rnd, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rF)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rF)]
      have h1 : (if rF.val < rnd + 1 then qNatToQM31 (g4dA0 rF.val) * ((semWeightNat (if is27 then 27 else 16) rF.val : ℕ) : QM31) else 0) =
          ((semWeightNat (if is27 then 27 else 16) rnd : ℕ) : QM31) * qNatToQM31 (g4dA0 rnd) := by
        simp [rF, mul_comm]
      have h2 : (if rF.val < rnd then qNatToQM31 (g4dA0 rF.val) * ((semWeightNat (if is27 then 27 else 16) rF.val : ℕ) : QM31) else 0) = 0 := by
        simp [rF]
      rw [h1, h2, zero_add, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.val ≠ rnd := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : (j.val < rnd + 1) ↔ (j.val < rnd) := by omega
      simp [hiff]

private theorem witSemLin_eq (is27 : Bool) (row rnd : ℕ) (hr : rnd < 10) :
    witSemLin (if is27 then 27 else 16) row rnd =
      qNatToQM31 (alphaSumNat is27 rnd) +
        ∑ off : Fin (9 - rnd),
          if bitNat row (rnd + 1 + off.val) then
            ((semWeightNat (if is27 then 27 else 16) (rnd + 1 + off.val) : ℕ) : QM31)
          else 0 := by
  unfold witSemLin qSemLinear56
  rw [map_sum, alphaSumNat_cast is27 rnd (by omega)]
  have hwt : ∀ j : ℕ, qEval56 witY0 (qSemWeight56 (if is27 then 27 else 16) j) =
      ((semWeightNat (if is27 then 27 else 16) j : ℕ) : QM31) := fun j => by
    unfold qSemWeight56 semWeightNat; cases is27 <;> simp [map_add, map_mul, map_ofNat, map_natCast]
  have hsplit : ∑ j : Fin 10, qEval56 witY0 (if j.val < rnd then qAlpha56 j * qSemWeight56 (if is27 then 27 else 16) j.val
        else if rnd < j.val ∧ bit row j.val then qSemWeight56 (if is27 then 27 else 16) j.val else 0) =
      (∑ j : Fin 10, if j.val < rnd then qNatToQM31 (g4dA0 j.val) * ((semWeightNat (if is27 then 27 else 16) j.val : ℕ) : QM31) else 0) +
      (∑ j : Fin 10, if rnd < j.val ∧ bit row j.val then ((semWeightNat (if is27 then 27 else 16) j.val : ℕ) : QM31) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < rnd
    · have hngt : ¬ (rnd < j.val ∧ bit row j.val) := by omega
      simp [hlt, hngt, map_mul, qEval56_wit_alpha, hwt]
    · simp only [hlt, ↓reduceIte, zero_add]
      by_cases h2 : rnd < j.val ∧ bit row j.val
      · rw [ite_eq_left h2, ite_eq_left h2]; exact hwt j.val
      · rw [ite_eq_right h2, ite_eq_right h2]; exact map_zero _
  rw [hsplit]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun off : Fin (9 - rnd) => (⟨rnd + 1 + off.val, by omega⟩ : Fin 10)))]
  · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    refine Finset.sum_congr rfl fun off _ => ?_
    simp only [show rnd < rnd + 1 + off.val by omega, true_and, bitNat_eq_bit]
    by_cases hb : bit row (rnd + 1 + off.val) = true <;> simp [hb]
  · intro j _ hj
    have hnot : ¬ (rnd < j.val) := fun hgt => hj
      (Finset.mem_image.mpr ⟨⟨j.val - (rnd + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    simp [hnot]

private theorem witSemLin_lane_eq (ln row rnd : ℕ) (hln : ln < 9) :
    witSemLin (16 + ln) row rnd = witSemLin 16 row rnd := by
  unfold witSemLin qSemLinear56 qSemWeight56
  simp [show 16 + ln ≠ 27 by omega]

private theorem bitMulSum_spec {n : ℕ} (hn : n ≤ 2 ^ 15) (z1 z0 : Q4)
    (pred : ℕ → Bool) (m1 m0 : ℕ)
    (hm1 : m1 = selectMaskFast n pred) (hm0 : m0 = selectMaskFast n (fun j => !pred j))
    (prev y q : ℕ → ℕ)
    (hp_bd : ∀ lp < 4, checkSlotBounds32N n (hiMaskFast n 32) (prev lp) = true)
    (hy_bd : ∀ l < 4, checkSlotBounds32N n (hiMaskFast n 32) (y l) = true)
    (hq_bd : ∀ l < 4, checkSlotBounds48N n (hiMaskFast n 48) (q l) = true)
    (heq : ∀ l < 4, bitMulSum z1 z0 m1 m0 prev l = y l + AspisG36.PackedCore.P * q l) :
    ∀ j : Fin n,
      qSlot4 y j.val = (if pred j.val then qNatToQM31 z1 else qNatToQM31 z0) * qSlot4 prev j.val := by
  intro j
  apply qm31_ext_limb; intro l
  rw [limb_qSlot4]
  have hpack : bitMulSum z1 z0 m1 m0 prev l.val =
      packFin (fun i : Fin n =>
        ∑ lp : Fin 4,
          (qMulCoeff z1 l.val lp.val * (if pred i.val then slot (prev lp.val) i.val else 0) +
           qMulCoeff z0 l.val lp.val * (if !pred i.val then slot (prev lp.val) i.val else 0))) := by
    unfold bitMulSum
    rw [sumRange_eq_fin _ 0 4 (by decide), ← packFin_sum]
    refine Finset.sum_congr rfl fun lp _ => ?_
    simp only [Nat.zero_add]
    have hprev_bd := bounds32N_spec (by omega) (hp_bd lp.val lp.isLt)
    have h1_lt : ∀ i : Fin n, slot (prev lp.val &&& m1) i.val = if pred i.val then slot (prev lp.val) i.val else 0 := fun i => by
      rw [hm1, selectMaskFast_eq hn, slot_land_selectMask]
    have h0_lt : ∀ i : Fin n, slot (prev lp.val &&& m0) i.val = if !pred i.val then slot (prev lp.val) i.val else 0 := fun i => by
      rw [hm0, selectMaskFast_eq hn, slot_land_selectMask]
    have htop1 : (prev lp.val &&& m1) >>> (80 * n) = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.zero_testBit]
      have h0 : (prev lp.val >>> (80 * n)).testBit b = false := by rw [hprev_bd.1]; simp
      rw [Nat.testBit_shiftRight] at h0; rw [h0, Bool.false_and]
    have htop0 : (prev lp.val &&& m0) >>> (80 * n) = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.zero_testBit]
      have h0 : (prev lp.val >>> (80 * n)).testBit b = false := by rw [hprev_bd.1]; simp
      rw [Nat.testBit_shiftRight] at h0; rw [h0, Bool.false_and]
    have hite1 : (if qMulCoeff z1 l.val lp.val == 0 then 0 else qMulCoeff z1 l.val lp.val * (prev lp.val &&& m1)) =
        qMulCoeff z1 l.val lp.val * (prev lp.val &&& m1) := by
      by_cases hc : qMulCoeff z1 l.val lp.val = 0
      · simp [hc]
      · rw [beq_false_of_ne hc]; rfl
    have hite0 : (if qMulCoeff z0 l.val lp.val == 0 then 0 else qMulCoeff z0 l.val lp.val * (prev lp.val &&& m0)) =
        qMulCoeff z0 l.val lp.val * (prev lp.val &&& m0) := by
      by_cases hc : qMulCoeff z0 l.val lp.val = 0
      · simp [hc]
      · rw [beq_false_of_ne hc]; rfl
    rw [hite1, hite0, ← packFin_slot (prev lp.val &&& m1) htop1, ← packFin_slot (prev lp.val &&& m0) htop0,
      packFin_mul_left, packFin_mul_left, packFin_add]
    congr 1; funext i; rw [h1_lt i, h0_lt i]
  have hlt80 : ∀ i : Fin n,
      (∑ lp : Fin 4,
        (qMulCoeff z1 l.val lp.val * (if pred i.val then slot (prev lp.val) i.val else 0) +
         qMulCoeff z0 l.val lp.val * (if !pred i.val then slot (prev lp.val) i.val else 0))) < 2 ^ 80 := by
    intro i
    have hterm : ∀ lp : Fin 4,
        qMulCoeff z1 l.val lp.val * (if pred i.val then slot (prev lp.val) i.val else 0) +
        qMulCoeff z0 l.val lp.val * (if !pred i.val then slot (prev lp.val) i.val else 0) < 2 ^ 65 := by
      intro lp
      have hc1 : qMulCoeff z1 l.val lp.val < 2 ^ 31 := by
        rw [qMulCoeff_g4d_eq z1 l lp]; exact (qMulCoeff_lt_P z1 l.val lp.val).trans (by decide)
      have hc0 : qMulCoeff z0 l.val lp.val < 2 ^ 31 := by
        rw [qMulCoeff_g4d_eq z0 l lp]; exact (qMulCoeff_lt_P z0 l.val lp.val).trans (by decide)
      have hpv : slot (prev lp.val) i.val < 2 ^ 32 := (bounds32N_spec (by omega) (hp_bd lp.val lp.isLt)).2.2 i
      have h1 : qMulCoeff z1 l.val lp.val * (if pred i.val then slot (prev lp.val) i.val else 0) < 2 ^ 31 * 2 ^ 32 := by
        split_ifs
        · exact Nat.mul_lt_mul_of_lt_of_lt hc1 hpv
        · simp
      have h0 : qMulCoeff z0 l.val lp.val * (if !pred i.val then slot (prev lp.val) i.val else 0) < 2 ^ 31 * 2 ^ 32 := by
        split_ifs
        · exact Nat.mul_lt_mul_of_lt_of_lt hc0 hpv
        · simp
      omega
    calc ∑ lp : Fin 4, _ < ∑ _lp : Fin 4, 2 ^ 65 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun lp _ => hterm lp
      _ = 4 * 2 ^ 65 := by simp
      _ < 2 ^ 80 := by decide
  have hyb := bounds32N_spec (by omega) (hy_bd l.val l.isLt)
  have hqb := bounds48N_spec (by omega) (hq_bd l.val l.isLt)
  have hmod := packed_sum_mod_P_general _ (fun _ => 0) (y l.val) (q l.val) hlt80
    hyb.1 hyb.2.1 hqb.1 hqb.2.1 (hpack.symm.trans (heq l.val l.isLt)) j
  rw [← hmod]
  push_cast
  cases hp : pred j.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_zero, zero_add]
    have hq := qMulCoeff_sum_eq z0 (qSlot4 prev j.val) l
    rw [← hq]; refine Finset.sum_congr rfl fun lp _ => ?_
    rw [qMulCoeff_g4d_eq z0 l lp, limb_qSlot4]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero]
    have hq := qMulCoeff_sum_eq z1 (qSlot4 prev j.val) l
    rw [← hq]; refine Finset.sum_congr rfl fun lp _ => ?_
    rw [qMulCoeff_g4d_eq z1 l lp, limb_qSlot4]

private theorem powStepSum_spec {n : ℕ} (hn : n ≤ 2 ^ 15) (is27 : Bool) (rnd : ℕ) (hr : rnd < 10)
    (rowFn : ℕ → ℕ) (mAll : ℕ) (mBit1 : ℕ → ℕ)
    (hmAll : mAll = selectMaskFast n (fun _ => true))
    (hmBit1 : ∀ jp < 10, mBit1 jp = selectMaskFast n (fun j => bitNat (rowFn j) jp))
    (prev y q : ℕ → ℕ)
    (hp_bd : ∀ lp < 4, checkSlotBounds32N n (hiMaskFast n 32) (prev lp) = true)
    (hy_bd : ∀ l < 4, checkSlotBounds32N n (hiMaskFast n 32) (y l) = true)
    (hq_bd : ∀ l < 4, checkSlotBounds48N n (hiMaskFast n 48) (q l) = true)
    (heq : ∀ l < 4, powStepSum is27 rnd mAll mBit1 prev l = y l + AspisG36.PackedCore.P * q l) :
    ∀ j : Fin n,
      qSlot4 y j.val = witSemLin (if is27 then 27 else 16) (rowFn j.val) rnd * qSlot4 prev j.val := by
  intro j
  apply qm31_ext_limb; intro l
  rw [limb_qSlot4]
  set aS := alphaSumNat is27 rnd
  set ln := if is27 then 27 else 16
  have hpack : powStepSum is27 rnd mAll mBit1 prev l.val =
      packFin (fun i : Fin n =>
        (∑ lp : Fin 4, qMulCoeff aS l.val lp.val * slot (prev lp.val) i.val) +
        (∑ off : Fin (9 - rnd), semWeightNat ln (rnd + 1 + off.val) *
          (if bitNat (rowFn i.val) (rnd + 1 + off.val) then slot (prev l.val) i.val else 0))) := by
    unfold powStepSum
    dsimp only
    rw [sumRange_eq_fin _ 0 4 (by decide), sumRange_eq_fin _ 0 (9 - rnd) (by omega),
      ← packFin_add, ← packFin_sum, ← packFin_sum]
    congr 1
    · refine Finset.sum_congr rfl fun lp _ => ?_
      simp only [Nat.zero_add]
      have hprev_bd := bounds32N_spec (by omega) (hp_bd lp.val lp.isLt)
      have htop : (prev lp.val &&& mAll) >>> (80 * n) = 0 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.zero_testBit]
        have h0 : (prev lp.val >>> (80 * n)).testBit b = false := by rw [hprev_bd.1]; simp
        rw [Nat.testBit_shiftRight] at h0; rw [h0, Bool.false_and]
      have hite : (if qMulCoeff aS l.val lp.val == 0 then 0 else qMulCoeff aS l.val lp.val * (prev lp.val &&& mAll)) =
          qMulCoeff aS l.val lp.val * (prev lp.val &&& mAll) := by
        by_cases hc : qMulCoeff aS l.val lp.val = 0
        · simp [hc]
        · rw [beq_false_of_ne hc]; rfl
      rw [hite, ← packFin_slot (prev lp.val &&& mAll) htop, packFin_mul_left]
      congr 1; funext i; rw [hmAll, selectMaskFast_eq hn, slot_land_selectMask]; simp
    · refine Finset.sum_congr rfl fun off _ => ?_
      simp only [Nat.zero_add]
      have hjp : rnd + 1 + off.val < 10 := by omega
      have hprev_bd := bounds32N_spec (by omega) (hp_bd l.val l.isLt)
      have htop : (prev l.val &&& mBit1 (rnd + 1 + off.val)) >>> (80 * n) = 0 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.zero_testBit]
        have h0 : (prev l.val >>> (80 * n)).testBit b = false := by rw [hprev_bd.1]; simp
        rw [Nat.testBit_shiftRight] at h0; rw [h0, Bool.false_and]
      rw [← packFin_slot (prev l.val &&& mBit1 (rnd + 1 + off.val)) htop, packFin_mul_left]
      congr 1; funext i; rw [hmBit1 _ hjp, selectMaskFast_eq hn, slot_land_selectMask]
  have hlt80 : ∀ i : Fin n,
      (∑ lp : Fin 4, qMulCoeff aS l.val lp.val * slot (prev lp.val) i.val) +
      (∑ off : Fin (9 - rnd), semWeightNat ln (rnd + 1 + off.val) *
        (if bitNat (rowFn i.val) (rnd + 1 + off.val) then slot (prev l.val) i.val else 0)) < 2 ^ 80 := by
    intro i
    have h1 : (∑ lp : Fin 4, qMulCoeff aS l.val lp.val * slot (prev lp.val) i.val) < 4 * (2 ^ 31 * 2 ^ 32) := by
      calc _ < ∑ _lp : Fin 4, 2 ^ 31 * 2 ^ 32 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun lp _ =>
            Nat.mul_lt_mul_of_lt_of_lt (by rw [qMulCoeff_g4d_eq aS l lp]; exact (qMulCoeff_lt_P aS l.val lp.val).trans (by decide))
              ((bounds32N_spec (by omega) (hp_bd lp.val lp.isLt)).2.2 i)
        _ = 4 * (2 ^ 31 * 2 ^ 32) := by simp
    have h2 : (∑ off : Fin (9 - rnd), semWeightNat ln (rnd + 1 + off.val) *
        (if bitNat (rowFn i.val) (rnd + 1 + off.val) then slot (prev l.val) i.val else 0)) ≤ (9 - rnd) * (2 ^ 31 * 2 ^ 32) := by
      calc _ ≤ ∑ _off : Fin (9 - rnd), 2 ^ 31 * 2 ^ 32 := Finset.sum_le_sum fun off _ => by
            have hw : semWeightNat ln (rnd + 1 + off.val) < 2 ^ 31 := by
              unfold semWeightNat; split_ifs <;> omega
            have hpv : slot (prev l.val) i.val < 2 ^ 32 := (bounds32N_spec (by omega) (hp_bd l.val l.isLt)).2.2 i
            split_ifs
            · exact le_of_lt (Nat.mul_lt_mul_of_lt_of_lt hw hpv)
            · simp
        _ = (9 - rnd) * (2 ^ 31 * 2 ^ 32) := by simp
    omega
  have hyb := bounds32N_spec (by omega) (hy_bd l.val l.isLt)
  have hqb := bounds48N_spec (by omega) (hq_bd l.val l.isLt)
  have hmod := packed_sum_mod_P_general _ (fun _ => 0) (y l.val) (q l.val) hlt80
    hyb.1 hyb.2.1 hqb.1 hqb.2.1 (hpack.symm.trans (heq l.val l.isLt)) j
  rw [← hmod, witSemLin_eq is27 (rowFn j.val) rnd hr, add_mul]
  have hlimb_add : ∀ (u v : QM31), limb (u + v) l = limb u l + limb v l := fun u v => by fin_cases l <;> rfl
  have hlimb_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → QM31), limb (∑ x ∈ s, f x) l = ∑ x ∈ s, limb (f x) l := by
    intro ι s f; induction s using Finset.induction_on with
    | empty => fin_cases l <;> rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlimb_add, ih]
  have hlimb_nat_mul : ∀ (c : ℕ) (w : QM31), limb ((c : QM31) * w) l = (c : M31) * limb w l := by
    intro c w
    have hc : (c : QM31) = qNatToQM31 (c, 0, 0, 0) := by apply qm31_ext_limb; intro k; fin_cases k <;> simp [qNatToQM31, limb]
    rw [hc, ← qMulCoeff_sum_eq, Fin.sum_univ_four]
    fin_cases l <;> simp [AspisG36.PackedCore.qMulCoeff]
  rw [hlimb_add, Finset.sum_mul, hlimb_sum]
  push_cast
  congr 1
  · rw [← qMulCoeff_sum_eq]; refine Finset.sum_congr rfl fun lp _ => by rw [qMulCoeff_g4d_eq aS l lp, limb_qSlot4]
  · refine Finset.sum_congr rfl fun off _ => ?_
    cases hb : bitNat (rowFn j.val) (rnd + 1 + off.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, limb_zero']
    · simp only [↓reduceIte, Nat.cast_mul, hlimb_nat_mul, limb_qSlot4]; rfl

/-! ### Mask specs from `AspisRefusalG4dMasksG36` and `semLane28Lit_ok` -/

private theorem g4dOwnMasks_spec :
    ownMaskAll = selectMaskFast 112 (fun _ => true) ∧
    ownMaskLo46 = selectMaskFast 46 (fun _ => true) ∧
    ownMaskLo68 = selectMaskFast 68 (fun _ => true) ∧
    ownMaskInact = packRange (fun j => if isInactNat (g4dOwnRow j) then 1 else 0) 0 112 ∧
    (∀ r < 10, ownMaskBit1Tree.getD 0 r = selectMaskFast 112 (fun j => bitNat (g4dOwnRow j) r)) ∧
    (∀ r < 10, ownMaskBit0Tree.getD 0 r = selectMaskFast 112 (fun j => !bitNat (g4dOwnRow j) r)) := by
  have h := g4dOwnMasks_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4,
    fun r hr => beq_iff_eq.mp (allRange_spec h5 r (Nat.zero_le _) hr),
    fun r hr => beq_iff_eq.mp (allRange_spec h6 r (Nat.zero_le _) hr)⟩

private theorem g4dSemMasks_spec :
    semMaskAll = selectMaskFast 1080 (fun _ => true) ∧
    (∀ r < 10, semMaskBit1Tree.getD 0 r = selectMaskFast 1080 (fun j => bitNat (g4dSemRow j) r)) ∧
    (∀ r < 10, semMaskBit0Tree.getD 0 r = selectMaskFast 1080 (fun j => !bitNat (g4dSemRow j) r)) ∧
    (∀ ln < 9, semMaskInactLaneTree.getD 0 ln = packRange (fun j => if g4dSemLane j == ln && isInactNat (g4dSemRow j) then 1 else 0) 0 1080) ∧
    (∀ ln < 9, ∀ r < 10, semMaskLaneBit0Tree.getD 0 (ln * 10 + r) = selectMaskFast 1080 (fun j => g4dSemLane j == ln && !bitNat (g4dSemRow j) r)) ∧
    (∀ ln < 9, ∀ r < 10, semMaskLaneBit1Tree.getD 0 (ln * 10 + r) = selectMaskFast 1080 (fun j => g4dSemLane j == ln && bitNat (g4dSemRow j) r)) := by
  have hb := g4dSemBaseMasks_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hlb0 : allRange g4dSemLB0Pred 0 90 = true := by
    have h := g4dSemMaskLB0_ok; unfold g4dSemMaskLB0_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hlb1 : allRange g4dSemLB1Pred 0 90 = true := by
    have h := g4dSemMaskLB1_ok; unfold g4dSemMaskLB1_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  refine ⟨h1,
    fun r hr => beq_iff_eq.mp (allRange_spec h2 r (Nat.zero_le _) hr),
    fun r hr => beq_iff_eq.mp (allRange_spec h3 r (Nat.zero_le _) hr),
    fun ln hln => by
      have h := beq_iff_eq.mp (allRange_spec h4 ln (Nat.zero_le _) hln)
      rw [h]; apply congrArg (fun f => packRange f 0 1080); funext j
      by_cases h1 : g4dSemLane j = ln <;> by_cases h2 : isInactNat (g4dSemRow j) = true <;> simp [h1, h2],
    fun ln hln r hr => ?_, fun ln hln r hr => ?_⟩
  · have h := allRange_spec hlb0 (ln * 10 + r) (Nat.zero_le _) (by omega)
    simp only [g4dSemLB0Pred, beq_iff_eq, show (ln * 10 + r) / 10 = ln by omega, show (ln * 10 + r) % 10 = r by omega] at h
    exact h
  · have h := allRange_spec hlb1 (ln * 10 + r) (Nat.zero_le _) (by omega)
    simp only [g4dSemLB1Pred, beq_iff_eq, show (ln * 10 + r) / 10 = ln by omega, show (ln * 10 + r) % 10 = r by omega] at h
    exact h

private theorem semLane28Lit_spec (c4 l : ℕ) (hc1 : 217 ≤ c4) (hc2 : c4 < 270) (hl : l < 4) :
    semLane28LitTree.getD 0 ((c4 - 217) * 4 + l) = semLane28Pack c4 l := by
  have hall : allRange semLane28LitPred 0 212 = true := by
    have h := semLane28Lit_ok; unfold semLane28Lit_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have h := allRange_spec hall ((c4 - 217) * 4 + l) (Nat.zero_le _) (by omega)
  simp only [semLane28LitPred, beq_iff_eq, show ((c4 - 217) * 4 + l) / 4 = c4 - 217 by omega,
    show ((c4 - 217) * 4 + l) % 4 = l by omega, show 217 + (c4 - 217) = c4 by omega] at h
  exact h

/-! ### `S_own_t0` and `S_own_t1` evaluation proofs -/

private theorem sOwnT0_eval :
    ∀ (rnd : ℕ), rnd < 10 → ∀ (m : ℕ), m < 20 →
      (∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT0Get rnd m l) = true) ∧
      (∀ j : Fin 112, qSlot4 (sOwnT0Get rnd m) j.val =
        witSemPref (g4dOwnRow j.val) rnd * witSemLin 16 (g4dOwnRow j.val) rnd ^ m) := by
  have hpref_all : allRange g4dSOwnT0PrefPred 0 36 = true := by
    have h := g4dSOwnT0_pref_ok; unfold g4dSOwnT0_pref_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hpow_all : allRange g4dSOwnT0PowPred 0 760 = true := by
    have h := g4dSOwnT0_pow_ok; unfold g4dSOwnT0_pow_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hbase : ∀ (rnd : ℕ), rnd < 10 →
      (∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT0Get rnd 0 l) = true) ∧
      (∀ j : Fin 112, qSlot4 (sOwnT0Get rnd 0) j.val = witSemPref (g4dOwnRow j.val) rnd) := by
    intro rnd; induction rnd with
    | zero =>
      intro _
      have hb := g4dSOwnT0_base_ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      rcases hb with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hbd⟩
      refine ⟨fun l hl => ?_, fun j => ?_⟩
      · interval_cases l
        · rwa [h0]
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
      · rw [witSemPref_zero]; apply qm31_ext_limb; intro l
        rw [limb_qSlot4]
        fin_cases l
        · rw [h0, g4dOwnOnePack0, slot_packRange_zero (by decide) _ (fun _ => by decide) j]; rfl
        · rw [h1]; simp [slot]; rfl
        · rw [h2]; simp [slot]; rfl
        · rw [h3]; simp [slot]; rfl
    | succ rnd ih =>
      intro hr
      rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
      have hchk : ∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT0Get (rnd + 1) 0 l) = true ∧
          checkSlotBounds48N 112 g4dHi48_112 (g4dQOwnPrefT0.getD 0 (4 * rnd + l)) = true ∧
          bitMulSum (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd)) (ownMaskBit1Tree.getD 0 rnd) (ownMaskBit0Tree.getD 0 rnd)
            (sOwnT0Get rnd 0) l = sOwnT0Get (rnd + 1) 0 l + AspisG36.PackedCore.P * g4dQOwnPrefT0.getD 0 (4 * rnd + l) := fun l hl => by
        have h := allRange_spec hpref_all (4 * rnd + l) (Nat.zero_le _) (by omega)
        simp only [g4dSOwnT0PrefPred, show (4 * rnd + l) / 4 = rnd by omega, show (4 * rnd + l) % 4 = l by omega,
          Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
      have hstep := bitMulSum_spec (by decide : 112 ≤ 2 ^ 15) (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd))
        (fun c => bitNat (g4dOwnRow c) rnd) (ownMaskBit1Tree.getD 0 rnd) (ownMaskBit0Tree.getD 0 rnd)
        (g4dOwnMasks_spec.2.2.2.2.1 rnd (by omega)) (g4dOwnMasks_spec.2.2.2.2.2 rnd (by omega))
        (sOwnT0Get rnd 0) (sOwnT0Get (rnd + 1) 0) (fun l => g4dQOwnPrefT0.getD 0 (4 * rnd + l))
        hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
      rw [hstep, hp_ev j, witSemPref_succ _ rnd (by omega), bitNat_eq_bit, q4Sub_cast, q4One_cast]
  intro rnd hr m
  induction m with
  | zero => intro _; simpa using hbase rnd hr
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
    have hchk : ∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT0Get rnd (m + 1) l) = true ∧
        checkSlotBounds48N 112 g4dHi48_112 (g4dQOwnPowT0.getD 0 (rnd * 76 + 4 * m + l)) = true ∧
        powStepSum false rnd ownMaskAll (fun jp => ownMaskBit1Tree.getD 0 jp) (sOwnT0Get rnd m) l =
          sOwnT0Get rnd (m + 1) l + AspisG36.PackedCore.P * g4dQOwnPowT0.getD 0 (rnd * 76 + 4 * m + l) := fun l hl => by
      have h := allRange_spec hpow_all (rnd * 76 + 4 * m + l) (Nat.zero_le _) (by omega)
      simp only [g4dSOwnT0PowPred, show (rnd * 76 + 4 * m + l) / 76 = rnd by omega,
        show (rnd * 76 + 4 * m + l) % 76 / 4 = m by omega, show (rnd * 76 + 4 * m + l) % 76 % 4 = l by omega,
        Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
    have hstep := powStepSum_spec (by decide : 112 ≤ 2 ^ 15) false rnd hr g4dOwnRow
      ownMaskAll (fun jp => ownMaskBit1Tree.getD 0 jp) g4dOwnMasks_spec.1 g4dOwnMasks_spec.2.2.2.2.1
      (sOwnT0Get rnd m) (sOwnT0Get rnd (m + 1)) (fun l => g4dQOwnPowT0.getD 0 (rnd * 76 + 4 * m + l))
      hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    rw [hstep, hp_ev j, pow_succ]; ring

private theorem sOwnT1_eval :
    ∀ (rnd : ℕ), rnd < 10 → ∀ (m : ℕ), m < 27 →
      (∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT1Get rnd m l) = true) ∧
      (∀ j : Fin 112, qSlot4 (sOwnT1Get rnd m) j.val =
        witSemPref (g4dOwnRow j.val) rnd * witSemLin 27 (g4dOwnRow j.val) rnd ^ m) := by
  have hpref_all : allRange g4dSOwnT1PrefPred 0 36 = true := by
    have h := g4dSOwnT1_pref_ok; unfold g4dSOwnT1_pref_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hpow_all : allRange g4dSOwnT1PowPred 0 1040 = true := by
    have h := g4dSOwnT1_pow_ok; unfold g4dSOwnT1_pow_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hbase : ∀ (rnd : ℕ), rnd < 10 →
      (∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT1Get rnd 0 l) = true) ∧
      (∀ j : Fin 112, qSlot4 (sOwnT1Get rnd 0) j.val = witSemPref (g4dOwnRow j.val) rnd) := by
    intro rnd; induction rnd with
    | zero =>
      intro _
      have hb := g4dSOwnT1_base_ok; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      rcases hb with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hbd⟩
      refine ⟨fun l hl => ?_, fun j => ?_⟩
      · interval_cases l
        · rwa [h0]
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
      · rw [witSemPref_zero]; apply qm31_ext_limb; intro l; rw [limb_qSlot4]
        fin_cases l
        · rw [h0, g4dOwnOnePack0, slot_packRange_zero (by decide) _ (fun _ => by decide) j]; rfl
        · rw [h1]; simp [slot]; rfl
        · rw [h2]; simp [slot]; rfl
        · rw [h3]; simp [slot]; rfl
    | succ rnd ih =>
      intro hr
      rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
      have hchk : ∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT1Get (rnd + 1) 0 l) = true ∧
          checkSlotBounds48N 112 g4dHi48_112 (g4dQOwnPrefT1.getD 0 (4 * rnd + l)) = true ∧
          bitMulSum (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd)) (ownMaskBit1Tree.getD 0 rnd) (ownMaskBit0Tree.getD 0 rnd)
            (sOwnT1Get rnd 0) l = sOwnT1Get (rnd + 1) 0 l + AspisG36.PackedCore.P * g4dQOwnPrefT1.getD 0 (4 * rnd + l) := fun l hl => by
        have h := allRange_spec hpref_all (4 * rnd + l) (Nat.zero_le _) (by omega)
        simp only [g4dSOwnT1PrefPred, show (4 * rnd + l) / 4 = rnd by omega, show (4 * rnd + l) % 4 = l by omega,
          Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
      have hstep := bitMulSum_spec (by decide : 112 ≤ 2 ^ 15) (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd))
        (fun c => bitNat (g4dOwnRow c) rnd) (ownMaskBit1Tree.getD 0 rnd) (ownMaskBit0Tree.getD 0 rnd)
        (g4dOwnMasks_spec.2.2.2.2.1 rnd (by omega)) (g4dOwnMasks_spec.2.2.2.2.2 rnd (by omega))
        (sOwnT1Get rnd 0) (sOwnT1Get (rnd + 1) 0) (fun l => g4dQOwnPrefT1.getD 0 (4 * rnd + l))
        hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
      rw [hstep, hp_ev j, witSemPref_succ _ rnd (by omega), bitNat_eq_bit, q4Sub_cast, q4One_cast]
  intro rnd hr m
  induction m with
  | zero => intro _; simpa using hbase rnd hr
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
    have hchk : ∀ l < 4, checkSlotBounds32N 112 g4dHi32_112 (sOwnT1Get rnd (m + 1) l) = true ∧
        checkSlotBounds48N 112 g4dHi48_112 (g4dQOwnPowT1.getD 0 (rnd * 104 + 4 * m + l)) = true ∧
        powStepSum true rnd ownMaskAll (fun jp => ownMaskBit1Tree.getD 0 jp) (sOwnT1Get rnd m) l =
          sOwnT1Get rnd (m + 1) l + AspisG36.PackedCore.P * g4dQOwnPowT1.getD 0 (rnd * 104 + 4 * m + l) := fun l hl => by
      have h := allRange_spec hpow_all (rnd * 104 + 4 * m + l) (Nat.zero_le _) (by omega)
      simp only [g4dSOwnT1PowPred, show (rnd * 104 + 4 * m + l) / 104 = rnd by omega,
        show (rnd * 104 + 4 * m + l) % 104 / 4 = m by omega, show (rnd * 104 + 4 * m + l) % 104 % 4 = l by omega,
        Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
    have hstep := powStepSum_spec (by decide : 112 ≤ 2 ^ 15) true rnd hr g4dOwnRow
      ownMaskAll (fun jp => ownMaskBit1Tree.getD 0 jp) g4dOwnMasks_spec.1 g4dOwnMasks_spec.2.2.2.2.1
      (sOwnT1Get rnd m) (sOwnT1Get rnd (m + 1)) (fun l => g4dQOwnPowT1.getD 0 (rnd * 104 + 4 * m + l))
      hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
    simp only [↓reduceIte] at hstep
    rw [hstep, hp_ev j, pow_succ]; ring

/-! ### `S_sem_t0` and `S_sem_t1` evaluation proofs -/

private def sSemT0All (rnd m l : ℕ) : ℕ :=
  (match rnd with
   | 0 => g4dST0Rnd0 | 1 => g4dST0Rnd1 | 2 => g4dST0Rnd2 | 3 => g4dST0Rnd3 | 4 => g4dST0Rnd4
   | 5 => g4dST0Rnd5 | 6 => g4dST0Rnd6 | 7 => g4dST0Rnd7 | 8 => g4dST0Rnd8 | _ => g4dST0Rnd9).getD 0 (4 * m + l)

private def sSemT1All (rnd m l : ℕ) : ℕ :=
  (match rnd with
   | 0 => g4dST1Rnd0 | 1 => g4dST1Rnd1 | 2 => g4dST1Rnd2 | 3 => g4dST1Rnd3 | 4 => g4dST1Rnd4
   | 5 => g4dST1Rnd5 | 6 => g4dST1Rnd6 | 7 => g4dST1Rnd7 | 8 => g4dST1Rnd8 | _ => g4dST1Rnd9).getD 0 (4 * m + l)

private theorem sSemT0_eval :
    ∀ (rnd : ℕ), rnd < 10 → ∀ (m : ℕ), m < 20 →
      (∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT0All rnd m l) = true) ∧
      (∀ j : Fin 1080, qSlot4 (sSemT0All rnd m) j.val =
        qNatToQM31 (g4dGdetTower (g4dSemLane j.val)) *
          witSemPref (g4dSemRow j.val) rnd * witSemLin 16 (g4dSemRow j.val) rnd ^ m) := by
  have hbase : ∀ (rnd : ℕ), rnd < 10 →
      (∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT0All rnd 0 l) = true) ∧
      (∀ j : Fin 1080, qSlot4 (sSemT0All rnd 0) j.val =
        qNatToQM31 (g4dGdetTower (g4dSemLane j.val)) * witSemPref (g4dSemRow j.val) rnd) := by
    intro rnd; induction rnd with
    | zero =>
      intro _
      have hz : ∀ l, sSemT0All 0 0 l = g4dST0Rnd0.getD 0 l := fun l => by
        unfold sSemT0All; simp
      have hb : ∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (g4dST0Rnd0.getD 0 l) = true ∧
          g4dST0Rnd0.getD 0 l = g4dSemBaseT0 l := fun l hl => by
        have h := allRange_spec g4dST0_base_ok l (Nat.zero_le _) hl
        rw [Bool.and_eq_true, beq_iff_eq] at h; exact h
      refine ⟨fun l hl => by rw [hz l]; exact (hb l hl).1, fun j => ?_⟩
      rw [witSemPref_zero, mul_one]; apply qm31_ext_limb; intro l
      rw [limb_qSlot4, hz l.val]
      rw [(hb l.val l.isLt).2, g4dSemBaseT0,
        slot_packRange_zero (by decide) _ (fun c => (q4Limb_ltP (q4Mul_ltP _ _) l.val).trans (by decide)) j]
      exact q4Limb_cast _ l
    | succ rnd ih =>
      intro hr
      rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
      have hstep_ok : ∀ (tPrev tCur : BTree ℕ) (qPref : List ℕ),
          (∀ l, sSemT0All rnd 0 l = tPrev.getD 0 l) →
          (∀ l, sSemT0All (rnd + 1) 0 l = tCur.getD 0 l) →
          allRange (fun l =>
            let y := tCur.getD 0 l; let q := qPref.getD l 0
            checkSlotBounds32N 1080 g4dHi32_1080 y && checkSlotBounds48N 1080 g4dHi48_1080 q &&
            (bitMulSum (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd)) (semMaskBit1Tree.getD 0 rnd) (semMaskBit0Tree.getD 0 rnd) (fun lp => tPrev.getD 0 lp) l == y + AspisG36.PackedCore.P * q)) 0 4 = true →
          (∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT0All (rnd + 1) 0 l) = true) ∧
          (∀ j : Fin 1080, qSlot4 (sSemT0All (rnd + 1) 0) j.val =
            qNatToQM31 (g4dGdetTower (g4dSemLane j.val)) * witSemPref (g4dSemRow j.val) (rnd + 1)) := by
        intro tPrev tCur qPref hPrev hCur hok
        have hPrevF : sSemT0All rnd 0 = fun lp => tPrev.getD 0 lp := funext hPrev
        have hchk : ∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT0All (rnd + 1) 0 l) = true ∧
            checkSlotBounds48N 1080 g4dHi48_1080 (qPref.getD l 0) = true ∧
            bitMulSum (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd)) (semMaskBit1Tree.getD 0 rnd) (semMaskBit0Tree.getD 0 rnd) (sSemT0All rnd 0) l =
              sSemT0All (rnd + 1) 0 l + AspisG36.PackedCore.P * qPref.getD l 0 := fun l hl => by
          have h := allRange_spec hok l (Nat.zero_le _) hl
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [hCur l, hPrevF]; exact ⟨h.1.1, h.1.2, h.2⟩
        refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
        have hs := bitMulSum_spec (by decide : 1080 ≤ 2 ^ 15) (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd))
          (fun c => bitNat (g4dSemRow c) rnd) (semMaskBit1Tree.getD 0 rnd) (semMaskBit0Tree.getD 0 rnd)
          (g4dSemMasks_spec.2.1 rnd (by omega)) (g4dSemMasks_spec.2.2.1 rnd (by omega))
          (sSemT0All rnd 0) (sSemT0All (rnd + 1) 0) (fun l => qPref.getD l 0)
          hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
        rw [hs, hp_ev j, witSemPref_succ _ rnd (by omega), bitNat_eq_bit, q4Sub_cast, q4One_cast]; ring
      have hr9 : rnd < 9 := by omega
      interval_cases rnd
      · exact hstep_ok g4dST0Rnd0 g4dST0Rnd1 g4dQPrefT0Rnd1 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref1_ok
      · exact hstep_ok g4dST0Rnd1 g4dST0Rnd2 g4dQPrefT0Rnd2 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref2_ok
      · exact hstep_ok g4dST0Rnd2 g4dST0Rnd3 g4dQPrefT0Rnd3 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref3_ok
      · exact hstep_ok g4dST0Rnd3 g4dST0Rnd4 g4dQPrefT0Rnd4 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref4_ok
      · exact hstep_ok g4dST0Rnd4 g4dST0Rnd5 g4dQPrefT0Rnd5 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref5_ok
      · exact hstep_ok g4dST0Rnd5 g4dST0Rnd6 g4dQPrefT0Rnd6 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref6_ok
      · exact hstep_ok g4dST0Rnd6 g4dST0Rnd7 g4dQPrefT0Rnd7 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref7_ok
      · exact hstep_ok g4dST0Rnd7 g4dST0Rnd8 g4dQPrefT0Rnd8 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref8_ok
      · exact hstep_ok g4dST0Rnd8 g4dST0Rnd9 g4dQPrefT0Rnd9 (fun l => by unfold sSemT0All; simp) (fun l => by unfold sSemT0All; simp) g4dST0_pref9_ok
  intro rnd hr
  have hpow_rnd : ∃ qPow : BTree ℕ,
      allRange (fun idx =>
        let m := idx / 4; let l := idx % 4
        let y := sSemT0All rnd (m + 1) l; let q := qPow.getD 0 idx
        checkSlotBounds32N 1080 g4dHi32_1080 y && checkSlotBounds48N 1080 g4dHi48_1080 q &&
        (powStepSum false rnd semMaskAll (fun jp => semMaskBit1Tree.getD 0 jp) (sSemT0All rnd m) l == y + AspisG36.PackedCore.P * q)) 0 76 = true := by
    interval_cases rnd
    · refine ⟨g4dQPowT0Rnd0, ?_⟩; have h := g4dST0_pow0_ok; unfold g4dST0_pow0_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd1, ?_⟩; have h := g4dST0_pow1_ok; unfold g4dST0_pow1_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd2, ?_⟩; have h := g4dST0_pow2_ok; unfold g4dST0_pow2_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd3, ?_⟩; have h := g4dST0_pow3_ok; unfold g4dST0_pow3_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd4, ?_⟩; have h := g4dST0_pow4_ok; unfold g4dST0_pow4_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd5, ?_⟩; have h := g4dST0_pow5_ok; unfold g4dST0_pow5_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd6, ?_⟩; have h := g4dST0_pow6_ok; unfold g4dST0_pow6_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd7, ?_⟩; have h := g4dST0_pow7_ok; unfold g4dST0_pow7_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd8, ?_⟩; have h := g4dST0_pow8_ok; unfold g4dST0_pow8_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT0Rnd9, ?_⟩; have h := g4dST0_pow9_ok; unfold g4dST0_pow9_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  rcases hpow_rnd with ⟨qPow, hpow_ok⟩
  intro m; induction m with
  | zero => intro _; simpa using hbase rnd hr
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
    have hchk : ∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT0All rnd (m + 1) l) = true ∧
        checkSlotBounds48N 1080 g4dHi48_1080 (qPow.getD 0 (4 * m + l)) = true ∧
        powStepSum false rnd semMaskAll (fun jp => semMaskBit1Tree.getD 0 jp) (sSemT0All rnd m) l =
          sSemT0All rnd (m + 1) l + AspisG36.PackedCore.P * qPow.getD 0 (4 * m + l) := fun l hl => by
      have h := allRange_spec hpow_ok (4 * m + l) (Nat.zero_le _) (by omega)
      simp only [show (4 * m + l) / 4 = m by omega, show (4 * m + l) % 4 = l by omega, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
    have hs := powStepSum_spec (by decide : 1080 ≤ 2 ^ 15) false rnd hr g4dSemRow
      semMaskAll (fun jp => semMaskBit1Tree.getD 0 jp) g4dSemMasks_spec.1 g4dSemMasks_spec.2.1
      (sSemT0All rnd m) (sSemT0All rnd (m + 1)) (fun l => qPow.getD 0 (4 * m + l))
      hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [hs, hp_ev j, pow_succ]; ring

private theorem sSemT1_eval :
    ∀ (rnd : ℕ), rnd < 10 → ∀ (m : ℕ), m < 27 →
      (∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT1All rnd m l) = true) ∧
      (∀ j : Fin 1080, qSlot4 (sSemT1All rnd m) j.val =
        qNatToQM31 (g4dNegCompA (g4dSemLane j.val)) *
          witSemPref (g4dSemRow j.val) rnd * witSemLin 27 (g4dSemRow j.val) rnd ^ m) := by
  have hbase : ∀ (rnd : ℕ), rnd < 10 →
      (∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT1All rnd 0 l) = true) ∧
      (∀ j : Fin 1080, qSlot4 (sSemT1All rnd 0) j.val =
        qNatToQM31 (g4dNegCompA (g4dSemLane j.val)) * witSemPref (g4dSemRow j.val) rnd) := by
    intro rnd; induction rnd with
    | zero =>
      intro _
      have hz : ∀ l, sSemT1All 0 0 l = g4dST1Rnd0.getD 0 l := fun l => by
        unfold sSemT1All; simp
      have hb : ∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (g4dST1Rnd0.getD 0 l) = true ∧
          g4dST1Rnd0.getD 0 l = g4dSemBaseT1 l := fun l hl => by
        have h := allRange_spec g4dST1_base_ok l (Nat.zero_le _) hl
        rw [Bool.and_eq_true, beq_iff_eq] at h; exact h
      refine ⟨fun l hl => by rw [hz l]; exact (hb l hl).1, fun j => ?_⟩
      rw [witSemPref_zero, mul_one]; apply qm31_ext_limb; intro l
      rw [limb_qSlot4, hz l.val]
      have hneg_lt : ∀ x : Q4, q4LtP (q4Neg x) := fun x => by
        rcases x with ⟨a, b, c, d⟩
        exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      rw [(hb l.val l.isLt).2, g4dSemBaseT1,
        slot_packRange_zero (by decide) _ (fun c => (q4Limb_ltP (hneg_lt _) l.val).trans (by decide)) j]
      exact q4Limb_cast _ l
    | succ rnd ih =>
      intro hr
      rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
      have hstep_ok : ∀ (tPrev tCur : BTree ℕ) (qPref : List ℕ),
          (∀ l, sSemT1All rnd 0 l = tPrev.getD 0 l) →
          (∀ l, sSemT1All (rnd + 1) 0 l = tCur.getD 0 l) →
          allRange (fun l =>
            let y := tCur.getD 0 l; let q := qPref.getD l 0
            checkSlotBounds32N 1080 g4dHi32_1080 y && checkSlotBounds48N 1080 g4dHi48_1080 q &&
            (bitMulSum (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd)) (semMaskBit1Tree.getD 0 rnd) (semMaskBit0Tree.getD 0 rnd) (fun lp => tPrev.getD 0 lp) l == y + AspisG36.PackedCore.P * q)) 0 4 = true →
          (∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT1All (rnd + 1) 0 l) = true) ∧
          (∀ j : Fin 1080, qSlot4 (sSemT1All (rnd + 1) 0) j.val =
            qNatToQM31 (g4dNegCompA (g4dSemLane j.val)) * witSemPref (g4dSemRow j.val) (rnd + 1)) := by
        intro tPrev tCur qPref hPrev hCur hok
        have hPrevF : sSemT1All rnd 0 = fun lp => tPrev.getD 0 lp := funext hPrev
        have hchk : ∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT1All (rnd + 1) 0 l) = true ∧
            checkSlotBounds48N 1080 g4dHi48_1080 (qPref.getD l 0) = true ∧
            bitMulSum (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd)) (semMaskBit1Tree.getD 0 rnd) (semMaskBit0Tree.getD 0 rnd) (sSemT1All rnd 0) l =
              sSemT1All (rnd + 1) 0 l + AspisG36.PackedCore.P * qPref.getD l 0 := fun l hl => by
          have h := allRange_spec hok l (Nat.zero_le _) hl
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [hCur l, hPrevF]; exact ⟨h.1.1, h.1.2, h.2⟩
        refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
        have hs := bitMulSum_spec (by decide : 1080 ≤ 2 ^ 15) (g4dA0 rnd) (q4Sub q4One (g4dA0 rnd))
          (fun c => bitNat (g4dSemRow c) rnd) (semMaskBit1Tree.getD 0 rnd) (semMaskBit0Tree.getD 0 rnd)
          (g4dSemMasks_spec.2.1 rnd (by omega)) (g4dSemMasks_spec.2.2.1 rnd (by omega))
          (sSemT1All rnd 0) (sSemT1All (rnd + 1) 0) (fun l => qPref.getD l 0)
          hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
        rw [hs, hp_ev j, witSemPref_succ _ rnd (by omega), bitNat_eq_bit, q4Sub_cast, q4One_cast]; ring
      have hr9 : rnd < 9 := by omega
      interval_cases rnd
      · exact hstep_ok g4dST1Rnd0 g4dST1Rnd1 g4dQPrefT1Rnd1 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref1_ok
      · exact hstep_ok g4dST1Rnd1 g4dST1Rnd2 g4dQPrefT1Rnd2 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref2_ok
      · exact hstep_ok g4dST1Rnd2 g4dST1Rnd3 g4dQPrefT1Rnd3 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref3_ok
      · exact hstep_ok g4dST1Rnd3 g4dST1Rnd4 g4dQPrefT1Rnd4 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref4_ok
      · exact hstep_ok g4dST1Rnd4 g4dST1Rnd5 g4dQPrefT1Rnd5 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref5_ok
      · exact hstep_ok g4dST1Rnd5 g4dST1Rnd6 g4dQPrefT1Rnd6 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref6_ok
      · exact hstep_ok g4dST1Rnd6 g4dST1Rnd7 g4dQPrefT1Rnd7 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref7_ok
      · exact hstep_ok g4dST1Rnd7 g4dST1Rnd8 g4dQPrefT1Rnd8 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref8_ok
      · exact hstep_ok g4dST1Rnd8 g4dST1Rnd9 g4dQPrefT1Rnd9 (fun l => by unfold sSemT1All; simp) (fun l => by unfold sSemT1All; simp) g4dST1_pref9_ok
  intro rnd hr
  have hpow_rnd : ∃ qPow : BTree ℕ,
      allRange (fun idx =>
        let m := idx / 4; let l := idx % 4
        let y := sSemT1All rnd (m + 1) l; let q := qPow.getD 0 idx
        checkSlotBounds32N 1080 g4dHi32_1080 y && checkSlotBounds48N 1080 g4dHi48_1080 q &&
        (powStepSum true rnd semMaskAll (fun jp => semMaskBit1Tree.getD 0 jp) (sSemT1All rnd m) l == y + AspisG36.PackedCore.P * q)) 0 104 = true := by
    interval_cases rnd
    · refine ⟨g4dQPowT1Rnd0, ?_⟩; have h := g4dST1_pow0_ok; unfold g4dST1_pow0_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd1, ?_⟩; have h := g4dST1_pow1_ok; unfold g4dST1_pow1_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd2, ?_⟩; have h := g4dST1_pow2_ok; unfold g4dST1_pow2_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd3, ?_⟩; have h := g4dST1_pow3_ok; unfold g4dST1_pow3_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd4, ?_⟩; have h := g4dST1_pow4_ok; unfold g4dST1_pow4_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd5, ?_⟩; have h := g4dST1_pow5_ok; unfold g4dST1_pow5_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd6, ?_⟩; have h := g4dST1_pow6_ok; unfold g4dST1_pow6_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd7, ?_⟩; have h := g4dST1_pow7_ok; unfold g4dST1_pow7_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd8, ?_⟩; have h := g4dST1_pow8_ok; unfold g4dST1_pow8_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
    · refine ⟨g4dQPowT1Rnd9, ?_⟩; have h := g4dST1_pow9_ok; unfold g4dST1_pow9_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  rcases hpow_rnd with ⟨qPow, hpow_ok⟩
  intro m; induction m with
  | zero => intro _; simpa using hbase rnd hr
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨hp_bd, hp_ev⟩
    have hchk : ∀ l < 4, checkSlotBounds32N 1080 g4dHi32_1080 (sSemT1All rnd (m + 1) l) = true ∧
        checkSlotBounds48N 1080 g4dHi48_1080 (qPow.getD 0 (4 * m + l)) = true ∧
        powStepSum true rnd semMaskAll (fun jp => semMaskBit1Tree.getD 0 jp) (sSemT1All rnd m) l =
          sSemT1All rnd (m + 1) l + AspisG36.PackedCore.P * qPow.getD 0 (4 * m + l) := fun l hl => by
      have h := allRange_spec hpow_ok (4 * m + l) (Nat.zero_le _) (by omega)
      simp only [show (4 * m + l) / 4 = m by omega, show (4 * m + l) % 4 = l by omega, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    refine ⟨fun l hl => (hchk l hl).1, fun j => ?_⟩
    have hs := powStepSum_spec (by decide : 1080 ≤ 2 ^ 15) true rnd hr g4dSemRow
      semMaskAll (fun jp => semMaskBit1Tree.getD 0 jp) g4dSemMasks_spec.1 g4dSemMasks_spec.2.1
      (sSemT1All rnd m) (sSemT1All rnd (m + 1)) (fun l => qPow.getD 0 (4 * m + l))
      hp_bd (fun l hl => (hchk l hl).1) (fun l hl => (hchk l hl).2.1) (fun l hl => (hchk l hl).2.2) j
    simp only [↓reduceIte] at hs
    rw [hs, hp_ev j, pow_succ]; ring

/-! ### `qClearedComp56` evaluation helpers & `C_own` / `Y_sem` assembly proofs -/

private theorem pref0Fast_cast : ∀ rnd : ℕ, rnd ≤ 10 → qNatToQM31 (pref0Fast rnd) = witSemPref 0 rnd
  | 0, _ => by rw [pref0Fast, q4One_cast, witSemPref_zero]
  | rnd + 1, hr => by
      rw [pref0Fast, q4Mul_cast, pref0Fast_cast rnd (by omega), witSemPref_succ 0 rnd (by omega)]
      have hb0 : bit 0 rnd = false := by unfold bit; simp
      rw [hb0, if_neg Bool.false_ne_true, q4Sub_cast, q4One_cast, mul_comm]

private theorem s0ValFast_cast (is27 : Bool) (rnd m : ℕ) (hr : rnd < 10) (hm : m < 1024) :
    qNatToQM31 (s0ValFast is27 rnd m) =
      witSemPref 0 rnd * witSemLin (if is27 then 27 else 16) 0 rnd ^ m := by
  unfold s0ValFast
  rw [q4Mul_cast, pref0Fast_cast rnd (by omega), q4PowFast_cast _ m hm, witSemLin_eq is27 0 rnd hr]
  have hsum0 : (∑ off : Fin (9 - rnd),
      if bitNat 0 (rnd + 1 + off.val) then ((semWeightNat (if is27 then 27 else 16) (rnd + 1 + off.val) : ℕ) : QM31) else 0) = 0 := by
    refine Finset.sum_eq_zero fun off _ => ?_
    have : bitNat 0 (rnd + 1 + off.val) = false := by unfold bitNat; simp
    simp [this]
  rw [hsum0, add_zero]

private theorem foldl_add_modP_cast (f : ℕ → ℕ) :
    ∀ (xs : List ℕ) (acc : ℕ),
      ((xs.foldl (fun a j => (a + f j) % AspisG36.PackedCore.P) acc : ℕ) : M31) =
        (acc : M31) + ((xs.map f).sum : M31)
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_modP_cast f xs,
        natCast_modP, Nat.cast_add]; ring

private theorem list_sum_map_range_nat (f : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ j : Fin n, f j.val
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        list_sum_map_range_nat f n, Fin.sum_univ_castSucc]; rfl

private theorem natCast_P_sub_one_qm31 : ((AspisG36.PackedCore.P - 1 : ℕ) : QM31) = -1 := by
  apply qm31_ext_limb; intro l
  fin_cases l <;> decide

private theorem towerNat_cast (k : ℕ) (hk : k < 4) : qNatToQM31 (towerNat k) = tower ⟨k, hk⟩ := by
  interval_cases k <;> rfl

private theorem semTowerNat_cast (lane : ℕ) : qNatToQM31 (semTowerNat lane) = semanticTower lane := by
  unfold semTowerNat semanticTower
  by_cases h27 : lane = 27
  · simp [h27, q4One_cast]
  · simp only [beq_iff_eq, h27, ↓reduceIte]
    exact towerNat_cast _ (Nat.mod_lt _ (by decide))

private theorem g4dGdetTower_cast (ln : ℕ) (hln : ln < 9) :
    qNatToQM31 (g4dGdetTower ln) = qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + ln)) := by
  unfold g4dGdetTower semTowerNat
  rw [ite_eq_right (by simp; omega), q4Mul_cast, show 16 + ln - 16 = ln by omega]
  interval_cases ln <;> rfl

private theorem sem0Q4_cast (lane : ℕ) (row : Fin 1024)
    (hl : lane = 28 ∨ lane = 27 ∨ (16 ≤ lane ∧ lane < 25)) :
    qNatToQM31 (sem0Q4 lane row.val) = qEval56 witY0 (qSemantics56 lane row.val 0) := by
  have hnon28 : ∀ (lane : ℕ), lane ≠ 28 → (lane = 27 ∨ (16 ≤ lane ∧ lane < 25)) →
      qNatToQM31 (sem0Q4 lane row.val) = qEval56 witY0 (qSemantics56 lane row.val 0) := by
    intro lane hne28 hln
    unfold sem0Q4 qSemantics56
    rw [ite_eq_right (by simp [hne28]), ite_eq_right hne28]
    simp only [Fin.val_zero, ↓reduceIte]
    rw [map_mul, map_add, map_pow, map_sum, q4Scale_cast, qEval56_qSemTower56, semTowerNat_cast lane]
    congr 1
    have hexp : expNat lane = exponent lane := by
      rcases hln with rfl | ⟨h1, h2⟩
      · rfl
      · interval_cases lane <;> rfl
    have hfold_eq : (List.range 10).foldl (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0 =
        (List.range 10).foldl (fun acc j => (acc + if bitNat row.val j then semWeightNat lane j else 0) % AspisG36.PackedCore.P) 0 := by
      have hgen : ∀ (xs : List ℕ) (acc : ℕ), acc < AspisG36.PackedCore.P →
          xs.foldl (fun a j => if bitNat row.val j then (a + semWeightNat lane j) % AspisG36.PackedCore.P else a) acc =
          xs.foldl (fun a j => (a + if bitNat row.val j then semWeightNat lane j else 0) % AspisG36.PackedCore.P) acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro acc hacc; simp only [List.foldl_cons]
          by_cases hb : bitNat row.val x = true
          · simp only [hb, ↓reduceIte]; exact ih _ (Nat.mod_lt _ (by decide))
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt hacc]; exact ih _ hacc
      exact hgen _ 0 (by decide)
    have hnatCast_qm31 : ∀ a b : ℕ, ((a : M31) = (b : M31)) → (a : QM31) = (b : QM31) := by
      intro a b h; apply qm31_ext_limb; intro l
      fin_cases l <;> simp [limb, h]
    have hsum_m31 : (((List.range 10).foldl (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0 : ℕ) : M31) =
        ∑ j : Fin 10, if bit row.val j.val then (semWeightNat lane j.val : M31) else 0 := by
      rw [hfold_eq, foldl_add_modP_cast, Nat.cast_zero, zero_add, list_sum_map_range_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [bitNat_eq_bit]; split_ifs <;> simp
    have hsum_qm31 : (((List.range 10).foldl (fun acc j => if bitNat row.val j then (acc + semWeightNat lane j) % AspisG36.PackedCore.P else acc) 0 : ℕ) : QM31) =
        ∑ j : Fin 10, qEval56 witY0 (if bit row.val j.val then qSemWeight56 lane j.val else 0) := by
      apply qm31_ext_limb; intro l
      have hls : ∀ {ι : Type} (s : Finset ι) (g : ι → QM31), limb (∑ x ∈ s, g x) l = ∑ x ∈ s, limb (g x) l := by
        intro ι s g; induction s using Finset.induction_on with
        | empty => fin_cases l <;> rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; fin_cases l <;> rfl
      rw [hls]
      have hwt_l : ∀ j : Fin 10, limb (qEval56 witY0 (if bit row.val j.val then qSemWeight56 lane j.val else 0)) l =
          if l.val = 0 then (if bit row.val j.val then (semWeightNat lane j.val : M31) else 0) else 0 := fun j => by
        have hw : qEval56 witY0 (qSemWeight56 lane j.val) = ((semWeightNat lane j.val : ℕ) : QM31) := by
          unfold qSemWeight56 semWeightNat
          by_cases h27 : lane = 27 <;> simp [h27, map_add, map_mul, map_ofNat, map_natCast]
        by_cases hb : bit row.val j.val = true
        · simp only [hb, ↓reduceIte, hw]; fin_cases l <;> simp [limb]
        · simp only [hb, ↓reduceIte, map_zero]; fin_cases l <;> rfl
      rw [Finset.sum_congr rfl fun j _ => hwt_l j]
      fin_cases l <;> simp [limb, hsum_m31]
    have hmod_qm : ∀ u : ℕ, ((u % AspisG36.PackedCore.P : ℕ) : QM31) = (u : QM31) := fun u =>
      hnatCast_qm31 _ _ (natCast_modP u)
    have hpow_qm : ∀ b e : ℕ, ((powP b e : ℕ) : QM31) = (b : QM31) ^ e := fun b e => by
      apply qm31_ext_limb; intro l
      have h1 := powP_cast b e
      have hbp : ∀ n : ℕ, limb ((b : QM31) ^ n) l = if l.val = 0 then (b : M31) ^ n else 0 := by
        intro n; induction n with
        | zero => fin_cases l <;> rfl
        | succ n ih =>
          rw [pow_succ, pow_succ]
          have hmul_b : ∀ x : QM31, limb (x * (b : QM31)) l = limb x l * (b : M31) := by
            intro x; fin_cases l <;> simp [limb, mul_comm]
          rw [hmul_b, ih]; split_ifs <;> simp
      rw [hbp]; fin_cases l <;> simp [limb, h1]
    rw [hmod_qm, Nat.cast_add, hpow_qm, hexp, hsum_qm31]
    congr 1; by_cases h27 : lane = 27 <;> simp [h27]
  rcases hl with rfl | rfl | ⟨h16, h25⟩
  · unfold sem0Q4 qSemantics56
    simp only [beq_self_eq_true, ↓reduceIte, Fin.val_zero, map_sum]
    have hsum : ∑ j : Fin 56, qEval56 witY0 (if tau j.val = row.val then
          if j.val % 28 = 0 then (1024 : Chal56Poly) else (512 : Chal56Poly) else 0) =
        if g4dInvTau row.val < 56 then
          if g4dInvTau row.val % 28 = 0 then (1024 : QM31) else (512 : QM31) else 0 := by
      have htau := tau_invTauNat row
      have htau2 : tau (g4dInvTau row.val) = row.val := htau.2
      by_cases h56 : g4dInvTau row.val < 56
      · rw [ite_eq_left h56, Finset.sum_eq_single ⟨g4dInvTau row.val, h56⟩]
        · rw [ite_eq_left htau2]; split_ifs <;> simp [map_ofNat]
        · intro j _ hjne
          have hnt : tau j.val ≠ row.val := by
            intro heq; apply hjne; apply Fin.ext
            have hall : allRange (fun a => allRange (fun b => (tau a == tau b) → a == b) 0 56) 0 56 = true := by decide
            have h1 := allRange_spec (allRange_spec hall j.val (Nat.zero_le _) j.isLt) (g4dInvTau row.val) (Nat.zero_le _) h56
            have h2 : tau j.val = tau (g4dInvTau row.val) := heq.trans htau.2.symm
            rw [h2] at h1; simpa [beq_iff_eq] using h1
          simp [hnt]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right h56]; refine Finset.sum_eq_zero fun j _ => ?_
        have hnt : tau j.val ≠ row.val := by
          intro heq
          have hall : allRange (fun a => g4dInvTau (tau a) == a) 0 56 = true := by decide
          have h1 := beq_iff_eq.mp (allRange_spec hall j.val (Nat.zero_le _) j.isLt)
          rw [heq] at h1; omega
        simp [hnt]
    rw [hsum]
    by_cases h56 : g4dInvTau row.val < 56
    · simp only [h56, ↓reduceIte]
      by_cases h28 : g4dInvTau row.val % 28 = 0
      · simp only [h28, beq_self_eq_true, ↓reduceIte]; rfl
      · simp only [h28, beq_false_of_ne h28, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [h56, ↓reduceIte, q4Zero_cast]
  · exact hnon28 27 (by decide) (Or.inl rfl)
  · exact hnon28 lane (by omega) (Or.inr ⟨h16, h25⟩)

private theorem clearedComp0Limb_cast (ln : Fin 10) (hln : ln.val < 9) (row : Fin 1024) (l : Fin 4) :
    ((clearedComp0Limb ln.val row.val l.val : ℕ) : M31) =
      limb (qEval56 witY0 (qClearedComp56 ln row 0)) l := by
  unfold clearedComp0Limb qClearedComp56
  rw [q4Limb_cast]
  apply congrArg (fun x => limb x l)
  rw [q4Sub_cast, q4Sub_cast, q4Mul_cast, q4Mul_cast, q4Mul_cast, map_sub, map_sub, map_mul, map_mul, map_mul]
  have hgam := witGamma_consts_cast
  rw [hgam.1, (hgam.2 ln hln).1, (hgam.2 ln hln).2]
  have hbal : ∀ (lane : ℕ), lane = 28 ∨ lane = 27 ∨ (16 ≤ lane ∧ lane < 25) →
      qNatToQM31 (balSem0Q4 lane row.val) = qEval56 witY0 (qBalSem56 lane row 0) := by
    intro lane hl; unfold balSem0Q4 qBalSem56
    rw [isInactNat_iff_not_active row]
    split_ifs
    · have h0 : qNatToQM31 (sem0Q4 lane 0) = qEval56 witY0 (qSemantics56 lane 0 0) := sem0Q4_cast lane 0 hl
      rw [q4Sub_cast, map_sub, sem0Q4_cast lane row hl, h0]
    · exact sem0Q4_cast lane row hl
  rw [hbal (16 + ln.val) (Or.inr (Or.inr ⟨by omega, by omega⟩)), hbal 27 (Or.inr (Or.inl rfl)), hbal 28 (Or.inl rfl)]
  rfl

private theorem lane28ValNat_cast (c4 : Fin 270) (hc4 : 1 ≤ c4.val) (row : Fin 1024) :
    ((lane28ValNat c4.val row.val : ℕ) : QM31) = qEval56 witY0 (qBalSem56 28 row ⟨c4.val, by omega⟩) := by
  have hsem28 : ∀ (r : Fin 1024),
      qEval56 witY0 (qSemantics56 28 r.val ⟨c4.val, by omega⟩) = ((lane28ValNat c4.val r.val : ℕ) : QM31) := by
    intro r
    unfold qSemantics56 lane28ValNat
    simp only [↓reduceIte, show c4.val ≠ 0 by omega, map_sum]
    have htau := tau_invTauNat r
    have htau2 : tau (g4dInvTau r.val) = r.val := htau.2
    by_cases h56 : g4dInvTau r.val < 56
    · rw [ite_eq_left h56, Finset.sum_eq_single ⟨g4dInvTau r.val, h56⟩]
      · rw [ite_eq_left htau2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        split_ifs <;> simp [map_ofNat]
      · intro j _ hjne
        have hnt : tau j.val ≠ r.val := by
          intro heq; apply hjne; apply Fin.ext
          have hall : allRange (fun a => allRange (fun b => (tau a == tau b) → a == b) 0 56) 0 56 = true := by decide
          have h1 := allRange_spec (allRange_spec hall j.val (Nat.zero_le _) j.isLt) (g4dInvTau r.val) (Nat.zero_le _) h56
          have h2 : tau j.val = tau (g4dInvTau r.val) := heq.trans htau.2.symm
          rw [h2] at h1; simpa [beq_iff_eq] using h1
        simp [hnt]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h56]; simp only [Nat.cast_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnt : tau j.val ≠ r.val := by
        intro heq
        have hall : allRange (fun a => g4dInvTau (tau a) == a) 0 56 = true := by decide
        have h1 := beq_iff_eq.mp (allRange_spec hall j.val (Nat.zero_le _) j.isLt)
        rw [heq] at h1; omega
      simp [hnt]
  unfold qBalSem56
  have h0 : lane28ValNat c4.val 0 = 0 := by unfold lane28ValNat g4dInvTau; simp
  have h0s : qEval56 witY0 (qSemantics56 28 0 ⟨c4.val, by omega⟩) = ((lane28ValNat c4.val 0 : ℕ) : QM31) := hsem28 0
  split_ifs
  · rw [map_sub, hsem28 row, h0s, h0, Nat.cast_zero, sub_zero]
  · rw [hsem28 row]

private theorem clearedLane28Limb_cast (ln : Fin 10) (hln : ln.val < 9) (c4 : Fin 270) (hc4 : 1 ≤ c4.val)
    (row : Fin 1024) (l : Fin 4) :
    ((clearedLane28Limb ln.val c4.val row.val l.val : ℕ) : M31) =
      limb (-qEval56 witY0 (qCompNumB56 ln) * qEval56 witY0 (qBalSem56 28 row ⟨c4.val, by omega⟩)) l := by
  rw [← lane28ValNat_cast c4 hc4 row, (witGamma_consts_cast.2 ln hln).2]
  unfold clearedLane28Limb g4dNegCompB
  by_cases hv : lane28ValNat c4.val row.val = 0
  · simp only [hv, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero]; fin_cases l <;> rfl
  · rw [ite_eq_right (by simp [hv]), q4Limb_cast, q4Scale_cast, q4Neg_cast]
    apply congrArg (fun x => limb x l); ring

private theorem lane28ValNat_zero_of_lt217 (c4 row : ℕ) (h : c4 < 217) : lane28ValNat c4 row = 0 := by
  unfold lane28ValNat
  dsimp only
  split_ifs with h56 hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; omega
  · rfl
  · rfl

private theorem qSemantics56_nonzero_eval (lane : ℕ) (row : ℕ) (c4 : Fin 270) (hc4 : 1 ≤ c4.val)
    (hl : lane = 27 ∨ (16 ≤ lane ∧ lane < 25)) :
    let rnd := (c4.val - 1) / 27
    let k := (c4.val - 1) % 27 + 1
    let e := expNat lane
    let w := semWeightNat lane rnd
    let is27 := lane == 27
    qEval56 witY0 (qSemantics56 lane row ⟨c4.val, by omega⟩) =
      qNatToQM31 (semTowerNat lane) * witSemPref row rnd *
        ((if k ≤ e ∧ !bitNat row rnd then
            ((mulP (chooseFast e k % AspisG36.PackedCore.P) (powP w k) : ℕ) : QM31) * witSemLin lane row rnd ^ (e - k)
          else 0) +
         (if k - 1 ≤ e then
            (if bitNat row rnd then ((mulP (chooseFast e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1)) : ℕ) : QM31)
             else ((negP (mulP (chooseFast e (k - 1) % AspisG36.PackedCore.P) (powP w (k - 1))) : ℕ) : QM31)) *
              witSemLin lane row rnd ^ (e - (k - 1))
          else 0) +
         (if is27 && k == 1 then
            (if bitNat row rnd then (1 : QM31) else ((AspisG36.PackedCore.P - 1 : ℕ) : QM31))
          else 0)) := by
  have hne28 : lane ≠ 28 := by rcases hl with rfl | ⟨_, _⟩ <;> omega
  have hexp : expNat lane = exponent lane := by
    rcases hl with rfl | ⟨h1, h2⟩
    · rfl
    · interval_cases lane <;> rfl
  have htw : qNatToQM31 (semTowerNat lane) = semanticTower lane := semTowerNat_cast lane
  have hnatCast_qm31 : ∀ a b : ℕ, ((a : M31) = (b : M31)) → (a : QM31) = (b : QM31) := by
    intro a b h; apply qm31_ext_limb; intro l; fin_cases l <;> simp [limb, h]
  have hmul_qm : ∀ a b : ℕ, ((mulP a b : ℕ) : QM31) = (a : QM31) * (b : QM31) := fun a b => by
    apply qm31_ext_limb; intro l
    have h1 := mulP_cast a b
    fin_cases l <;> simp [limb, h1]
  have hneg_qm : ∀ a : ℕ, ((negP a : ℕ) : QM31) = -(a : QM31) := fun a => by
    apply qm31_ext_limb; intro l
    have h1 := negP_cast a
    fin_cases l <;> simp [limb, h1]
  have hP1 : ((AspisG36.PackedCore.P - 1 : ℕ) : QM31) = -1 := natCast_P_sub_one_qm31
  have hpow_qm : ∀ b n : ℕ, ((powP b n : ℕ) : QM31) = (b : QM31) ^ n := fun b n => by
    apply qm31_ext_limb; intro l
    have h1 := powP_cast b n
    have hbp : ∀ m : ℕ, limb ((b : QM31) ^ m) l = if l.val = 0 then (b : M31) ^ m else 0 := by
      intro m; induction m with
      | zero => fin_cases l <;> rfl
      | succ m ih =>
        rw [pow_succ, pow_succ]
        have hm : ∀ x : QM31, limb (x * (b : QM31)) l = limb x l * (b : M31) := fun x => by
          fin_cases l <;> simp [limb, mul_comm]
        rw [hm, ih]; split_ifs <;> simp
    rw [hbp]; fin_cases l <;> simp [limb, h1]
  have hpc : ∀ (rnd kk : ℕ),
      qEval56 witY0 (qPolyCoeff56 lane row rnd kk) =
        (if kk ≤ expNat lane then
          ((mulP (chooseFast (expNat lane) kk % AspisG36.PackedCore.P) (powP (semWeightNat lane rnd) kk) : ℕ) : QM31) *
            witSemLin lane row rnd ^ (expNat lane - kk)
        else 0) + if lane = 27 ∧ kk = 0 then 1 else 0 := by
    intro rnd kk; unfold qPolyCoeff56
    rw [map_add, hexp]; congr 1
    · split_ifs
      · rw [map_mul, map_mul, map_pow, map_pow, map_natCast, hmul_qm,
          hnatCast_qm31 _ _ (natCast_modP _), chooseFast_eq, hpow_qm]
        have hwt : qEval56 witY0 (qSemWeight56 lane rnd) = ((semWeightNat lane rnd : ℕ) : QM31) := by
          unfold qSemWeight56 semWeightNat
          by_cases h27 : lane = 27 <;> simp [h27, map_add, map_mul, map_ofNat, map_natCast]
        rw [hwt]; unfold witSemLin; ring
      · exact map_zero _
    · split_ifs <;> simp
  dsimp only
  unfold qSemantics56
  rw [ite_eq_right hne28, ite_eq_right (by omega : c4.val ≠ 0)]
  rw [map_mul, map_mul, map_add, qEval56_qSemTower56, ← htw]
  change witSemPref row _ * qNatToQM31 (semTowerNat lane) * _ = _
  rw [mul_comm (witSemPref row _)]
  congr 1
  set rnd := (c4.val - 1) / 27
  set k := (c4.val - 1) % 27 + 1
  have hk_ne0 : k ≠ 0 := by omega
  have hkm1_eq0 : k - 1 = 0 ↔ k = 1 := by omega
  rw [← bitNat_eq_bit]
  cases hb : bitNat row rnd
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, and_true, map_neg, hpc,
      show ¬ (lane = 27 ∧ k = 0) by omega, hkm1_eq0, hneg_qm, hP1]
    by_cases h27k : (lane == 27) && (k == 1)
    · have h27k' : lane = 27 ∧ k = 1 := by simpa [Bool.and_eq_true, beq_iff_eq] using h27k
      rw [ite_eq_left h27k, ite_eq_left h27k']; split_ifs <;> ring
    · have h27k' : ¬ (lane = 27 ∧ k = 1) := by simpa [Bool.and_eq_true, beq_iff_eq] using h27k
      rw [ite_eq_right h27k, ite_eq_right h27k']; split_ifs <;> ring
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, and_false, zero_add, map_zero, hpc, hkm1_eq0]
    by_cases h27k : (lane == 27) && (k == 1)
    · have h27k' : lane = 27 ∧ k = 1 := by simpa [Bool.and_eq_true, beq_iff_eq] using h27k
      rw [ite_eq_left h27k, ite_eq_left h27k']
    · have h27k' : ¬ (lane = 27 ∧ k = 1) := by simpa [Bool.and_eq_true, beq_iff_eq] using h27k
      rw [ite_eq_right h27k, ite_eq_right h27k']

private theorem r0ClearedNegQ4_cast (ln : Fin 10) (hln : ln.val < 9) (c4 : Fin 270) (hc4 : 1 ≤ c4.val) :
    let rnd := (c4.val - 1) / 27
    let k := (c4.val - 1) % 27 + 1
    qNatToQM31 (r0ClearedNegQ4 ln.val rnd k) =
      -(qEval56 witY0 (qGammaDet56 * qSemantics56 (16 + ln.val) 0 ⟨c4.val, by omega⟩) -
        qEval56 witY0 (qCompNumA56 ln * qSemantics56 27 0 ⟨c4.val, by omega⟩)) := by
  set rnd := (c4.val - 1) / 27
  set k := (c4.val - 1) % 27 + 1
  have hrnd10 : rnd < 10 := by omega
  have heL : expNat (16 + ln.val) ≤ 19 := by
    have hlt := ln.isLt; interval_cases hlv : ln.val <;> decide
  have hb0 : bitNat 0 rnd = false := by unfold bitNat; simp
  have hneg_qm : ∀ a : ℕ, ((negP a : ℕ) : QM31) = -(a : QM31) := fun a => by
    apply qm31_ext_limb; intro l; have h1 := negP_cast a; fin_cases l <;> simp [limb, h1]
  have hP1 : ((AspisG36.PackedCore.P - 1 : ℕ) : QM31) = -1 := natCast_P_sub_one_qm31
  have hr0_lane : ∀ (is27 : Bool) (lane : ℕ), lane = (if is27 then 27 else 16 + ln.val) →
      qNatToQM31 (semTowerNat lane) * qNatToQM31 (r0LaneQ4 is27 (expNat lane) rnd k) =
        qEval56 witY0 (qSemantics56 lane 0 ⟨c4.val, by omega⟩) := by
    intro is27 lane hlane
    have hl : lane = 27 ∨ (16 ≤ lane ∧ lane < 25) := by
      cases is27 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlane
      · right; omega
      · left; omega
    have hsem := qSemantics56_nonzero_eval lane 0 c4 hc4 hl
    dsimp only at hsem
    have hrnd_def : (c4.val - 1) / 27 = rnd := rfl
    have hk_def : (c4.val - 1) % 27 + 1 = k := rfl
    rw [hrnd_def, hk_def] at hsem
    rw [hsem, hb0]
    have hlin : witSemLin lane 0 rnd = witSemLin (if is27 then 27 else 16) 0 rnd := by
      cases is27 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlane ⊢
      · rw [hlane]; exact witSemLin_lane_eq ln.val 0 rnd hln
      · rw [hlane]
    have hwt : semWeightNat lane rnd = semWeightNat (if is27 then 27 else 16) rnd := by
      cases is27 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlane ⊢
      · unfold semWeightNat; simp [hlane, show 16 + ln.val ≠ 27 by omega]
      · rw [hlane]
    have he_lt : expNat lane < 1024 := by
      cases is27 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlane
      · rw [hlane]; omega
      · rw [hlane]; decide
    have his27 : (lane == 27) = is27 := by
      cases is27 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlane
      · rw [hlane]; exact beq_false_of_ne (by omega)
      · rw [hlane]; rfl
    unfold r0LaneQ4; dsimp only
    rw [hlin, hwt, his27]
    simp only [Bool.not_false, and_true, Bool.false_eq_true, ↓reduceIte, hneg_qm, hP1]
    have hs0a := s0ValFast_cast is27 rnd (expNat lane - k) hrnd10 (by omega)
    have hs0b := s0ValFast_cast is27 rnd (expNat lane - (k - 1)) hrnd10 (by omega)
    have hs00 := s0ValFast_cast true rnd 0 hrnd10 (by decide)
    by_cases h1 : k ≤ expNat lane <;> by_cases h2 : k - 1 ≤ expNat lane <;> cases h3 : (is27 && (k == 1))
    all_goals
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, q4Sub_cast, q4Scale_cast, q4Zero_cast, hs0a, hs0b]
      try (have his : is27 = true := (Bool.and_eq_true _ _ |>.mp h3).1; subst his; rw [hs00, pow_zero, mul_one])
      ring
  have hgt : qNatToQM31 (g4dGdetTower ln.val) = qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + ln.val)) :=
    g4dGdetTower_cast ln.val hln
  have htw27 : qNatToQM31 (semTowerNat 27) = 1 := rfl
  dsimp only
  unfold r0ClearedNegQ4 g4dNegCompA
  rw [q4Neg_cast, q4Add_cast, q4Mul_cast, q4Mul_cast, q4Neg_cast, hgt, mul_assoc,
    hr0_lane false (16 + ln.val) rfl,
    show qNatToQM31 (r0LaneQ4 true 26 rnd k) = qNatToQM31 (semTowerNat 27) * qNatToQM31 (r0LaneQ4 true (expNat 27) rnd k) by rw [htw27, one_mul]; rfl,
    hr0_lane true 27 rfl]
  have hgam := witGamma_consts_cast
  rw [map_mul, map_mul, hgam.1, (hgam.2 ln hln).1]; ring

/-! ### `C_own` evaluation bridge (`g4dCOwnLn_eval`) -/

private def g4dCOwnTreeOf (ln : ℕ) : BTree ℕ :=
  match ln with
  | 0 => g4dCOwnLn0 | 1 => g4dCOwnLn1 | 2 => g4dCOwnLn2
  | 3 => g4dCOwnLn3 | 4 => g4dCOwnLn4 | 5 => g4dCOwnLn5
  | 6 => g4dCOwnLn6 | 7 => g4dCOwnLn7 | _ => g4dCOwnLn8

private theorem g4dCOwnLn_checks (ln : Fin 9) :
    let d := g4dLaneDim ln.val
    (∀ l < 4, checkSlotBounds32N d (hiMaskFast d 32) ((g4dCOwnTreeOf ln.val).getD 0 l) = true ∧
      (g4dCOwnTreeOf ln.val).getD 0 l = ownC0Pack ln.val d l) ∧
    (∀ off < 1076, ∃ q : ℕ,
      checkSlotBounds32N d (hiMaskFast d 32) ((g4dCOwnTreeOf ln.val).getD 0 (4 + off)) = true ∧
      checkSlotBounds48N d (hiMaskFast d 48) q = true ∧
      asmCOwnRowSum sOwnT0Get sOwnT1Get ln.val d ((4 + off) / 4) ((4 + off) % 4) =
        (g4dCOwnTreeOf ln.val).getD 0 (4 + off) + AspisG36.PackedCore.P * q) := by
  have helper : ∀ (lnN d : ℕ) (cTree qTree : BTree ℕ),
      allRange (fun l => let y := cTree.getD 0 l; checkSlotBounds32N d (hiMaskFast d 32) y && (y == ownC0Pack lnN d l)) 0 4 = true →
      allRange (fun off => let coord := 4 + off; let y := cTree.getD 0 coord; let q := qTree.getD 0 off
        checkSlotBounds32N d (hiMaskFast d 32) y && checkSlotBounds48N d (hiMaskFast d 48) q &&
        (asmCOwnRowSum sOwnT0Get sOwnT1Get lnN d (coord / 4) (coord % 4) == y + AspisG36.PackedCore.P * q)) 0 1076 = true →
      (∀ l < 4, checkSlotBounds32N d (hiMaskFast d 32) (cTree.getD 0 l) = true ∧ cTree.getD 0 l = ownC0Pack lnN d l) ∧
      (∀ off < 1076, ∃ q : ℕ,
        checkSlotBounds32N d (hiMaskFast d 32) (cTree.getD 0 (4 + off)) = true ∧
        checkSlotBounds48N d (hiMaskFast d 48) q = true ∧
        asmCOwnRowSum sOwnT0Get sOwnT1Get lnN d ((4 + off) / 4) ((4 + off) % 4) =
          cTree.getD 0 (4 + off) + AspisG36.PackedCore.P * q) := by
    intro lnN d cTree qTree hc0 hall
    refine ⟨fun l hl => ?_, fun off hoff => ⟨qTree.getD 0 off, ?_⟩⟩
    · have h := allRange_spec hc0 l (Nat.zero_le _) hl; simpa [Bool.and_eq_true, beq_iff_eq] using h
    · have h := allRange_spec hall off (Nat.zero_le _) hoff
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  fin_cases ln
  · refine helper 0 112 g4dCOwnLn0 g4dQCOwnLn0 g4dCOwnLn0_c0_ok ?_
    have h := g4dCOwnLn0_ok; unfold g4dCOwnLn0_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 1 112 g4dCOwnLn1 g4dQCOwnLn1 g4dCOwnLn1_c0_ok ?_
    have h := g4dCOwnLn1_ok; unfold g4dCOwnLn1_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 2 112 g4dCOwnLn2 g4dQCOwnLn2 g4dCOwnLn2_c0_ok ?_
    have h := g4dCOwnLn2_ok; unfold g4dCOwnLn2_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 3 112 g4dCOwnLn3 g4dQCOwnLn3 g4dCOwnLn3_c0_ok ?_
    have h := g4dCOwnLn3_ok; unfold g4dCOwnLn3_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 4 68 g4dCOwnLn4 g4dQCOwnLn4 g4dCOwnLn4_c0_ok ?_
    have h := g4dCOwnLn4_ok; unfold g4dCOwnLn4_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 5 68 g4dCOwnLn5 g4dQCOwnLn5 g4dCOwnLn5_c0_ok ?_
    have h := g4dCOwnLn5_ok; unfold g4dCOwnLn5_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 6 68 g4dCOwnLn6 g4dQCOwnLn6 g4dCOwnLn6_c0_ok ?_
    have h := g4dCOwnLn6_ok; unfold g4dCOwnLn6_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 7 46 g4dCOwnLn7 g4dQCOwnLn7 g4dCOwnLn7_c0_ok ?_
    have h := g4dCOwnLn7_ok; unfold g4dCOwnLn7_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 8 46 g4dCOwnLn8 g4dQCOwnLn8 g4dCOwnLn8_c0_ok ?_
    have h := g4dCOwnLn8_ok; unfold g4dCOwnLn8_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h

private theorem g4dCOwnLn_eval (ln : Fin 9) (coord : Fin 1080) :
    let d := g4dLaneDim ln.val
    checkSlotBounds32N d (hiMaskFast d 32) ((g4dCOwnTreeOf ln.val).getD 0 coord.val) = true ∧
    ∀ (p : Fin d),
      ((slot ((g4dCOwnTreeOf ln.val).getD 0 coord.val) p.val : ℕ) : M31) =
        limb (qEval56 witY0 (qClearedComp56 ⟨ln.val, by omega⟩
          ⟨g4dOwnRow p.val, g4dOwnRow_lt_1024 p.val (lt_of_lt_of_le p.isLt (g4dLaneDim_le_112 ln.val))⟩
          ⟨coord.val / 4, by omega⟩)) ⟨coord.val % 4, by omega⟩ := by
  set d := g4dLaneDim ln.val
  have hd_vals : d = 46 ∨ d = 68 ∨ d = 112 := by unfold d g4dLaneDim; fin_cases ln <;> decide
  have hd112 : d ≤ 112 := by rcases hd_vals with h | h | h <;> omega
  rcases g4dCOwnLn_checks ln with ⟨hc0, hrest⟩
  have hloMask : ownMaskLo d = selectMaskFast d (fun _ => true) := by
    rcases hd_vals with hd | hd | hd <;> simp [ownMaskLo, hd, g4dOwnMasks_spec.1, g4dOwnMasks_spec.2.1, g4dOwnMasks_spec.2.2.1]
  by_cases hlt4 : coord.val < 4
  · rcases hc0 coord.val hlt4 with ⟨hbd, heq⟩
    refine ⟨hbd, fun p => ?_⟩
    rw [heq, ownC0Pack, slot_packRange_zero (by omega) _ (fun c => by
      unfold clearedComp0Limb; exact (q4Limb_ltP (q4Sub_ltP _ _) _).trans (by decide)) p]
    have hdiv : (⟨coord.val / 4, by omega⟩ : Fin 270) = 0 := Fin.ext (by dsimp; omega)
    have hmod : (⟨coord.val % 4, by omega⟩ : Fin 4) = ⟨coord.val, hlt4⟩ := Fin.ext (by dsimp; omega)
    rw [hdiv, hmod]
    exact clearedComp0Limb_cast ⟨ln.val, by omega⟩ ln.isLt
      ⟨g4dOwnRow p.val, g4dOwnRow_lt_1024 p.val (lt_of_lt_of_le p.isLt (g4dLaneDim_le_112 ln.val))⟩
      ⟨coord.val, hlt4⟩
  · rcases hrest (coord.val - 4) (by omega) with ⟨q, hbd, hqbd, hsum_eq⟩
    have hc_eq : 4 + (coord.val - 4) = coord.val := by omega
    rw [hc_eq] at hbd hsum_eq
    refine ⟨hbd, fun p => ?_⟩
    set c4 : Fin 270 := ⟨coord.val / 4, by omega⟩
    set lF : Fin 4 := ⟨coord.val % 4, by omega⟩
    set rnd := (c4.val - 1) / 27
    set k := (c4.val - 1) % 27 + 1
    have hrnd10 : rnd < 10 := by omega
    have he := expNat (16 + ln.val)
    have he19 : expNat (16 + ln.val) ≤ 19 := by fin_cases ln <;> decide
    have hland_d : ∀ (x : ℕ) (pred : ℕ → Bool),
        checkSlotBounds32N 112 g4dHi32_112 x = true →
        x &&& (selectMaskFast 112 pred &&& ownMaskLo d) =
          packFin (fun i : Fin d => if pred i.val then slot x i.val else 0) := by
      intro x pred hx
      have hxb := bounds32N_spec (by decide : 112 < 65536) hx
      have htop : (x &&& (selectMaskFast 112 pred &&& ownMaskLo d)) >>> (80 * d) = 0 := by
        apply Nat.eq_of_testBit_eq; intro b
        simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_zero]
        have hlo : (ownMaskLo d).testBit (80 * d + b) = false := by
          rw [hloMask, selectMaskFast_eq (by omega)]
          have hlt := packFin_lt (n := d) (fun _ : Fin d => SLOT_MASK) (fun _ => by decide)
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlo]
      rw [← packFin_slot _ htop]
      congr 1; ext i
      have h1 : slot (x &&& (selectMaskFast 112 pred &&& ownMaskLo d)) i.val =
          slot ((x &&& selectMaskFast 112 pred) &&& ownMaskLo d) i.val := by
        congr 1; rw [Nat.and_assoc]
      rw [h1, hloMask, selectMaskFast_eq (n := d) (by omega), slot_land_selectMask]
      simp only [↓reduceIte]
      rw [selectMaskFast_eq (by decide), slot_land_selectMask (j := ⟨i.val, by omega⟩)]
    have htermQ4_pack : ∀ (z : Q4) (sGet : ℕ → ℕ → ℕ → ℕ) (mIdx : ℕ) (pred : ℕ → Bool)
        (hsbd : ∀ lp < 4, checkSlotBounds32N 112 g4dHi32_112 (sGet rnd mIdx lp) = true),
        sumRange (fun lp => let c := qMulCoeff z lF.val lp; if c == 0 then 0 else c * (sGet rnd mIdx lp &&& (selectMaskFast 112 pred &&& ownMaskLo d))) 0 4 =
          packFin (fun i : Fin d => ∑ lp : Fin 4, qMulCoeff z lF.val lp.val * (if pred i.val then slot (sGet rnd mIdx lp.val) i.val else 0)) := by
      intro z sGet mIdx pred hsbd
      rw [sumRange_eq_fin _ 0 4 (by decide), ← packFin_sum]
      refine Finset.sum_congr rfl fun lp _ => ?_
      simp only [Nat.zero_add]
      have hite : (if qMulCoeff z lF.val lp.val == 0 then 0 else qMulCoeff z lF.val lp.val * (sGet rnd mIdx lp.val &&& (selectMaskFast 112 pred &&& ownMaskLo d))) =
          qMulCoeff z lF.val lp.val * (sGet rnd mIdx lp.val &&& (selectMaskFast 112 pred &&& ownMaskLo d)) := by
        by_cases hc : qMulCoeff z lF.val lp.val = 0
        · simp [hc]
        · rw [beq_false_of_ne hc]; rfl
      rw [hite, hland_d _ pred (hsbd lp.val lp.isLt), packFin_mul_left]
    have htermQ4_lt : ∀ (z : Q4) (sGet : ℕ → ℕ → ℕ → ℕ) (mIdx : ℕ) (pred : ℕ → Bool)
        (hsbd : ∀ lp < 4, checkSlotBounds32N 112 g4dHi32_112 (sGet rnd mIdx lp) = true) (i : Fin d),
        (∑ lp : Fin 4, qMulCoeff z lF.val lp.val * (if pred i.val then slot (sGet rnd mIdx lp.val) i.val else 0)) < 4 * (2 ^ 31 * 2 ^ 32) := by
      intro z sGet mIdx pred hsbd i
      calc _ < ∑ _lp : Fin 4, 2 ^ 31 * 2 ^ 32 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun lp _ => by
            have hc : qMulCoeff z lF.val lp.val < 2 ^ 31 := by
              rw [qMulCoeff_g4d_eq z lF lp]; exact (qMulCoeff_lt_P z lF.val lp.val).trans (by decide)
            have hs : slot (sGet rnd mIdx lp.val) i.val < 2 ^ 32 :=
              (bounds32N_spec (by decide) (hsbd lp.val lp.isLt)).2.2 ⟨i.val, by omega⟩
            split_ifs
            · exact Nat.mul_lt_mul_of_lt_of_lt hc hs
            · simp
        _ = 4 * (2 ^ 31 * 2 ^ 32) := by simp
    have htermQ4_mod : ∀ (z : Q4) (sGet : ℕ → ℕ → ℕ → ℕ) (mIdx : ℕ) (pred : ℕ → Bool) (i : Fin d),
        ((∑ lp : Fin 4, qMulCoeff z lF.val lp.val * (if pred i.val then slot (sGet rnd mIdx lp.val) i.val else 0) : ℕ) : M31) =
          if pred i.val then limb (qNatToQM31 z * qSlot4 (sGet rnd mIdx) i.val) lF else 0 := by
      intro z sGet mIdx pred i
      cases hp : pred i.val
      · simp
      · simp only [↓reduceIte, Nat.cast_sum, Nat.cast_mul]
        rw [← qMulCoeff_sum_eq]
        refine Finset.sum_congr rfl fun lp _ => by rw [qMulCoeff_g4d_eq z lF lp, limb_qSlot4]
    -- Express asmCOwnRowSum as packFin f_cown, bound each slot < 2^80, apply packed_sum_mod_P_general!
    have hInact_pack : ownMaskInact &&& ownMaskLo d = packFin (fun i : Fin d => if isInactNat (g4dOwnRow i.val) then 1 else 0) := by
      have htop : (ownMaskInact &&& ownMaskLo d) >>> (80 * d) = 0 := by
        apply Nat.eq_of_testBit_eq; intro b
        simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_zero]
        have hlo : (ownMaskLo d).testBit (80 * d + b) = false := by
          rw [hloMask, selectMaskFast_eq (by omega)]
          have hlt := packFin_lt (n := d) (fun _ : Fin d => SLOT_MASK) (fun _ => by decide)
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlo]
      rw [← packFin_slot _ htop]; congr 1; ext i
      rw [hloMask, selectMaskFast_eq (by omega), slot_land_selectMask]; simp only [↓reduceIte]
      rw [g4dOwnMasks_spec.2.2.2.1, slot_packRange_zero (by decide) _ (fun _ => by split_ifs <;> decide) ⟨i.val, by omega⟩]
    have hl28_pack : ownLane28Pack ln.val d c4.val lF.val =
        packFin (fun i : Fin d => clearedLane28Limb ln.val c4.val (g4dOwnRow i.val) lF.val) := by
      unfold ownLane28Pack
      by_cases h217 : 217 ≤ c4.val
      · rw [if_pos h217, packRange_eq_packFin _ 0 d (by omega)]
        apply congrArg packFin; funext i; simp only [Nat.zero_add]
      · rw [if_neg h217]
        have hz : (fun i : Fin d => clearedLane28Limb ln.val c4.val (g4dOwnRow i.val) lF.val) = fun _ => 0 := by
          ext i; unfold clearedLane28Limb; rw [lane28ValNat_zero_of_lt217 _ _ (by omega)]; rfl
        rw [hz]; unfold packFin; simp
    -- Unfold asmCOwnRowSum and rewrite each piece as packFin
    have hp_val : g4dOwnRow p.val < 1024 := g4dOwnRow_lt_1024 p.val (by omega)
    have hc4_pos : 1 ≤ c4.val := by change 1 ≤ coord.val / 4; omega
    set rowP : Fin 1024 := ⟨g4dOwnRow p.val, hp_val⟩
    have hm0 := g4dOwnMasks_spec.2.2.2.2.2 rnd hrnd10
    have hm1 := g4dOwnMasks_spec.2.2.2.2.1 rnd hrnd10
    let f0a : Fin d → ℕ := fun i => if k ≤ expNat (16 + ln.val) then
      ∑ lp : Fin 4, qMulCoeff (q4Scale (mulP (chooseFast (expNat (16 + ln.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k)) (g4dGdetTower ln.val)) lF.val lp.val *
        (if !bitNat (g4dOwnRow i.val) rnd then slot (sOwnT0Get rnd (expNat (16 + ln.val) - k) lp.val) i.val else 0) else 0
    let f0b1 : Fin d → ℕ := fun i => if k - 1 ≤ expNat (16 + ln.val) then
      ∑ lp : Fin 4, qMulCoeff (q4Scale (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) (g4dGdetTower ln.val)) lF.val lp.val *
        (if bitNat (g4dOwnRow i.val) rnd then slot (sOwnT0Get rnd (expNat (16 + ln.val) - (k - 1)) lp.val) i.val else 0) else 0
    let f0b0 : Fin d → ℕ := fun i => if k - 1 ≤ expNat (16 + ln.val) then
      ∑ lp : Fin 4, qMulCoeff (q4Scale (negP (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)))) (g4dGdetTower ln.val)) lF.val lp.val *
        (if !bitNat (g4dOwnRow i.val) rnd then slot (sOwnT0Get rnd (expNat (16 + ln.val) - (k - 1)) lp.val) i.val else 0) else 0
    let f1a : Fin d → ℕ := fun i => if k ≤ 26 then
      ∑ lp : Fin 4, qMulCoeff (q4Scale (mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k)) (g4dNegCompA ln.val)) lF.val lp.val *
        (if !bitNat (g4dOwnRow i.val) rnd then slot (sOwnT1Get rnd (26 - k) lp.val) i.val else 0) else 0
    let f1b1 : Fin d → ℕ := fun i => if k - 1 ≤ 26 then
      ∑ lp : Fin 4, qMulCoeff (q4Scale (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) (g4dNegCompA ln.val)) lF.val lp.val *
        (if bitNat (g4dOwnRow i.val) rnd then slot (sOwnT1Get rnd (26 - (k - 1)) lp.val) i.val else 0) else 0
    let f1b0 : Fin d → ℕ := fun i => if k - 1 ≤ 26 then
      ∑ lp : Fin 4, qMulCoeff (q4Scale (negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)))) (g4dNegCompA ln.val)) lF.val lp.val *
        (if !bitNat (g4dOwnRow i.val) rnd then slot (sOwnT1Get rnd (26 - (k - 1)) lp.val) i.val else 0) else 0
    let f1c1 : Fin d → ℕ := fun i => if k == 1 then
      ∑ lp : Fin 4, qMulCoeff (g4dNegCompA ln.val) lF.val lp.val *
        (if bitNat (g4dOwnRow i.val) rnd then slot (sOwnT1Get rnd 0 lp.val) i.val else 0) else 0
    let f1c0 : Fin d → ℕ := fun i => if k == 1 then
      ∑ lp : Fin 4, qMulCoeff (q4Neg (g4dNegCompA ln.val)) lF.val lp.val *
        (if !bitNat (g4dOwnRow i.val) rnd then slot (sOwnT1Get rnd 0 lp.val) i.val else 0) else 0
    let fR0 : Fin d → ℕ := fun i => q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val * (if isInactNat (g4dOwnRow i.val) then 1 else 0)
    let fL28 : Fin d → ℕ := fun i => clearedLane28Limb ln.val c4.val (g4dOwnRow i.val) lF.val
    let fTot : Fin d → ℕ := fun i => fL28 i + (f0a i + (f0b1 i + f0b0 i) + f1a i + (f1b1 i + f1b0 i) + (f1c1 i + f1c0 i) + fR0 i)
    have hasm_pack : asmCOwnRowSum sOwnT0Get sOwnT1Get ln.val d c4.val lF.val = packFin fTot := by
      unfold asmCOwnRowSum
      dsimp only
      rw [hm0, hm1, hl28_pack]
      have h0a_p : (if k ≤ expNat (16 + ln.val) then sumRange (fun lp =>
            let c := qMulCoeff (q4Scale (mulP (chooseFast (expNat (16 + ln.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k)) (g4dGdetTower ln.val)) lF.val lp
            if c == 0 then 0 else c * (sOwnT0Get rnd (expNat (16 + ln.val) - k) lp &&& (selectMaskFast 112 (fun j => !bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 else 0) = packFin f0a := by
        by_cases h : k ≤ expNat (16 + ln.val)
        · rw [if_pos h, htermQ4_pack _ sOwnT0Get (expNat (16 + ln.val) - k) _ (sOwnT0_eval rnd hrnd10 _ (by omega)).1]
          apply congrArg packFin; funext i; simp only [f0a, h, ↓reduceIte]
        · rw [if_neg h]; symm; unfold packFin; simp [f0a, h]
      have h0b_p : (if k - 1 ≤ expNat (16 + ln.val) then
            sumRange (fun lp => let c := qMulCoeff (q4Scale (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) (g4dGdetTower ln.val)) lF.val lp; if c == 0 then 0 else c * (sOwnT0Get rnd (expNat (16 + ln.val) - (k - 1)) lp &&& (selectMaskFast 112 (fun j => bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 +
            sumRange (fun lp => let c := qMulCoeff (q4Scale (negP (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)))) (g4dGdetTower ln.val)) lF.val lp; if c == 0 then 0 else c * (sOwnT0Get rnd (expNat (16 + ln.val) - (k - 1)) lp &&& (selectMaskFast 112 (fun j => !bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 else 0) = packFin (fun i => f0b1 i + f0b0 i) := by
        by_cases h : k - 1 ≤ expNat (16 + ln.val)
        · rw [if_pos h, htermQ4_pack _ sOwnT0Get _ _ (sOwnT0_eval rnd hrnd10 _ (by omega)).1,
            htermQ4_pack _ sOwnT0Get _ _ (sOwnT0_eval rnd hrnd10 _ (by omega)).1, packFin_add]
          apply congrArg packFin; funext i; simp only [f0b1, f0b0, h, ↓reduceIte]
        · rw [if_neg h]; symm; unfold packFin; simp [f0b1, f0b0, h]
      have h1a_p : (if k ≤ 26 then sumRange (fun lp =>
            let c := qMulCoeff (q4Scale (mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k)) (g4dNegCompA ln.val)) lF.val lp
            if c == 0 then 0 else c * (sOwnT1Get rnd (26 - k) lp &&& (selectMaskFast 112 (fun j => !bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 else 0) = packFin f1a := by
        by_cases h : k ≤ 26
        · rw [if_pos h, htermQ4_pack _ sOwnT1Get (26 - k) _ (sOwnT1_eval rnd hrnd10 _ (by omega)).1]
          apply congrArg packFin; funext i; simp only [f1a, h, ↓reduceIte]
        · rw [if_neg h]; symm; unfold packFin; simp [f1a, h]
      have h1b_p : (if k - 1 ≤ 26 then
            sumRange (fun lp => let c := qMulCoeff (q4Scale (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) (g4dNegCompA ln.val)) lF.val lp; if c == 0 then 0 else c * (sOwnT1Get rnd (26 - (k - 1)) lp &&& (selectMaskFast 112 (fun j => bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 +
            sumRange (fun lp => let c := qMulCoeff (q4Scale (negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)))) (g4dNegCompA ln.val)) lF.val lp; if c == 0 then 0 else c * (sOwnT1Get rnd (26 - (k - 1)) lp &&& (selectMaskFast 112 (fun j => !bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 else 0) = packFin (fun i => f1b1 i + f1b0 i) := by
        by_cases h : k - 1 ≤ 26
        · rw [if_pos h, htermQ4_pack _ sOwnT1Get _ _ (sOwnT1_eval rnd hrnd10 _ (by omega)).1,
            htermQ4_pack _ sOwnT1Get _ _ (sOwnT1_eval rnd hrnd10 _ (by omega)).1, packFin_add]
          apply congrArg packFin; funext i; simp only [f1b1, f1b0, h, ↓reduceIte]
        · rw [if_neg h]; symm; unfold packFin; simp [f1b1, f1b0, h]
      have h1c_p : (if k == 1 then
            sumRange (fun lp => let c := qMulCoeff (g4dNegCompA ln.val) lF.val lp; if c == 0 then 0 else c * (sOwnT1Get rnd 0 lp &&& (selectMaskFast 112 (fun j => bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 +
            sumRange (fun lp => let c := qMulCoeff (q4Neg (g4dNegCompA ln.val)) lF.val lp; if c == 0 then 0 else c * (sOwnT1Get rnd 0 lp &&& (selectMaskFast 112 (fun j => !bitNat (g4dOwnRow j) rnd) &&& ownMaskLo d))) 0 4 else 0) = packFin (fun i => f1c1 i + f1c0 i) := by
        by_cases h : (k == 1) = true
        · rw [if_pos h, htermQ4_pack _ sOwnT1Get 0 _ (sOwnT1_eval rnd hrnd10 0 (by decide)).1,
            htermQ4_pack _ sOwnT1Get 0 _ (sOwnT1_eval rnd hrnd10 0 (by decide)).1, packFin_add]
          apply congrArg packFin; funext i; simp only [f1c1, f1c0, h, ↓reduceIte]
        · rw [if_neg h]; symm; unfold packFin; simp [f1c1, f1c0, h]
      have hR0_p : (if q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val == 0 then 0 else q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val * (ownMaskInact &&& ownMaskLo d)) = packFin fR0 := by
        rw [hInact_pack]
        by_cases hc : q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val = 0
        · rw [if_pos (by simp [hc])]; symm; unfold packFin; simp [fR0, hc]
        · rw [if_neg (by simp [hc]), packFin_mul_left]
      rw [h0a_p, h0b_p, h1a_p, h1b_p, h1c_p, hR0_p]
      simp only [packFin_add]; apply congrArg packFin; funext i; dsimp only [fTot, fL28]; simp only [Nat.add_assoc]
    have hfTot_lt : ∀ i : Fin d, fTot i < 2 ^ 80 := by
      intro i
      have hB : 4 * (2 ^ 31 * 2 ^ 32) = 2 ^ 65 := by decide
      have he19 : expNat (16 + ln.val) ≤ 19 := expNat_16_le_19 ln
      have hq4Scale_ltP : ∀ (c : ℕ) (a : Q4), q4LtP (q4Scale c a) := fun c ⟨a0, a1, a2, a3⟩ =>
        ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      have hq4Neg_ltP : ∀ (a : Q4), q4LtP (q4Neg a) := fun ⟨a0, a1, a2, a3⟩ =>
        ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      have h1 : fL28 i < 2 ^ 31 := by
        unfold fL28 clearedLane28Limb; dsimp only; split_ifs
        · decide
        · exact (q4Limb_ltP (hq4Scale_ltP _ _) _).trans (by decide)
      have h2 : fR0 i < 2 ^ 31 := by
        have : q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val < AspisG36.PackedCore.P :=
          q4Limb_ltP (by unfold r0ClearedNegQ4; exact hq4Neg_ltP _) _
        have hP : AspisG36.PackedCore.P < 2 ^ 31 := by decide
        unfold fR0; split_ifs <;> omega
      have h0a_lt : f0a i < 2 ^ 65 := by
        unfold f0a; by_cases h : k ≤ expNat (16 + ln.val)
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt _ sOwnT0Get (expNat (16 + ln.val) - k) (fun j => !bitNat (g4dOwnRow j) rnd)
            (sOwnT0_eval rnd hrnd10 (expNat (16 + ln.val) - k) (by omega)).1 i
        · rw [ite_eq_right h]; norm_num
      have h0b1_lt : f0b1 i < 2 ^ 65 := by
        unfold f0b1; by_cases h : k - 1 ≤ expNat (16 + ln.val)
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt _ sOwnT0Get (expNat (16 + ln.val) - (k - 1)) (fun j => bitNat (g4dOwnRow j) rnd)
            (sOwnT0_eval rnd hrnd10 (expNat (16 + ln.val) - (k - 1)) (by omega)).1 i
        · rw [ite_eq_right h]; norm_num
      have h0b0_lt : f0b0 i < 2 ^ 65 := by
        unfold f0b0; by_cases h : k - 1 ≤ expNat (16 + ln.val)
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt _ sOwnT0Get (expNat (16 + ln.val) - (k - 1)) (fun j => !bitNat (g4dOwnRow j) rnd)
            (sOwnT0_eval rnd hrnd10 (expNat (16 + ln.val) - (k - 1)) (by omega)).1 i
        · rw [ite_eq_right h]; norm_num
      have h1a_lt : f1a i < 2 ^ 65 := by
        unfold f1a; by_cases h : k ≤ 26
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt _ sOwnT1Get (26 - k) (fun j => !bitNat (g4dOwnRow j) rnd)
            (sOwnT1_eval rnd hrnd10 (26 - k) (by omega)).1 i
        · rw [ite_eq_right h]; norm_num
      have h1b1_lt : f1b1 i < 2 ^ 65 := by
        unfold f1b1; by_cases h : k - 1 ≤ 26
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt _ sOwnT1Get (26 - (k - 1)) (fun j => bitNat (g4dOwnRow j) rnd)
            (sOwnT1_eval rnd hrnd10 (26 - (k - 1)) (by omega)).1 i
        · rw [ite_eq_right h]; norm_num
      have h1b0_lt : f1b0 i < 2 ^ 65 := by
        unfold f1b0; by_cases h : k - 1 ≤ 26
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt _ sOwnT1Get (26 - (k - 1)) (fun j => !bitNat (g4dOwnRow j) rnd)
            (sOwnT1_eval rnd hrnd10 (26 - (k - 1)) (by omega)).1 i
        · rw [ite_eq_right h]; norm_num
      have h1c1_lt : f1c1 i < 2 ^ 65 := by
        unfold f1c1; by_cases h : (k == 1) = true
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt (g4dNegCompA ln.val) sOwnT1Get 0 (fun j => bitNat (g4dOwnRow j) rnd)
            (sOwnT1_eval rnd hrnd10 0 (by decide)).1 i
        · rw [ite_eq_right h]; norm_num
      have h1c0_lt : f1c0 i < 2 ^ 65 := by
        unfold f1c0; by_cases h : (k == 1) = true
        · rw [ite_eq_left h, ← hB]
          exact htermQ4_lt (q4Neg (g4dNegCompA ln.val)) sOwnT1Get 0 (fun j => !bitNat (g4dOwnRow j) rnd)
            (sOwnT1_eval rnd hrnd10 0 (by decide)).1 i
        · rw [ite_eq_right h]; norm_num
      unfold fTot; omega
    have hyb := bounds32N_spec (by omega) hbd
    have hqb := bounds48N_spec (by omega) hqbd
    have hmod := packed_sum_mod_P_general fTot (fun _ => 0) ((g4dCOwnTreeOf ln.val).getD 0 coord.val) q
      hfTot_lt hyb.1 hyb.2.1 hqb.1 hqb.2.1 (hasm_pack.symm.trans hsum_eq) p
    rw [← hmod]
    have hlimb_add : ∀ u v : QM31, limb (u + v) lF = limb u lF + limb v lF := fun u v => limb_add' u v lF
    have hlimb_sub : ∀ u v : QM31, limb (u - v) lF = limb u lF - limb v lF := fun u v => limb_sub' u v lF
    have hlimb_neg : ∀ u : QM31, limb (-u) lF = -limb u lF := fun u => limb_neg' u lF
    have hP1 : ((AspisG36.PackedCore.P - 1 : ℕ) : QM31) = -1 := natCast_P_sub_one_qm31
    have hgt : qNatToQM31 (g4dGdetTower ln.val) = qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + ln.val)) :=
      g4dGdetTower_cast ln.val ln.isLt
    -- Cast fTot p to M31 and match limb (qEval56 witY0 (qClearedComp56 ln rowP c4)) lF!
    have hf0_cast : ((f0a p + (f0b1 p + f0b0 p) : ℕ) : M31) =
        limb (qEval56 witY0 (qGammaDet56 * qSemantics56 (16 + ln.val) rowP.val ⟨c4.val, by omega⟩)) lF := by
      have hsem := qSemantics56_nonzero_eval (16 + ln.val) rowP.val c4 hc4_pos (Or.inr ⟨by omega, by omega⟩)
      dsimp only at hsem
      have hrnd_def : (c4.val - 1) / 27 = rnd := rfl
      have hk_def : (c4.val - 1) % 27 + 1 = k := rfl
      rw [hrnd_def, hk_def] at hsem
      rw [map_mul, witGamma_consts_cast.1, hsem, witSemLin_lane_eq ln.val rowP.val rnd ln.isLt]
      have hwt : semWeightNat (16 + ln.val) rnd = semWeightNat 16 rnd := by
        unfold semWeightNat; simp [show 16 + ln.val ≠ 27 by omega]
      rw [hwt, show ((16 + ln.val == 27) && (k == 1)) = false by simp; omega]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add]
      have he19 : expNat (16 + ln.val) ≤ 19 := expNat_16_le_19 ln
      have h1 : ((f0a p : ℕ) : M31) =
          limb (if k ≤ expNat (16 + ln.val) ∧ !bitNat rowP.val rnd then
            qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + ln.val)) * witSemPref rowP.val rnd *
            (((mulP (chooseFast (expNat (16 + ln.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k) : ℕ) : QM31) *
              witSemLin 16 rowP.val rnd ^ (expNat (16 + ln.val) - k)) else 0) lF := by
        unfold f0a
        by_cases hk : k ≤ expNat (16 + ln.val)
        · rw [ite_eq_left hk, htermQ4_mod _ sOwnT0Get _ (fun j => !bitNat (g4dOwnRow j) rnd) p,
            (sOwnT0_eval rnd hrnd10 (expNat (16 + ln.val) - k) (by omega)).2 ⟨p.val, by omega⟩]
          cases hb : bitNat rowP.val rnd
          · simp only [Bool.not_false, ↓reduceIte, hk, and_self, q4Scale_cast, hgt]; apply congrArg (fun x => limb x lF); ring
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_false, limb_zero']
        · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1)]; simp [limb_zero']
      have h2 : ((f0b1 p : ℕ) : M31) + ((f0b0 p : ℕ) : M31) =
          limb (if k - 1 ≤ expNat (16 + ln.val) then
            qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + ln.val)) * witSemPref rowP.val rnd *
            ((if bitNat rowP.val rnd then ((mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)) : ℕ) : QM31)
              else ((negP (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) : ℕ) : QM31)) *
              witSemLin 16 rowP.val rnd ^ (expNat (16 + ln.val) - (k - 1))) else 0) lF := by
        unfold f0b1 f0b0
        by_cases hk : k - 1 ≤ expNat (16 + ln.val)
        · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
            htermQ4_mod _ sOwnT0Get _ (fun j => bitNat (g4dOwnRow j) rnd) p,
            htermQ4_mod _ sOwnT0Get _ (fun j => !bitNat (g4dOwnRow j) rnd) p,
            (sOwnT0_eval rnd hrnd10 (expNat (16 + ln.val) - (k - 1)) (by omega)).2 ⟨p.val, by omega⟩]
          cases hb : bitNat rowP.val rnd
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add, q4Scale_cast, hgt]; apply congrArg (fun x => limb x lF); ring
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero, q4Scale_cast, hgt]; apply congrArg (fun x => limb x lF); ring
        · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; simp [limb_zero']
      rw [h1, h2, ← hlimb_add]; apply congrArg (fun x => limb x lF); simp only [mul_add, mul_ite, mul_zero]; ring
    have hf1_cast : ((f1a p + (f1b1 p + f1b0 p) + (f1c1 p + f1c0 p) : ℕ) : M31) =
        limb (-qEval56 witY0 (qCompNumA56 ⟨ln.val, by omega⟩) * qEval56 witY0 (qSemantics56 27 rowP.val ⟨c4.val, by omega⟩)) lF := by
      have hsem := qSemantics56_nonzero_eval 27 rowP.val c4 hc4_pos (Or.inl rfl)
      dsimp only at hsem
      have hrnd_def : (c4.val - 1) / 27 = rnd := rfl
      have hk_def : (c4.val - 1) % 27 + 1 = k := rfl
      rw [hrnd_def, hk_def] at hsem
      rw [(witGamma_consts_cast.2 ⟨ln.val, by omega⟩ ln.isLt).1, hsem]
      have htw27 : qNatToQM31 (semTowerNat 27) = 1 := rfl
      rw [htw27, one_mul, show expNat 27 = 26 from rfl, show (27 == 27) = true from rfl, Bool.true_and]
      simp only [Nat.cast_add]
      have h1 : ((f1a p : ℕ) : M31) =
          limb (if k ≤ 26 ∧ !bitNat rowP.val rnd then
            -qNatToQM31 (g4dCompA ln.val) * witSemPref rowP.val rnd *
            (((mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k) : ℕ) : QM31) *
              witSemLin 27 rowP.val rnd ^ (26 - k)) else 0) lF := by
        unfold f1a
        by_cases hk : k ≤ 26
        · rw [ite_eq_left hk, htermQ4_mod _ sOwnT1Get _ (fun j => !bitNat (g4dOwnRow j) rnd) p,
            (sOwnT1_eval rnd hrnd10 (26 - k) (by omega)).2 ⟨p.val, by omega⟩]
          cases hb : bitNat rowP.val rnd
          · simp only [Bool.not_false, ↓reduceIte, hk, and_self, q4Scale_cast, g4dNegCompA, q4Neg_cast]; apply congrArg (fun x => limb x lF); ring
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_false, limb_zero']
        · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1)]; simp [limb_zero']
      have h2 : ((f1b1 p : ℕ) : M31) + ((f1b0 p : ℕ) : M31) =
          limb (if k - 1 ≤ 26 then
            -qNatToQM31 (g4dCompA ln.val) * witSemPref rowP.val rnd *
            ((if bitNat rowP.val rnd then ((mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)) : ℕ) : QM31)
              else ((negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) : ℕ) : QM31)) *
              witSemLin 27 rowP.val rnd ^ (26 - (k - 1))) else 0) lF := by
        unfold f1b1 f1b0
        by_cases hk : k - 1 ≤ 26
        · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
            htermQ4_mod _ sOwnT1Get _ (fun j => bitNat (g4dOwnRow j) rnd) p,
            htermQ4_mod _ sOwnT1Get _ (fun j => !bitNat (g4dOwnRow j) rnd) p,
            (sOwnT1_eval rnd hrnd10 (26 - (k - 1)) (by omega)).2 ⟨p.val, by omega⟩]
          cases hb : bitNat rowP.val rnd
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add, q4Scale_cast, g4dNegCompA, q4Neg_cast]; apply congrArg (fun x => limb x lF); ring
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero, q4Scale_cast, g4dNegCompA, q4Neg_cast]; apply congrArg (fun x => limb x lF); ring
        · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; simp [limb_zero']
      have h3 : ((f1c1 p : ℕ) : M31) + ((f1c0 p : ℕ) : M31) =
          limb (if (k == 1) = true then
            -qNatToQM31 (g4dCompA ln.val) * witSemPref rowP.val rnd *
            (if bitNat rowP.val rnd then (1 : QM31) else ((AspisG36.PackedCore.P - 1 : ℕ) : QM31)) else 0) lF := by
        unfold f1c1 f1c0
        by_cases hk : (k == 1) = true
        · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk,
            htermQ4_mod _ sOwnT1Get 0 (fun j => bitNat (g4dOwnRow j) rnd) p,
            htermQ4_mod _ sOwnT1Get 0 (fun j => !bitNat (g4dOwnRow j) rnd) p,
            (sOwnT1_eval rnd hrnd10 0 (by decide)).2 ⟨p.val, by omega⟩]
          cases hb : bitNat rowP.val rnd
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add, pow_zero, mul_one, g4dNegCompA, q4Neg_cast, hP1]; apply congrArg (fun x => limb x lF); ring
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero, pow_zero, mul_one, g4dNegCompA, q4Neg_cast]; apply congrArg (fun x => limb x lF); ring
        · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]; simp [limb_zero']
      rw [h1, h2, h3, ← hlimb_add, ← hlimb_add]; apply congrArg (fun x => limb x lF); simp only [mul_add, mul_ite, mul_zero]; ring
    have hfR0_cast : ((fR0 p : ℕ) : M31) =
        if decide (¬ R0P.CopyActiveRow rowP) then
          limb (-(qEval56 witY0 (qGammaDet56 * qSemantics56 (16 + ln.val) 0 ⟨c4.val, by omega⟩) -
            qEval56 witY0 (qCompNumA56 ⟨ln.val, by omega⟩ * qSemantics56 27 0 ⟨c4.val, by omega⟩))) lF
        else 0 := by
      unfold fR0; rw [isInactNat_iff_not_active rowP]
      split_ifs
      · rw [mul_one, q4Limb_cast, r0ClearedNegQ4_cast ⟨ln.val, by omega⟩ ln.isLt c4 hc4_pos]
      · simp
    have hfL28_cast : ((fL28 p : ℕ) : M31) =
        limb (-qEval56 witY0 (qCompNumB56 ⟨ln.val, by omega⟩) * qEval56 witY0 (qBalSem56 28 rowP ⟨c4.val, by omega⟩)) lF :=
      clearedLane28Limb_cast ⟨ln.val, by omega⟩ ln.isLt c4 hc4_pos rowP lF
    unfold fTot
    have hrearr : ((fL28 p + (f0a p + (f0b1 p + f0b0 p) + f1a p + (f1b1 p + f1b0 p) + (f1c1 p + f1c0 p) + fR0 p) : ℕ) : M31) =
        ((fL28 p : ℕ) : M31) + ((f0a p + (f0b1 p + f0b0 p) : ℕ) : M31) +
        ((f1a p + (f1b1 p + f1b0 p) + (f1c1 p + f1c0 p) : ℕ) : M31) + ((fR0 p : ℕ) : M31) := by
      push_cast; ring
    rw [hrearr, hfL28_cast, hf0_cast, hf1_cast, hfR0_cast]
    unfold qClearedComp56 qBalSem56
    simp only [map_sub, map_mul]
    split_ifs
    · rw [← hlimb_add, ← hlimb_add, ← hlimb_add]; apply congrArg (fun x => limb x lF); simp only [map_sub]; ring
    · rw [add_zero, ← hlimb_add, ← hlimb_add]; apply congrArg (fun x => limb x lF); ring

/-! ### `Y_sem` evaluation bridge (`g4dYRow_eval`) -/

private def g4dYRow (coord : ℕ) : ℕ :=
  if coord < 540 then g4dYRows0.getD 0 coord else g4dYRows1.getD 0 (coord - 540)

private theorem g4dYRow_bounds (coord : Fin 1080) :
    checkSlotBounds32N 1080 g4dHi32_1080 (g4dYRow coord.val) = true := by
  unfold g4dYRow
  by_cases h : coord.val < 540
  · rw [if_pos h]
    have hall : allRange g4dYCheckPred0 0 540 = true := by
      have h1 := g4dYRows0_ok; unfold g4dYRows0_ok_prop at h1
      simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h1; exact h1
    exact allRange_spec hall coord.val (Nat.zero_le _) h
  · rw [if_neg h]
    have hall : allRange g4dYCheckPred1 0 540 = true := by
      have h1 := g4dYRows1_ok; unfold g4dYRows1_ok_prop at h1
      simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h1; exact h1
    exact allRange_spec hall (coord.val - 540) (Nat.zero_le _) (by omega)

private theorem asmYSemRowSum_congr (s0 s0' s1 s1' : ℕ → ℕ → ℕ → ℕ) (c4 l : ℕ)
    (h0 : ∀ m lp, s0 ((c4 - 1) / 27) m lp = s0' ((c4 - 1) / 27) m lp)
    (h1 : ∀ m lp, s1 ((c4 - 1) / 27) m lp = s1' ((c4 - 1) / 27) m lp) :
    asmYSemRowSum s0 s1 c4 l = asmYSemRowSum s0' s1' c4 l := by
  unfold asmYSemRowSum
  apply congrArg ((if 217 ≤ c4 then semLane28LitTree.getD 0 ((c4 - 217) * 4 + l) else 0) + ·)
  rw [sumRange_eq_fin _ 0 9 (by decide), sumRange_eq_fin _ 0 9 (by decide)]
  refine Finset.sum_congr rfl fun ln _ => ?_
  unfold asmYSemLaneSum
  simp only [Nat.zero_add, h0, h1]

private theorem g4dYRow_eval (coord j : Fin 1080) :
    ((slot (g4dYRow coord.val) j.val : ℕ) : M31) = Y_sem coord j := by
  unfold Y_sem; simp only [Matrix.of_apply, M_wit_entry_ge744]
  have hcol_ln : g4dColLane ⟨744 + j.val, by omega⟩ = (semanticCell j).1 := by
    unfold g4dColLane; simp [show ¬ (744 + j.val < 414) by omega, show ¬ (744 + j.val < 744) by omega]
  have hcol_row : g4dColRow ⟨744 + j.val, by omega⟩ = (semanticCell j).2 := by
    unfold g4dColRow; simp [show ¬ (744 + j.val < 414) by omega, show ¬ (744 + j.val < 744) by omega]
  rw [hcol_ln, hcol_row]
  have hsem_eq := g4dSemRow_eq j
  have hln9 : (semanticCell j).1.val < 9 := by
    have hall : allRange (fun c => g4dSemLane c < 9) 0 1080 = true := by decide
    rw [← hsem_eq.2]; exact of_decide_eq_true (allRange_spec hall j.val (Nat.zero_le _) j.isLt)
  by_cases hlt4 : coord.val < 4
  · have h0 := allRange_spec g4dEvalY0_c0_ok coord.val (Nat.zero_le _) hlt4
    rw [beq_iff_eq] at h0
    have hy : g4dYRow coord.val = semC0Pack coord.val := by
      unfold g4dYRow; rw [if_pos (by omega)]; exact h0
    rw [hy, semC0Pack, slot_packRange_zero (by decide) _ (fun c => by
      unfold clearedComp0Limb; exact (q4Limb_ltP (q4Sub_ltP _ _) _).trans (by decide)) j]
    have hdiv : (⟨coord.val / 4, by omega⟩ : Fin 270) = 0 := Fin.ext (by dsimp; omega)
    have hmod : (⟨coord.val % 4, by omega⟩ : Fin 4) = ⟨coord.val, hlt4⟩ := Fin.ext (by dsimp; omega)
    rw [hdiv, hmod, hsem_eq.1, hsem_eq.2]
    exact clearedComp0Limb_cast (semanticCell j).1 hln9 (semanticCell j).2 ⟨coord.val, hlt4⟩
  · -- coord ≥ 4: use EvalY0 (4..539) or EvalY1 (540..1079)
    set c4 : Fin 270 := ⟨coord.val / 4, by omega⟩
    set lF : Fin 4 := ⟨coord.val % 4, by omega⟩
    set rnd := (c4.val - 1) / 27
    set k := (c4.val - 1) % 27 + 1
    have hrnd10 : rnd < 10 := by omega
    have hchk : ∃ q : ℕ,
        checkSlotBounds48N 1080 g4dHi48_1080 q = true ∧
        asmYSemRowSum sSemT0All sSemT1All c4.val lF.val = g4dYRow coord.val + AspisG36.PackedCore.P * q := by
      by_cases h540 : coord.val < 540
      · have hall : allRange g4dEvalY0Pred 0 536 = true := by
          have h := g4dEvalY0_ok; unfold g4dEvalY0_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have h := allRange_spec hall (coord.val - 4) (Nat.zero_le _) (by omega)
        unfold g4dEvalY0Pred at h
        have hc : 4 + (coord.val - 4) = coord.val := by omega
        rw [hc, Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨g4dQYAsm0.getD 0 (coord.val - 4), h.1, ?_⟩
        have hc4_val : c4.val = coord.val / 4 := rfl
        have hrnd5 : rnd ≤ 4 := by dsimp [rnd]; omega
        have heq_s0 : ∀ m l, sSemT0All ((c4.val - 1) / 27) m l = sSemT0Get0 ((c4.val - 1) / 27) m l := fun m l => by
          change sSemT0All rnd m l = sSemT0Get0 rnd m l; interval_cases rnd <;> rfl
        have heq_s1 : ∀ m l, sSemT1All ((c4.val - 1) / 27) m l = sSemT1Get0 ((c4.val - 1) / 27) m l := fun m l => by
          change sSemT1All rnd m l = sSemT1Get0 rnd m l; interval_cases rnd <;> rfl
        rw [asmYSemRowSum_congr _ _ _ _ c4.val lF.val heq_s0 heq_s1, h.2]
        unfold g4dYRow; rw [ite_eq_left h540]
      · have hall : allRange g4dEvalY1Pred 0 540 = true := by
          have h := g4dEvalY1_ok; unfold g4dEvalY1_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have h := allRange_spec hall (coord.val - 540) (Nat.zero_le _) (by omega)
        unfold g4dEvalY1Pred at h
        have hc : 540 + (coord.val - 540) = coord.val := by omega
        rw [hc, Nat.zero_add, Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨g4dQYAsm1.getD 0 (coord.val - 540), h.1, ?_⟩
        have hc4_val : c4.val = coord.val / 4 := rfl
        have hrnd4 : 4 ≤ rnd := by dsimp [rnd]; omega
        have heq_s0 : ∀ m l, sSemT0All ((c4.val - 1) / 27) m l = sSemT0Get1 ((c4.val - 1) / 27) m l := fun m l => by
          change sSemT0All rnd m l = sSemT0Get1 rnd m l; interval_cases rnd <;> rfl
        have heq_s1 : ∀ m l, sSemT1All ((c4.val - 1) / 27) m l = sSemT1Get1 ((c4.val - 1) / 27) m l := fun m l => by
          change sSemT1All rnd m l = sSemT1Get1 rnd m l; interval_cases rnd <;> rfl
        rw [asmYSemRowSum_congr _ _ _ _ c4.val lF.val heq_s0 heq_s1, h.2]
        unfold g4dYRow; rw [ite_eq_right h540]
    rcases hchk with ⟨q, hqbd, hsum_eq⟩
    have hland_sem : ∀ (x : ℕ) (pred : ℕ → Bool),
        checkSlotBounds32N 1080 g4dHi32_1080 x = true →
        x &&& selectMaskFast 1080 pred = packFin (fun i : Fin 1080 => if pred i.val then slot x i.val else 0) := by
      intro x pred hx
      have hxb := bounds32N_spec (by decide : 1080 < 65536) hx
      have htop : (x &&& selectMaskFast 1080 pred) >>> (80 * 1080) = 0 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.zero_testBit]
        have h0 : (x >>> (80 * 1080)).testBit b = false := by rw [hxb.1, Nat.zero_testBit]
        rw [Nat.testBit_shiftRight] at h0
        rw [h0, Bool.false_and]
      rw [← packFin_slot _ htop]; congr 1; ext i
      rw [selectMaskFast_eq (by decide), slot_land_selectMask]
    let fLane : Fin 9 → Fin 1080 → ℕ := fun ln i =>
      let e := expNat (16 + ln.val)
      let w0 := semWeightNat 16 rnd
      let w1 := semWeightNat 27 rnd
      (if k ≤ e then mulP (chooseFast e k % AspisG36.PackedCore.P) (powP w0 k) *
        (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT0All rnd (e - k) lF.val) i.val else 0) else 0) +
      (if k - 1 ≤ e then
        mulP (chooseFast e (k - 1) % AspisG36.PackedCore.P) (powP w0 (k - 1)) *
          (if g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd then slot (sSemT0All rnd (e - (k - 1)) lF.val) i.val else 0) +
        negP (mulP (chooseFast e (k - 1) % AspisG36.PackedCore.P) (powP w0 (k - 1))) *
          (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT0All rnd (e - (k - 1)) lF.val) i.val else 0) else 0) +
      (if k ≤ 26 then mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP w1 k) *
        (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd (26 - k) lF.val) i.val else 0) else 0) +
      (if k - 1 ≤ 26 then
        mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP w1 (k - 1)) *
          (if g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) i.val else 0) +
        negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP w1 (k - 1))) *
          (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) i.val else 0) else 0) +
      (if k == 1 then
        (if g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd 0 lF.val) i.val else 0) +
        (AspisG36.PackedCore.P - 1) * (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd 0 lF.val) i.val else 0) else 0) +
      q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val * (if g4dSemLane i.val == ln.val && isInactNat (g4dSemRow i.val) then 1 else 0)
    let fL28 : Fin 1080 → ℕ := fun i => clearedLane28Limb (g4dSemLane i.val) c4.val (g4dSemRow i.val) lF.val
    let fTot : Fin 1080 → ℕ := fun i => fL28 i + ∑ ln : Fin 9, fLane ln i
    have hasm_pack : asmYSemRowSum sSemT0All sSemT1All c4.val lF.val = packFin fTot := by
      unfold asmYSemRowSum; dsimp only
      rw [sumRange_eq_fin _ 0 9 (by decide)]
      have hl28_p : (if 217 ≤ c4.val then semLane28LitTree.getD 0 ((c4.val - 217) * 4 + lF.val) else 0) = packFin fL28 := by
        by_cases h217 : 217 ≤ c4.val
        · rw [if_pos h217, semLane28Lit_spec c4.val lF.val h217 c4.isLt lF.isLt, semLane28Pack, if_pos h217,
            packRange_eq_packFin _ 0 1080 (by decide)]
          apply congrArg packFin; funext i; simp only [fL28, Nat.zero_add]
        · rw [if_neg h217]; symm; unfold packFin
          refine Finset.sum_eq_zero fun i _ => ?_
          unfold fL28 clearedLane28Limb; rw [lane28ValNat_zero_of_lt217 _ _ (by omega)]; simp
      have hln_p : ∀ ln : Fin 9, asmYSemLaneSum sSemT0All sSemT1All rnd k lF.val ln.val = packFin (fLane ln) := by
        intro ln
        have he19 : expNat (16 + ln.val) ≤ 19 := by fin_cases ln <;> decide
        unfold asmYSemLaneSum
        dsimp only
        rw [g4dSemMasks_spec.2.2.2.2.1 ln.val ln.isLt rnd hrnd10,
            g4dSemMasks_spec.2.2.2.2.2 ln.val ln.isLt rnd hrnd10,
            g4dSemMasks_spec.2.2.2.1 ln.val ln.isLt]
        have h0a : (if k ≤ expNat (16 + ln.val) then mulP (chooseFast (expNat (16 + ln.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k) * (sSemT0All rnd (expNat (16 + ln.val) - k) lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && !bitNat (g4dSemRow j) rnd)) else 0) =
            packFin (fun i : Fin 1080 => if k ≤ expNat (16 + ln.val) then mulP (chooseFast (expNat (16 + ln.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k) * (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT0All rnd (expNat (16 + ln.val) - k) lF.val) i.val else 0) else 0) := by
          by_cases h : k ≤ expNat (16 + ln.val)
          · rw [if_pos h, hland_sem _ _ ((sSemT0_eval rnd hrnd10 (expNat (16 + ln.val) - k) (by omega)).1 lF.val lF.isLt), packFin_mul_left]
            apply congrArg packFin; funext i; simp only [h, ↓reduceIte]
          · rw [if_neg h]; symm; unfold packFin; simp [h]
        have h0b : (if k - 1 ≤ expNat (16 + ln.val) then
              mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)) * (sSemT0All rnd (expNat (16 + ln.val) - (k - 1)) lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && bitNat (g4dSemRow j) rnd)) +
              negP (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) * (sSemT0All rnd (expNat (16 + ln.val) - (k - 1)) lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && !bitNat (g4dSemRow j) rnd)) else 0) =
            packFin (fun i : Fin 1080 => if k - 1 ≤ expNat (16 + ln.val) then
              mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)) * (if g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd then slot (sSemT0All rnd (expNat (16 + ln.val) - (k - 1)) lF.val) i.val else 0) +
              negP (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) * (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT0All rnd (expNat (16 + ln.val) - (k - 1)) lF.val) i.val else 0) else 0) := by
          by_cases h : k - 1 ≤ expNat (16 + ln.val)
          · rw [if_pos h, hland_sem _ _ ((sSemT0_eval rnd hrnd10 (expNat (16 + ln.val) - (k - 1)) (by omega)).1 lF.val lF.isLt),
              hland_sem _ _ ((sSemT0_eval rnd hrnd10 (expNat (16 + ln.val) - (k - 1)) (by omega)).1 lF.val lF.isLt),
              packFin_mul_left, packFin_mul_left, packFin_add]
            apply congrArg packFin; funext i; simp only [h, ↓reduceIte]
          · rw [if_neg h]; symm; unfold packFin; simp [h]
        have h1a : (if k ≤ 26 then mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k) * (sSemT1All rnd (26 - k) lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && !bitNat (g4dSemRow j) rnd)) else 0) =
            packFin (fun i : Fin 1080 => if k ≤ 26 then mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k) * (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd (26 - k) lF.val) i.val else 0) else 0) := by
          by_cases h : k ≤ 26
          · rw [if_pos h, hland_sem _ _ ((sSemT1_eval rnd hrnd10 (26 - k) (by omega)).1 lF.val lF.isLt), packFin_mul_left]
            apply congrArg packFin; funext i; simp only [h, ↓reduceIte]
          · rw [if_neg h]; symm; unfold packFin; simp [h]
        have h1b : (if k - 1 ≤ 26 then
              mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)) * (sSemT1All rnd (26 - (k - 1)) lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && bitNat (g4dSemRow j) rnd)) +
              negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) * (sSemT1All rnd (26 - (k - 1)) lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && !bitNat (g4dSemRow j) rnd)) else 0) =
            packFin (fun i : Fin 1080 => if k - 1 ≤ 26 then
              mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)) * (if g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) i.val else 0) +
              negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) * (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) i.val else 0) else 0) := by
          by_cases h : k - 1 ≤ 26
          · rw [if_pos h, hland_sem _ _ ((sSemT1_eval rnd hrnd10 (26 - (k - 1)) (by omega)).1 lF.val lF.isLt),
              hland_sem _ _ ((sSemT1_eval rnd hrnd10 (26 - (k - 1)) (by omega)).1 lF.val lF.isLt),
              packFin_mul_left, packFin_mul_left, packFin_add]
            apply congrArg packFin; funext i; simp only [h, ↓reduceIte]
          · rw [if_neg h]; symm; unfold packFin; simp [h]
        have h1c : (if k == 1 then (sSemT1All rnd 0 lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && bitNat (g4dSemRow j) rnd)) + (AspisG36.PackedCore.P - 1) * (sSemT1All rnd 0 lF.val &&& selectMaskFast 1080 (fun j => g4dSemLane j == ln.val && !bitNat (g4dSemRow j) rnd)) else 0) =
            packFin (fun i : Fin 1080 => if k == 1 then (if g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd 0 lF.val) i.val else 0) + (AspisG36.PackedCore.P - 1) * (if g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd then slot (sSemT1All rnd 0 lF.val) i.val else 0) else 0) := by
          by_cases h : (k == 1) = true
          · rw [if_pos h, hland_sem _ _ ((sSemT1_eval rnd hrnd10 0 (by decide)).1 lF.val lF.isLt),
              hland_sem _ _ ((sSemT1_eval rnd hrnd10 0 (by decide)).1 lF.val lF.isLt),
              packFin_mul_left, packFin_add]
            apply congrArg packFin; funext i; simp only [h, ↓reduceIte]
          · rw [if_neg h]; symm; unfold packFin; simp [h]
        have hR0 : (if q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val == 0 then 0 else q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val * packRange (fun j => if g4dSemLane j == ln.val && isInactNat (g4dSemRow j) then 1 else 0) 0 1080) =
            packFin (fun i : Fin 1080 => q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val * (if g4dSemLane i.val == ln.val && isInactNat (g4dSemRow i.val) then 1 else 0)) := by
          rw [packRange_eq_packFin _ 0 1080 (by decide)]
          by_cases hc : q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val = 0
          · rw [if_pos (by simp [hc])]; symm; unfold packFin; simp [hc]
          · rw [if_neg (by simp [hc]), packFin_mul_left]
            apply congrArg packFin; funext i; simp only [Nat.zero_add]
        rw [h0a, h0b, h1a, h1b, h1c, hR0]; simp only [packFin_add, fLane]
      rw [hl28_p, ← packFin_add, ← packFin_sum]
      apply congrArg (packFin fL28 + ·)
      refine Finset.sum_congr rfl fun ln _ => by simpa [Nat.zero_add] using hln_p ln
    have hfTot_lt : ∀ i : Fin 1080, fTot i < 2 ^ 80 := by
      intro i
      have hq4Scale_ltP : ∀ (c : ℕ) (a : Q4), q4LtP (q4Scale c a) := fun c ⟨a0, a1, a2, a3⟩ =>
        ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      have hq4Neg_ltP : ∀ (a : Q4), q4LtP (q4Neg a) := fun ⟨a0, a1, a2, a3⟩ =>
        ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
      have h1 : fL28 i < 2 ^ 31 := by
        unfold fL28 clearedLane28Limb; dsimp only
        split_ifs
        · decide
        · exact (q4Limb_ltP (hq4Scale_ltP _ _) _).trans (by decide)
      have hlane_lt : ∀ ln : Fin 9, fLane ln i < 10 * (2 ^ 31 * 2 ^ 32) := by
        intro ln
        have he19 : expNat (16 + ln.val) ≤ 19 := expNat_16_le_19 ln
        have hP : AspisG36.PackedCore.P < 2 ^ 31 := by decide
        have hm_lt : ∀ a b : ℕ, mulP a b < 2 ^ 31 := fun a b => (Nat.mod_lt _ (by decide)).trans hP
        have hn_lt : ∀ a : ℕ, negP a < 2 ^ 31 := fun a => (Nat.mod_lt _ (by decide)).trans hP
        have hprod_lt : ∀ c v : ℕ, c < 2 ^ 31 → v < 2 ^ 32 → c * v < 2 ^ 31 * 2 ^ 32 := fun c v hc hv => Nat.mul_lt_mul_of_lt_of_lt hc hv
        have hr0 : q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val < 2 ^ 31 :=
          (q4Limb_ltP (by unfold r0ClearedNegQ4; exact hq4Neg_ltP _) _).trans hP
        have hTerm1 : ∀ (c v : ℕ) (P1 P2 : Prop) [Decidable P1] [Decidable P2],
            c < 2 ^ 31 → v < 2 ^ 32 →
            (if P1 then c * (if P2 then v else 0) else 0) < 2 ^ 31 * 2 ^ 32 := by
          intro c v P1 P2 _ _ hc hv; split_ifs
          · exact hprod_lt c v hc hv
          · norm_num
          · norm_num
        have hTerm2 : ∀ (c1 c2 v : ℕ) (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3],
            c1 < 2 ^ 31 → c2 < 2 ^ 31 → v < 2 ^ 32 →
            (if P1 then c1 * (if P2 then v else 0) + c2 * (if P3 then v else 0) else 0) < 2 * (2 ^ 31 * 2 ^ 32) := by
          intro c1 c2 v P1 P2 P3 _ _ _ hc1 hc2 hv; split_ifs
          · have := hprod_lt c1 v hc1 hv; have := hprod_lt c2 v hc2 hv; omega
          · have := hprod_lt c1 v hc1 hv; omega
          · have := hprod_lt c2 v hc2 hv; omega
          · norm_num
          · norm_num
        unfold fLane; dsimp only
        have ha := hTerm1 (mulP (chooseFast (expNat (16 + ln.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k))
          (slot (sSemT0All rnd (expNat (16 + ln.val) - k) lF.val) i.val)
          (k ≤ expNat (16 + ln.val)) ((g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd) = true)
          (hm_lt _ _) ((bounds32N_spec (by decide) ((sSemT0_eval rnd hrnd10 (expNat (16 + ln.val) - k) (by omega)).1 lF.val lF.isLt)).2.2 i)
        have hb1 := hTerm2
          (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)))
          (negP (mulP (chooseFast (expNat (16 + ln.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))))
          (slot (sSemT0All rnd (expNat (16 + ln.val) - (k - 1)) lF.val) i.val)
          (k - 1 ≤ expNat (16 + ln.val))
          ((g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd) = true)
          ((g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd) = true)
          (hm_lt _ _) (hn_lt _) ((bounds32N_spec (by decide) ((sSemT0_eval rnd hrnd10 (expNat (16 + ln.val) - (k - 1)) (by omega)).1 lF.val lF.isLt)).2.2 i)
        have hc := hTerm1 (mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k))
          (slot (sSemT1All rnd (26 - k) lF.val) i.val)
          (k ≤ 26) ((g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd) = true)
          (hm_lt _ _) ((bounds32N_spec (by decide) ((sSemT1_eval rnd hrnd10 (26 - k) (by omega)).1 lF.val lF.isLt)).2.2 i)
        have hd1 := hTerm2
          (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)))
          (negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))))
          (slot (sSemT1All rnd (26 - (k - 1)) lF.val) i.val)
          (k - 1 ≤ 26)
          ((g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd) = true)
          ((g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd) = true)
          (hm_lt _ _) (hn_lt _) ((bounds32N_spec (by decide) ((sSemT1_eval rnd hrnd10 (26 - (k - 1)) (by omega)).1 lF.val lF.isLt)).2.2 i)
        have he1 : (if (k == 1) = true then
            (if (g4dSemLane i.val == ln.val && bitNat (g4dSemRow i.val) rnd) = true then slot (sSemT1All rnd 0 lF.val) i.val else 0) +
            (AspisG36.PackedCore.P - 1) * (if (g4dSemLane i.val == ln.val && !bitNat (g4dSemRow i.val) rnd) = true then slot (sSemT1All rnd 0 lF.val) i.val else 0) else 0) < 2 * (2 ^ 31 * 2 ^ 32) := by
          have hs := (bounds32N_spec (by decide) ((sSemT1_eval rnd hrnd10 0 (by decide)).1 lF.val lF.isLt)).2.2 i
          have hp1 : (AspisG36.PackedCore.P - 1) * slot (sSemT1All rnd 0 lF.val) i.val < 2 ^ 31 * 2 ^ 32 := hprod_lt _ _ (by omega) hs
          split_ifs <;> omega
        have hf1 : q4Limb (r0ClearedNegQ4 ln.val rnd k) lF.val * (if (g4dSemLane i.val == ln.val && isInactNat (g4dSemRow i.val)) = true then 1 else 0) < 2 ^ 31 * 2 ^ 32 := by
          split_ifs <;> omega
        omega
      have hsum_lt : (∑ ln : Fin 9, fLane ln i) < 9 * (10 * (2 ^ 31 * 2 ^ 32)) := by
        calc _ < ∑ _ln : Fin 9, 10 * (2 ^ 31 * 2 ^ 32) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ln _ => hlane_lt ln
          _ = 9 * (10 * (2 ^ 31 * 2 ^ 32)) := by simp
      unfold fTot; omega
    have hyb := bounds32N_spec (by decide : 1080 < 65536) (g4dYRow_bounds coord)
    have hqb := bounds48N_spec (by decide : 1080 < 65536) hqbd
    have hmod := packed_sum_mod_P_general fTot (fun _ => 0) (g4dYRow coord.val) q
      hfTot_lt hyb.1 hyb.2.1 hqb.1 hqb.2.1 (hasm_pack.symm.trans hsum_eq) j
    rw [← hmod]
    set lnJ : Fin 9 := ⟨(semanticCell j).1.val, hln9⟩
    set rowJ : Fin 1024 := (semanticCell j).2
    have hsingle : ∑ ln : Fin 9, fLane ln j = fLane lnJ j := by
      refine Finset.sum_eq_single lnJ ?_ (fun hm => absurd (Finset.mem_univ _) hm)
      intro ln _ hne
      have hne_val : g4dSemLane j.val ≠ ln.val := by rw [hsem_eq.2]; exact fun h => hne (Fin.ext h.symm)
      have hb : (g4dSemLane j.val == ln.val) = false := beq_false_of_ne hne_val
      simp only [fLane, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add, ite_self]
    have hlimb_add : ∀ u v : QM31, limb (u + v) lF = limb u lF + limb v lF := fun u v => limb_add' u v lF
    have hlimb_nat_mul : ∀ (c : ℕ) (w : QM31), limb ((c : QM31) * w) lF = (c : M31) * limb w lF := by
      have hgen : ∀ (l : Fin 4) (c : ℕ) (w : QM31), limb ((c : QM31) * w) l = (c : M31) * limb w l := by
        intro l c w
        have hc : (c : QM31) = qNatToQM31 (c, 0, 0, 0) := by apply qm31_ext_limb; intro t; fin_cases t <;> simp [qNatToQM31, limb]
        rw [hc, ← qMulCoeff_sum_eq, Fin.sum_univ_four]
        fin_cases l <;> simp [AspisG36.PackedCore.qMulCoeff]
      exact hgen lF
    have hgt : qNatToQM31 (g4dGdetTower lnJ.val) = qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + lnJ.val)) :=
      g4dGdetTower_cast lnJ.val lnJ.isLt
    have hhe19 : expNat (16 + lnJ.val) ≤ 19 := expNat_16_le_19 lnJ
    have hc4_pos : 1 ≤ c4.val := by change 1 ≤ coord.val / 4; omega
    unfold fTot; rw [hsingle, Nat.cast_add]
    have hL28_c : ((fL28 j : ℕ) : M31) =
        limb (-qEval56 witY0 (qCompNumB56 (semanticCell j).1) * qEval56 witY0 (qBalSem56 28 rowJ ⟨c4.val, by omega⟩)) lF := by
      unfold fL28; rw [hsem_eq.1, hsem_eq.2]; exact clearedLane28Limb_cast (semanticCell j).1 hln9 c4 hc4_pos rowJ lF
    have hln_true : (g4dSemLane j.val == lnJ.val) = true := by simp [hsem_eq.2, lnJ]
    have hFL_c : ((fLane lnJ j : ℕ) : M31) =
        limb (qEval56 witY0 (qGammaDet56 * qBalSem56 (16 + (semanticCell j).1.val) rowJ ⟨c4.val, by omega⟩) -
          qEval56 witY0 (qCompNumA56 (semanticCell j).1 * qBalSem56 27 rowJ ⟨c4.val, by omega⟩)) lF := by
      have hsem0 := qSemantics56_nonzero_eval (16 + lnJ.val) rowJ.val c4 hc4_pos (Or.inr ⟨by omega, by omega⟩)
      have hsem1 := qSemantics56_nonzero_eval 27 rowJ.val c4 hc4_pos (Or.inl rfl)
      dsimp only at hsem0 hsem1
      have hrnd_def : (c4.val - 1) / 27 = rnd := rfl
      have hk_def : (c4.val - 1) % 27 + 1 = k := rfl
      rw [hrnd_def, hk_def] at hsem0 hsem1
      have hwt0 : semWeightNat (16 + lnJ.val) rnd = semWeightNat 16 rnd := by
        unfold semWeightNat; simp [show 16 + lnJ.val ≠ 27 by omega]
      unfold fLane; simp only [hln_true, Bool.true_and, hsem_eq.1, Nat.cast_add]
      have hP1 : ((AspisG36.PackedCore.P - 1 : ℕ) : QM31) = -1 := natCast_P_sub_one_qm31
      have ht0_eq : ((if k ≤ expNat (16 + lnJ.val) then mulP (chooseFast (expNat (16 + lnJ.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k) * (if !bitNat rowJ.val rnd then slot (sSemT0All rnd (expNat (16 + lnJ.val) - k) lF.val) j.val else 0) else 0 : ℕ) : M31) +
          ((if k - 1 ≤ expNat (16 + lnJ.val) then mulP (chooseFast (expNat (16 + lnJ.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)) * (if bitNat rowJ.val rnd then slot (sSemT0All rnd (expNat (16 + lnJ.val) - (k - 1)) lF.val) j.val else 0) + negP (mulP (chooseFast (expNat (16 + lnJ.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) * (if !bitNat rowJ.val rnd then slot (sSemT0All rnd (expNat (16 + lnJ.val) - (k - 1)) lF.val) j.val else 0) else 0 : ℕ) : M31) =
          limb (qEval56 witY0 (qGammaDet56 * qSemantics56 (16 + lnJ.val) rowJ.val ⟨c4.val, by omega⟩)) lF := by
        rw [map_mul, witGamma_consts_cast.1, hsem0, hwt0, witSemLin_lane_eq lnJ.val rowJ.val rnd lnJ.isLt,
          show ((16 + lnJ.val == 27) && (k == 1)) = false by simp; omega]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hs0_k : ∀ m < 20, ((slot (sSemT0All rnd m lF.val) j.val : ℕ) : M31) =
            limb (qNatToQM31 g4dGdet * qNatToQM31 (semTowerNat (16 + lnJ.val)) * witSemPref rowJ.val rnd * witSemLin 16 rowJ.val rnd ^ m) lF := fun m hm => by
          rw [← limb_qSlot4, (sSemT0_eval rnd hrnd10 m hm).2 j, hsem_eq.1, hsem_eq.2, hgt]
        have hA : ((if k ≤ expNat (16 + lnJ.val) then mulP (chooseFast (expNat (16 + lnJ.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k) * (if !bitNat rowJ.val rnd then slot (sSemT0All rnd (expNat (16 + lnJ.val) - k) lF.val) j.val else 0) else 0 : ℕ) : M31) =
            limb (if k ≤ expNat (16 + lnJ.val) ∧ !bitNat rowJ.val rnd then
              qNatToQM31 g4dGdet * (qNatToQM31 (semTowerNat (16 + lnJ.val)) * witSemPref rowJ.val rnd *
              (((mulP (chooseFast (expNat (16 + lnJ.val)) k % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) k) : ℕ) : QM31) * witSemLin 16 rowJ.val rnd ^ (expNat (16 + lnJ.val) - k))) else 0) lF := by
          by_cases hk : k ≤ expNat (16 + lnJ.val)
          · cases hb : bitNat rowJ.val rnd
            · simp only [hk, Bool.not_false, ↓reduceIte, and_self, Nat.cast_mul, hs0_k (expNat (16 + lnJ.val) - k) (by omega), ← hlimb_nat_mul]; apply congrArg (fun x => limb x lF); ring
            · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_false, mul_zero, Nat.cast_zero, limb_zero']
          · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1)]; simp [limb_zero']
        have hB : ((if k - 1 ≤ expNat (16 + lnJ.val) then mulP (chooseFast (expNat (16 + lnJ.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)) * (if bitNat rowJ.val rnd then slot (sSemT0All rnd (expNat (16 + lnJ.val) - (k - 1)) lF.val) j.val else 0) + negP (mulP (chooseFast (expNat (16 + lnJ.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) * (if !bitNat rowJ.val rnd then slot (sSemT0All rnd (expNat (16 + lnJ.val) - (k - 1)) lF.val) j.val else 0) else 0 : ℕ) : M31) =
            limb (if k - 1 ≤ expNat (16 + lnJ.val) then
              qNatToQM31 g4dGdet * (qNatToQM31 (semTowerNat (16 + lnJ.val)) * witSemPref rowJ.val rnd *
              ((if bitNat rowJ.val rnd then ((mulP (chooseFast (expNat (16 + lnJ.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1)) : ℕ) : QM31)
                else ((negP (mulP (chooseFast (expNat (16 + lnJ.val)) (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 16 rnd) (k - 1))) : ℕ) : QM31)) * witSemLin 16 rowJ.val rnd ^ (expNat (16 + lnJ.val) - (k - 1)))) else 0) lF := by
          by_cases hk : k - 1 ≤ expNat (16 + lnJ.val)
          · cases hb : bitNat rowJ.val rnd
            · simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_zero, zero_add, Nat.cast_mul, hs0_k (expNat (16 + lnJ.val) - (k - 1)) (by omega), ← hlimb_nat_mul]; apply congrArg (fun x => limb x lF); ring
            · simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero, Nat.cast_mul, hs0_k (expNat (16 + lnJ.val) - (k - 1)) (by omega), ← hlimb_nat_mul]; apply congrArg (fun x => limb x lF); ring
          · rw [ite_eq_right hk, ite_eq_right hk]; simp [limb_zero']
        rw [hA, hB, ← hlimb_add]; apply congrArg (fun x => limb x lF); simp only [mul_add, mul_ite, mul_zero]
      have ht1_eq : ((if k ≤ 26 then mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k) * (if !bitNat rowJ.val rnd then slot (sSemT1All rnd (26 - k) lF.val) j.val else 0) else 0 : ℕ) : M31) +
          ((if k - 1 ≤ 26 then mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)) * (if bitNat rowJ.val rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) j.val else 0) + negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) * (if !bitNat rowJ.val rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) j.val else 0) else 0 : ℕ) : M31) +
          ((if (k == 1) = true then (if bitNat rowJ.val rnd then slot (sSemT1All rnd 0 lF.val) j.val else 0) + (AspisG36.PackedCore.P - 1) * (if !bitNat rowJ.val rnd then slot (sSemT1All rnd 0 lF.val) j.val else 0) else 0 : ℕ) : M31) =
          limb (-qEval56 witY0 (qCompNumA56 (semanticCell j).1 * qSemantics56 27 rowJ.val ⟨c4.val, by omega⟩)) lF := by
        rw [map_mul, (witGamma_consts_cast.2 (semanticCell j).1 hln9).1, hsem1]
        have htw27 : qNatToQM31 (semTowerNat 27) = 1 := rfl
        rw [htw27, one_mul, show expNat 27 = 26 from rfl, show (27 == 27) = true from rfl, Bool.true_and]
        have hs1_k : ∀ m < 27, ((slot (sSemT1All rnd m lF.val) j.val : ℕ) : M31) =
            limb (-qNatToQM31 (g4dCompA lnJ.val) * witSemPref rowJ.val rnd * witSemLin 27 rowJ.val rnd ^ m) lF := fun m hm => by
          rw [← limb_qSlot4, (sSemT1_eval rnd hrnd10 m hm).2 j, hsem_eq.1, hsem_eq.2, g4dNegCompA, q4Neg_cast]
        have hA : ((if k ≤ 26 then mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k) * (if !bitNat rowJ.val rnd then slot (sSemT1All rnd (26 - k) lF.val) j.val else 0) else 0 : ℕ) : M31) =
            limb (if k ≤ 26 ∧ !bitNat rowJ.val rnd then
              -qNatToQM31 (g4dCompA lnJ.val) * (witSemPref rowJ.val rnd *
              (((mulP (chooseFast 26 k % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) k) : ℕ) : QM31) * witSemLin 27 rowJ.val rnd ^ (26 - k))) else 0) lF := by
          by_cases hk : k ≤ 26
          · cases hb : bitNat rowJ.val rnd
            · simp only [hk, Bool.not_false, ↓reduceIte, and_self, Nat.cast_mul, hs1_k (26 - k) (by omega), ← hlimb_nat_mul]; apply congrArg (fun x => limb x lF); ring
            · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_false, mul_zero, Nat.cast_zero, limb_zero']
          · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1)]; simp [limb_zero']
        have hB : ((if k - 1 ≤ 26 then mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)) * (if bitNat rowJ.val rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) j.val else 0) + negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) * (if !bitNat rowJ.val rnd then slot (sSemT1All rnd (26 - (k - 1)) lF.val) j.val else 0) else 0 : ℕ) : M31) =
            limb (if k - 1 ≤ 26 then
              -qNatToQM31 (g4dCompA lnJ.val) * (witSemPref rowJ.val rnd *
              ((if bitNat rowJ.val rnd then ((mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1)) : ℕ) : QM31)
                else ((negP (mulP (chooseFast 26 (k - 1) % AspisG36.PackedCore.P) (powP (semWeightNat 27 rnd) (k - 1))) : ℕ) : QM31)) * witSemLin 27 rowJ.val rnd ^ (26 - (k - 1)))) else 0) lF := by
          by_cases hk : k - 1 ≤ 26
          · cases hb : bitNat rowJ.val rnd
            · simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_zero, zero_add, Nat.cast_mul, hs1_k (26 - (k - 1)) (by omega), ← hlimb_nat_mul]; apply congrArg (fun x => limb x lF); ring
            · simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero, Nat.cast_mul, hs1_k (26 - (k - 1)) (by omega), ← hlimb_nat_mul]; apply congrArg (fun x => limb x lF); ring
          · rw [ite_eq_right hk, ite_eq_right hk]; simp [limb_zero']
        have hC : ((if (k == 1) = true then (if bitNat rowJ.val rnd then slot (sSemT1All rnd 0 lF.val) j.val else 0) + (AspisG36.PackedCore.P - 1) * (if !bitNat rowJ.val rnd then slot (sSemT1All rnd 0 lF.val) j.val else 0) else 0 : ℕ) : M31) =
            limb (if (k == 1) = true then
              -qNatToQM31 (g4dCompA lnJ.val) * (witSemPref rowJ.val rnd *
              (if bitNat rowJ.val rnd then (1 : QM31) else ((AspisG36.PackedCore.P - 1 : ℕ) : QM31))) else 0) lF := by
          by_cases hk : (k == 1) = true
          · cases hb : bitNat rowJ.val rnd
            · simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add, Nat.cast_mul, hs1_k 0 (by decide), ← hlimb_nat_mul, pow_zero, mul_one]; apply congrArg (fun x => limb x lF); ring
            · simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero, hs1_k 0 (by decide), pow_zero, mul_one]
          · rw [ite_eq_right hk, ite_eq_right hk]; simp [limb_zero']
        rw [hA, hB, hC, ← hlimb_add, ← hlimb_add]; apply congrArg (fun x => limb x lF)
        rw [← neg_mul]; simp only [mul_add, mul_ite, mul_zero]; rfl
      have hR0_eq : ((q4Limb (r0ClearedNegQ4 lnJ.val rnd k) lF.val * (if isInactNat rowJ.val then 1 else 0) : ℕ) : M31) =
          if decide (¬ R0P.CopyActiveRow rowJ) then
            limb (-(qEval56 witY0 (qGammaDet56 * qSemantics56 (16 + lnJ.val) 0 ⟨c4.val, by omega⟩) -
              qEval56 witY0 (qCompNumA56 (semanticCell j).1 * qSemantics56 27 0 ⟨c4.val, by omega⟩))) lF
          else 0 := by
        rw [isInactNat_iff_not_active rowJ]
        split_ifs
        · rw [mul_one, q4Limb_cast, r0ClearedNegQ4_cast (semanticCell j).1 hln9 c4 hc4_pos]
        · simp
      have hrearr : ∀ a b c d e f : M31, a + b + c + d + e + f = (a + b) + (c + d + e) + f := fun a b c d e f => by ring
      rw [hrearr, ht0_eq, ht1_eq, hR0_eq]
      unfold qBalSem56; split_ifs
      · rw [← hlimb_add, ← hlimb_add]; apply congrArg (fun x => limb x lF); simp only [map_sub, map_mul]; ring
      · rw [add_zero, ← hlimb_add]; apply congrArg (fun x => limb x lF); simp only [map_sub, map_mul]; ring
    rw [hL28_c, hFL_c, ← hlimb_add]
    unfold qClearedComp56; apply congrArg (fun x => limb x lF); simp only [map_sub, map_mul]; ring

/-! ## 6. `R + C_own * K = Y_sem`, Pivoted LU `R.det ≠ 0`, Schur Complement, and `g4d_real_failFrac_le` -/

private def g4dRRow (coord : ℕ) : ℕ :=
  if coord < 540 then g4dRRows0.getD 0 coord else g4dRRows1.getD 0 (coord - 540)

private def R_mat : Matrix (Fin 1080) (Fin 1080) M31 :=
  Matrix.of fun i j => ((slot (g4dRRow i.val) j.val : ℕ) : M31)

private theorem g4dRRow_bounds (coord : Fin 1080) :
    checkSlotBounds32N 1080 g4dHi32_1080 (g4dRRow coord.val) = true := by
  unfold g4dRRow
  by_cases h : coord.val < 540
  · rw [if_pos h]
    have hall : allRange g4dRCheckPred0 0 540 = true := by
      have h1 := g4dRRows0_ok; unfold g4dRRows0_ok_prop at h1
      simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h1; exact h1
    exact allRange_spec hall coord.val (Nat.zero_le _) h
  · rw [if_neg h]
    have hall : allRange g4dRCheckPred1 0 540 = true := by
      have h1 := g4dRRows1_ok; unfold g4dRRows1_ok_prop at h1
      simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h1; exact h1
    exact allRange_spec hall (coord.val - 540) (Nat.zero_le _) (by omega)

private def g4dKLnTreeOf (ln : ℕ) : BTree ℕ :=
  match ln with
  | 0 => g4dKLn0 | 1 => g4dKLn1 | 2 => g4dKLn2
  | 3 => g4dKLn3 | 4 => g4dKLn4 | 5 => g4dKLn5
  | 6 => g4dKLn6 | 7 => g4dKLn7 | _ => g4dKLn8

private theorem g4dKLn_checks (ln : Fin 9) :
    let lo := g4dLaneLo ln.val
    let n_ln := g4dLaneLen ln.val
    let d := g4dLaneDim ln.val
    ∀ p < d,
      checkSlotBounds32N n_ln (hiMaskFast n_ln 32) ((g4dKLnTreeOf ln.val).getD 0 p) = true ∧
      (g4dKLnTreeOf ln.val).getD 0 p = packRange (fun off => kExpectedEntry p (lo + off)) 0 n_ln := by
  have helper : ∀ (lo n_ln d : ℕ) (kTree : BTree ℕ),
      allRange (fun p => let row := kTree.getD 0 p
        checkSlotBounds32N n_ln (hiMaskFast n_ln 32) row && (row == packRange (fun off => kExpectedEntry p (lo + off)) 0 n_ln)) 0 d = true →
      ∀ p < d, checkSlotBounds32N n_ln (hiMaskFast n_ln 32) (kTree.getD 0 p) = true ∧
        kTree.getD 0 p = packRange (fun off => kExpectedEntry p (lo + off)) 0 n_ln := by
    intro lo n_ln d kTree hall p hp
    have h := allRange_spec hall p (Nat.zero_le _) (by omega); simpa [Bool.and_eq_true, beq_iff_eq] using h
  fin_cases ln
  · refine helper 0 480 112 g4dKLn0 ?_; have h := g4dKLn0_ok; unfold g4dKLn0_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 480 240 112 g4dKLn1 ?_; have h := g4dKLn1_ok; unfold g4dKLn1_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 720 139 112 g4dKLn2 ?_; have h := g4dKLn2_ok; unfold g4dKLn2_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 859 109 112 g4dKLn3 ?_; have h := g4dKLn3_ok; unfold g4dKLn3_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 968 24 68 g4dKLn4 ?_; have h := g4dKLn4_ok; unfold g4dKLn4_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 992 24 68 g4dKLn5 ?_; have h := g4dKLn5_ok; unfold g4dKLn5_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 1016 32 68 g4dKLn6 ?_; have h := g4dKLn6_ok; unfold g4dKLn6_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 1048 16 46 g4dKLn7 ?_; have h := g4dKLn7_ok; unfold g4dKLn7_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  · refine helper 1064 16 46 g4dKLn8 ?_; have h := g4dKLn8_ok; unfold g4dKLn8_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h

private theorem dotPackedRow_packFin {n d : ℕ} (hn : n < 65536) (hd : d ≤ 112)
    (cRow : ℕ) (kRows : BTree ℕ)
    (hc : checkSlotBounds32N d (hiMaskFast d 32) cRow = true)
    (hk : ∀ p < d, checkSlotBounds32N n (hiMaskFast n 32) (kRows.getD 0 p) = true) :
    dotPackedRow cRow kRows d =
      packFin (fun off : Fin n => ∑ p : Fin d, slot cRow p.val * slot (kRows.getD 0 p.val) off.val) := by
  unfold dotPackedRow
  rw [sumRange_eq_fin _ 0 d (by omega), ← packFin_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Nat.zero_add]
  have hslot_eq : (cRow >>> (80 * p.val)) &&& SLOT_MASK = slot cRow p.val := rfl
  rw [hslot_eq]
  have hite : (if slot cRow p.val == 0 then 0 else slot cRow p.val * kRows.getD 0 p.val) =
      slot cRow p.val * kRows.getD 0 p.val := by
    by_cases hs : slot cRow p.val = 0
    · simp [hs]
    · rw [beq_false_of_ne hs]; rfl
  conv_lhs => rw [hite, ← packFin_slot (kRows.getD 0 p.val) (bounds32N_spec hn (hk p.val p.isLt)).1, packFin_mul_left]

private theorem shift_packFin_eq {lo len N : ℕ} (hle : lo + len ≤ N) (f : Fin len → ℕ) :
    packFin f <<< (80 * lo) =
      packFin (fun j : Fin N => if h : lo ≤ j.val ∧ j.val < lo + len then f ⟨j.val - lo, by omega⟩ else 0) := by
  unfold packFin
  rw [Nat.shiftLeft_eq, Finset.sum_mul]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun k : Fin len => (⟨lo + k.val, by omega⟩ : Fin N)))]
  · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    simp only [show lo ≤ lo + k.val ∧ lo + k.val < lo + len by omega, ↓reduceDIte,
      show (⟨lo + k.val - lo, by omega⟩ : Fin len) = k from Fin.ext (by dsimp; omega)]
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  · intro j _ hj
    have hnot : ¬ (lo ≤ j.val ∧ j.val < lo + len) := fun ⟨h1, h2⟩ =>
      hj (Finset.mem_image.mpr ⟨⟨j.val - lo, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    simp [hnot]

private theorem R_add_CK_eq_Y : R_mat + C_own * K_mat = Y_sem := by
  ext coord j
  rw [Matrix.add_apply, Matrix.mul_apply, ← g4dYRow_eval coord j]
  unfold R_mat; simp only [Matrix.of_apply]
  have hevalR : ∃ q : ℕ,
      checkSlotBounds48N 1080 g4dHi48_1080 q = true ∧
      g4dRRow coord.val + g4dCKRowSum0 coord.val = g4dYRow coord.val + AspisG36.PackedCore.P * q := by
    by_cases h0 : coord.val < 270
    · have hall : allRange g4dEvalR0Pred 0 270 = true := by
        have h := g4dEvalR0_ok; unfold g4dEvalR0_ok_prop at h
        simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
      have h := allRange_spec hall coord.val (Nat.zero_le _) h0
      unfold g4dEvalR0Pred at h; rw [Nat.zero_add, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨g4dQEvalR0.getD 0 coord.val, h.1, ?_⟩
      unfold g4dRRow g4dYRow; rw [if_pos (by omega), if_pos (by omega)]; exact h.2
    · by_cases h1 : coord.val < 540
      · have hall : allRange g4dEvalR1Pred 0 270 = true := by
          have h := g4dEvalR1_ok; unfold g4dEvalR1_ok_prop at h
          simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
        have h := allRange_spec hall (coord.val - 270) (Nat.zero_le _) (by omega)
        unfold g4dEvalR1Pred at h
        have hc : 270 + (coord.val - 270) = coord.val := by omega
        rw [hc, Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨g4dQEvalR1.getD 0 (coord.val - 270), h.1, ?_⟩
        unfold g4dRRow g4dYRow; rw [if_pos (by omega), if_pos (by omega)]; exact h.2
      · by_cases h2 : coord.val < 810
        · have hall : allRange g4dEvalR2Pred 0 270 = true := by
            have h := g4dEvalR2_ok; unfold g4dEvalR2_ok_prop at h
            simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
          have h := allRange_spec hall (coord.val - 540) (Nat.zero_le _) (by omega)
          unfold g4dEvalR2Pred at h
          have hc : 540 + (coord.val - 540) = coord.val := by omega
          rw [hc, Nat.zero_add, Bool.and_eq_true, beq_iff_eq] at h
          refine ⟨g4dQEvalR2.getD 0 (coord.val - 540), h.1, ?_⟩
          unfold g4dRRow g4dYRow; rw [if_neg (by omega), if_neg (by omega)]; exact h.2
        · have hall : allRange g4dEvalR3Pred 0 270 = true := by
            have h := g4dEvalR3_ok; unfold g4dEvalR3_ok_prop at h
            simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
          have h := allRange_spec hall (coord.val - 810) (Nat.zero_le _) (by omega)
          unfold g4dEvalR3Pred at h
          have hc1 : 810 + (coord.val - 810) = coord.val := by omega
          have hc2 : 270 + (coord.val - 810) = coord.val - 540 := by omega
          rw [hc1, hc2, Bool.and_eq_true, beq_iff_eq] at h
          refine ⟨g4dQEvalR3.getD 0 (coord.val - 810), h.1, ?_⟩
          unfold g4dRRow g4dYRow; rw [if_neg (by omega), if_neg (by omega)]; exact h.2
  rcases hevalR with ⟨q, hqbd, hsum_eq⟩
  let laneTerm : Fin 9 → Fin 1080 → ℕ := fun ln col =>
    if h : g4dLaneLo ln.val ≤ col.val ∧ col.val < g4dLaneLo ln.val + g4dLaneLen ln.val then
      ∑ p : Fin (g4dLaneDim ln.val),
        slot ((g4dCOwnTreeOf ln.val).getD 0 coord.val) p.val *
          slot ((g4dKLnTreeOf ln.val).getD 0 p.val) (col.val - g4dLaneLo ln.val)
    else 0
  let fTot : Fin 1080 → ℕ := fun col => slot (g4dRRow coord.val) col.val + ∑ ln : Fin 9, laneTerm ln col
  have hck_pack : g4dRRow coord.val + g4dCKRowSum0 coord.val = packFin fTot := by
    have hdot : ∀ ln : Fin 9,
        dotPackedRow ((g4dCOwnTreeOf ln.val).getD 0 coord.val) (g4dKLnTreeOf ln.val) (g4dLaneDim ln.val) <<< (80 * g4dLaneLo ln.val) =
          packFin (laneTerm ln) := by
      intro ln
      have hd_le : g4dLaneDim ln.val ≤ 112 := by fin_cases ln <;> decide
      have hn_lt : g4dLaneLen ln.val < 65536 := by fin_cases ln <;> decide
      have hle : g4dLaneLo ln.val + g4dLaneLen ln.val ≤ 1080 := by fin_cases ln <;> decide
      rw [dotPackedRow_packFin hn_lt hd_le _ _ (g4dCOwnLn_eval ln coord).1 (fun p hp => (g4dKLn_checks ln p hp).1),
          shift_packFin_eq hle]
    have h0 : dotPackedRow (g4dCOwnLn0.getD 0 coord.val) g4dKLn0 112 = packFin (laneTerm 0) := by
      have h := hdot 0
      change dotPackedRow (g4dCOwnLn0.getD 0 coord.val) g4dKLn0 112 <<< (80 * 0) = packFin (laneTerm 0) at h
      simpa only [Nat.mul_zero, Nat.shiftLeft_zero] using h
    have h1 : dotPackedRow (g4dCOwnLn1.getD 0 coord.val) g4dKLn1 112 <<< (80 * 480) = packFin (laneTerm 1) := hdot 1
    have h2 : dotPackedRow (g4dCOwnLn2.getD 0 coord.val) g4dKLn2 112 <<< (80 * 720) = packFin (laneTerm 2) := hdot 2
    have h3 : dotPackedRow (g4dCOwnLn3.getD 0 coord.val) g4dKLn3 112 <<< (80 * 859) = packFin (laneTerm 3) := hdot 3
    have h4 : dotPackedRow (g4dCOwnLn4.getD 0 coord.val) g4dKLn4 68 <<< (80 * 968) = packFin (laneTerm 4) := hdot 4
    have h5 : dotPackedRow (g4dCOwnLn5.getD 0 coord.val) g4dKLn5 68 <<< (80 * 992) = packFin (laneTerm 5) := hdot 5
    have h6 : dotPackedRow (g4dCOwnLn6.getD 0 coord.val) g4dKLn6 68 <<< (80 * 1016) = packFin (laneTerm 6) := hdot 6
    have h7 : dotPackedRow (g4dCOwnLn7.getD 0 coord.val) g4dKLn7 46 <<< (80 * 1048) = packFin (laneTerm 7) := hdot 7
    have h8 : dotPackedRow (g4dCOwnLn8.getD 0 coord.val) g4dKLn8 46 <<< (80 * 1064) = packFin (laneTerm 8) := hdot 8
    unfold g4dCKRowSum0
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    have hR_pack : g4dRRow coord.val = packFin (fun col : Fin 1080 => slot (g4dRRow coord.val) col.val) :=
      (packFin_slot _ (bounds32N_spec (by decide : 1080 < 65536) (g4dRRow_bounds coord)).1).symm
    rw [hR_pack]; simp only [packFin_add]
    apply congrArg packFin; funext col; unfold fTot
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Nat.add_assoc]; rfl
  have hfTot_lt : ∀ col : Fin 1080, fTot col < 2 ^ 80 := by
    intro col
    have hRlt : slot (g4dRRow coord.val) col.val < 2 ^ 32 := (bounds32N_spec (by decide) (g4dRRow_bounds coord)).2.2 col
    have hlt_ln : ∀ ln : Fin 9, laneTerm ln col < 112 * (2 ^ 32 * 2 ^ 32) := by
      intro ln; unfold laneTerm
      split_ifs with h
      · have hd_le : g4dLaneDim ln.val ≤ 112 := by fin_cases ln <;> decide
        have hn_lt : g4dLaneLen ln.val < 65536 := by fin_cases ln <;> decide
        calc ∑ p : Fin (g4dLaneDim ln.val), _
            < ∑ _p : Fin (g4dLaneDim ln.val), 2 ^ 32 * 2 ^ 32 := Finset.sum_lt_sum_of_nonempty
              ⟨⟨0, by fin_cases ln <;> decide⟩, Finset.mem_univ _⟩ fun p _ =>
                Nat.mul_lt_mul_of_lt_of_lt
                  ((bounds32N_spec (by omega) (g4dCOwnLn_eval ln coord).1).2.2 p)
                  ((bounds32N_spec hn_lt (g4dKLn_checks ln p.val p.isLt).1).2.2 ⟨col.val - g4dLaneLo ln.val, by omega⟩)
          _ = g4dLaneDim ln.val * (2 ^ 32 * 2 ^ 32) := by simp
          _ ≤ 112 * (2 ^ 32 * 2 ^ 32) := Nat.mul_le_mul_right _ hd_le
      · decide
    have hsum_lt : ∑ ln : Fin 9, laneTerm ln col < 9 * (112 * (2 ^ 32 * 2 ^ 32)) := by
      calc _ < ∑ _ln : Fin 9, 112 * (2 ^ 32 * 2 ^ 32) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ln _ => hlt_ln ln
        _ = 9 * (112 * (2 ^ 32 * 2 ^ 32)) := by simp
    unfold fTot; omega
  have hyb := bounds32N_spec (by decide : 1080 < 65536) (g4dYRow_bounds coord)
  have hqb := bounds48N_spec (by decide : 1080 < 65536) hqbd
  have hmod := packed_sum_mod_P_general fTot (fun _ => 0) (g4dYRow coord.val) q
    hfTot_lt hyb.1 hyb.2.1 hqb.1 hqb.2.1 (hck_pack.symm.trans hsum_eq) j
  rw [← hmod]; unfold fTot; rw [Nat.cast_add]
  apply congrArg (((slot (g4dRRow coord.val) j.val : ℕ) : M31) + ·)
  -- Match ∑ ln, laneTerm ln j with (C_own * K_mat) coord j!
  have hj_ln9 : g4dSemLane j.val < 9 := by
    have hall : allRange (fun c => g4dSemLane c < 9) 0 1080 = true := by decide
    exact of_decide_eq_true (allRange_spec hall j.val (Nat.zero_le _) j.isLt)
  set lnJ : Fin 9 := ⟨g4dSemLane j.val, hj_ln9⟩
  have hspan_in : g4dLaneLo lnJ.val ≤ j.val ∧ j.val < g4dLaneLo lnJ.val + g4dLaneLen lnJ.val := by
    have hall : allRange (fun c =>
        let ln := g4dSemLane c; g4dLaneLo ln ≤ c && c < g4dLaneLo ln + g4dLaneLen ln) 0 1080 = true := by decide
    have h := allRange_spec hall j.val (Nat.zero_le _) j.isLt
    simpa [Bool.and_eq_true, decide_eq_true_eq, lnJ] using h
  have hspan_uniq : ∀ ln : Fin 9, ln ≠ lnJ → ¬ (g4dLaneLo ln.val ≤ j.val ∧ j.val < g4dLaneLo ln.val + g4dLaneLen ln.val) := by
    intro ln hne ⟨hlo, hhi⟩
    have h1 := allRange_spec (allRange_spec g4dSemSpan_ok ln.val (Nat.zero_le _) ln.isLt) (j.val - g4dLaneLo ln.val) (Nat.zero_le _) (by omega)
    rw [show g4dLaneLo ln.val + (j.val - g4dLaneLo ln.val) = j.val by omega, beq_iff_eq] at h1
    exact hne (Fin.ext h1.symm)
  have hsum_single : ∑ ln : Fin 9, laneTerm ln j = laneTerm lnJ j :=
    Finset.sum_eq_single lnJ (fun ln _ hne => by unfold laneTerm; rw [dif_neg (hspan_uniq ln hne)])
      (fun hm => absurd (Finset.mem_univ _) hm)
  rw [hsum_single]; unfold laneTerm; rw [dif_pos hspan_in, Nat.cast_sum]
  -- Now match ∑ p : Fin (g4dLaneDim lnJ), C_ownLn[p] * KLn[p, j - lo] with ∑ k : Fin 744, C_own coord k * K_mat k j!
  have hb_ok := allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).2 lnJ.val (Nat.zero_le _) lnJ.isLt
  let emb : Fin (g4dLaneDim lnJ.val) → Fin 744 := fun p => ⟨blockIdx744 lnJ.val p.val, by
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p.val (Nat.zero_le _) (by have := p.isLt; omega))).1⟩
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ h
    have h1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p₁.val (Nat.zero_le _) (by have := p₁.isLt; omega))).2
    have h2 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p₂.val (Nat.zero_le _) (by have := p₂.isLt; omega))).2
    have hpair : (lnJ.val, p₁.val) = (lnJ.val, p₂.val) := by rw [← h1, ← h2]; exact congrArg invBlockIdx744 (congrArg Fin.val h)
    exact Fin.ext (congrArg Prod.snd hpair)
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_mul]
    have hinv := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (allRange_spec hb_ok p.val (Nat.zero_le _) (by have := p.isLt; omega))).2
    have hC_eq : C_own coord (emb p) = ((slot ((g4dCOwnTreeOf lnJ.val).getD 0 coord.val) p.val : ℕ) : M31) := by
      rw [(g4dCOwnLn_eval lnJ coord).2 p]
      unfold C_own; simp only [Matrix.of_apply, M_wit_entry_ge744]
      have hcol := g4dCol_of_blockIdx744 lnJ.val p.val lnJ.isLt p.isLt
      have hln_eq : g4dColLane ⟨(emb p).val, by omega⟩ = ⟨lnJ.val, by omega⟩ := Fin.ext hcol.1
      have hrow_eq : g4dColRow ⟨(emb p).val, by omega⟩ =
          ⟨g4dOwnRow p.val, g4dOwnRow_lt_1024 p.val (lt_of_lt_of_le p.isLt (g4dLaneDim_le_112 lnJ.val))⟩ := Fin.ext hcol.2
      rw [hln_eq, hrow_eq]
    have hK_eq : K_mat (emb p) j = ((slot ((g4dKLnTreeOf lnJ.val).getD 0 p.val) (j.val - g4dLaneLo lnJ.val) : ℕ) : M31) := by
      unfold K_mat; simp only [Matrix.of_apply, emb, hinv, show g4dSemLane j.val = lnJ.val from rfl, ↓reduceIte]
      rw [(g4dKLn_checks lnJ p.val p.isLt).2]
      have hn_le : g4dLaneLen lnJ.val ≤ 2 ^ 15 := g4dLaneLen_le_pow15 lnJ
      rw [slot_packRange_zero hn_le _ (fun off => by
        unfold kExpectedEntry; exact (slot_lt _ _)) ⟨j.val - g4dLaneLo lnJ.val, by omega⟩]
      unfold kExpectedEntry
      rw [show g4dLaneLo lnJ.val + (j.val - g4dLaneLo lnJ.val) = j.val by omega]; rfl
    rw [hC_eq, hK_eq]
  · intro k _ hk
    unfold K_mat; simp only [Matrix.of_apply]
    by_cases hln : g4dSemLane j.val = (invBlockIdx744 k.val).1
    · exfalso; apply hk
      have hbij := allRange_spec (Bool.and_eq_true _ _ |>.mp blockIdx744_bij_check).1 k.val (Nat.zero_le _) k.isLt
      dsimp only at hbij; rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hbij
      refine Finset.mem_image.mpr ⟨⟨(invBlockIdx744 k.val).2, by rw [show lnJ.val = (invBlockIdx744 k.val).1 from hln]; exact hbij.1.2⟩,
        Finset.mem_univ _, Fin.ext (by dsimp [emb]; rw [show lnJ.val = (invBlockIdx744 k.val).1 from hln]; exact hbij.2)⟩
    · rw [if_neg hln, mul_zero]

/-! ### Pivoted LU `R_mat.det ≠ 0` and Schur-Complement Closure -/

private def g4dPermEquiv : Equiv.Perm (Fin 1080) where
  toFun i := ⟨g4dPermTree.getD 0 i.val,
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
      (allRange_spec g4dPerm_ok i.val (Nat.zero_le _) i.isLt)).1).1).1⟩
  invFun i := ⟨g4dInvPermTree.getD 0 i.val,
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
      (allRange_spec g4dPerm_ok i.val (Nat.zero_le _) i.isLt)).1).1).2⟩
  left_inv i := Fin.ext (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
    (allRange_spec g4dPerm_ok i.val (Nat.zero_le _) i.isLt)).1).2)
  right_inv i := Fin.ext (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp
    (allRange_spec g4dPerm_ok i.val (Nat.zero_le _) i.isLt)).2)

private theorem R_mat_det_ne_zero : R_mat.det ≠ 0 := by
  have hU : checkUShifted 1080 (hiMaskFast 1080 32) g4dUShifted = true := by
    have h := g4dUShifted_ok; unfold g4dUShifted_ok_prop at h
    simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h; exact h
  have hlu_row : ∀ i : Fin 1080, ∃ (lRow : BTree ℕ) (qP : ℕ),
      checkLURow 1080 (hiMaskFast 1080 48) g4dUShifted i.val lRow (g4dRRow (g4dPermEquiv i).val) qP = true := by
    have helper : ∀ (lo len : ℕ) (lq : BTree (ℕ × ℕ)) (i : Fin 1080),
        allRange (fun off =>
          let idx := lo + off
          let (lPack, qP) := lq.getD (0, 0) off
          let rIdx := g4dPermTree.getD 0 idx
          let rRow := if rIdx < 540 then g4dRRows0.getD 0 rIdx else g4dRRows1.getD 0 (rIdx - 540)
          checkLURowPack32 1080 g4dHi48_1080 g4dUShifted idx lPack rRow qP) 0 len = true →
        lo ≤ i.val → i.val < lo + len →
        ∃ (lRow : BTree ℕ) (qP : ℕ),
          checkLURow 1080 (hiMaskFast 1080 48) g4dUShifted i.val lRow (g4dRRow (g4dPermEquiv i).val) qP = true := by
      intro lo len lq i hall hlo hhi
      have h := allRange_spec hall (i.val - lo) (Nat.zero_le _) (by omega)
      have hc : lo + (i.val - lo) = i.val := by omega
      rw [hc] at h
      refine ⟨lPackToBTree (i.val + 1) (lq.getD (0, 0) (i.val - lo)).1, (lq.getD (0, 0) (i.val - lo)).2, ?_⟩
      exact checkLURowPack32_imp_checkLURow (by omega) g4dUShifted _ _ _ h
    intro i
    by_cases h0 : i.val < 390
    · have h := g4dLU0_ok; unfold g4dLU0_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
      exact helper 0 390 g4dLQ0 i h (by omega) h0
    · by_cases h1 : i.val < 580
      · have h := g4dLU1_ok; unfold g4dLU1_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
        exact helper 390 190 g4dLQ1 i h (by omega) h1
      · by_cases h2 : i.val < 730
        · have h := g4dLU2_ok; unfold g4dLU2_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
          exact helper 580 150 g4dLQ2 i h (by omega) h2
        · by_cases h3 : i.val < 860
          · have h := g4dLU3_ok; unfold g4dLU3_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
            exact helper 730 130 g4dLQ3 i h (by omega) h3
          · by_cases h4 : i.val < 975
            · have h := g4dLU4_ok; unfold g4dLU4_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
              exact helper 860 115 g4dLQ4 i h (by omega) h4
            · have h := g4dLU5_ok; unfold g4dLU5_ok_prop at h; simp (disch := decide) only [allRange_zero_and_eq, Nat.reduceAdd] at h
              exact helper 975 105 g4dLQ5 i h (by omega) i.isLt
  have hperm_ne : (R_mat.submatrix g4dPermEquiv id).det ≠ 0 :=
    det_ne_zero_of_packed_LU (by omega) (R_mat.submatrix g4dPermEquiv id) g4dUShifted hU
      (fun i => g4dRRow (g4dPermEquiv i).val)
      (fun i => (bounds32N_spec (by decide) (g4dRRow_bounds (g4dPermEquiv i))).1)
      (fun i => by rw [hiMaskFast_eq (by decide) 32]; exact (bounds32N_spec (by decide) (g4dRRow_bounds (g4dPermEquiv i))).2.1)
      (fun _ _ => rfl)
      hlu_row
  rw [Matrix.det_permute] at hperm_ne
  exact right_ne_zero_of_mul hperm_ne

private theorem M_wit_det_ne_zero : M_wit.det ≠ 0 := by
  let e1824 : _root_.Equiv (Fin 1824) (Fin 744 ⊕ Fin 1080) := (finSumFinEquiv (m := 744) (n := 1080)).symm
  have hdet_eq : M_wit.det = (M_wit.submatrix e1824.symm e1824.symm).det :=
    (Matrix.det_submatrix_equiv_self e1824.symm M_wit).symm
  have hblk : M_wit.submatrix e1824.symm e1824.symm = Matrix.fromBlocks D_own B_sem C_own Y_sem := by
    ext i j
    cases i <;> cases j <;>
      (simp only [e1824, D_own, B_sem, C_own, Y_sem, Matrix.submatrix_apply, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]; rfl)
  have hD_inv : D_own * D_own⁻¹ = 1 := Matrix.mul_nonsing_inv D_own (isUnit_iff_ne_zero.mpr D_own_det_ne_zero)
  have hD_inv_l : D_own⁻¹ * D_own = 1 := Matrix.nonsing_inv_mul D_own (isUnit_iff_ne_zero.mpr D_own_det_ne_zero)
  have hK_eq : D_own⁻¹ * B_sem = K_mat := by
    rw [← D_own_mul_K_eq_B_sem, ← Matrix.mul_assoc, hD_inv_l, Matrix.one_mul]
  have hfac : Matrix.fromBlocks (1 : Matrix (Fin 744) (Fin 744) M31) 0 (C_own * D_own⁻¹) 1 *
      Matrix.fromBlocks D_own B_sem 0 R_mat = Matrix.fromBlocks D_own B_sem C_own Y_sem := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc, hD_inv, hD_inv_l, Matrix.mul_one, hK_eq, add_comm (C_own * K_mat) R_mat, R_add_CK_eq_Y]
  rw [hdet_eq, hblk, ← hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul]
  exact mul_ne_zero D_own_det_ne_zero R_mat_det_ne_zero

/-- Unconditional polynomial nonvanishing of the `1824 × 1824` denominator-cleared Schur-complement
matrix `g4dSchurPoly` for Guard 5 (`G4d`). -/
theorem g4dSchurPoly_det_ne_zero : g4dSchurPoly.det ≠ 0 := by
  intro h0
  apply M_wit_det_ne_zero
  unfold M_wit
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

/-- Unconditional Guard 5 (`G4d`) failure-fraction bound over `AttemptChallenge`: `≤ 384 / 1000`. -/
theorem g4d_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤
      (384 : NNRat) / 1000 :=
  g4d_real_failFrac_of_det_ne_zero fallback g4dSchurPoly_det_ne_zero

end AspisG36.G4d
