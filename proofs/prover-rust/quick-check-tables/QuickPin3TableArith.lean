import FieldInstance54a

/-! Pure Mathlib + `FieldInstance54a` arithmetic for the 512+512 `TABLE_A`/`TABLE_B`
factorization of `circlePower` (`g^(1024 + 4096 * rev18 idx)`).
No Aeneas/`ProverAspis`/`R2L*`/`ComposeArithmetic*` imports; no `ring` on `ZMod`;
powers are generalized over `g : CM31` so `circleGen ^ 4096` is never reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PTOP.QuickPin3.TableArith

open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

def pNat : Nat := 2147483647

def cmMulNat (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + pNat - (x.2 * y.2) % pNat) % pNat,
   (x.1 * y.2 + x.2 * y.1) % pNat)

def checkSqChain : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (b == cmMulNat a a) && checkSqChain (b :: rest)

def pow2Chain : List (Nat × Nat) := [
  (2, 1268011823), (7, 777079998), (97, 141701737),
  (18817, 1720333214), (708158977, 683185920), (334835419, 1444967316),
  (2042371533, 1362265296), (212706801, 1223819887), (421007138, 256177860),
  (6346213, 905523693), (1022251061, 788094511), (1633461177, 574296567),
  (595037635, 2111542451), (1799120754, 343598868), (438833264, 1327019128),
  (1389168750, 838891026), (1543902459, 1632329423), (1330239767, 1446369578),
  (1420207432, 2023238517), (2015554631, 1088093947), (996212859, 1140996376),
  (1434706457, 1835793811), (13610297, 1064696601), (785043271, 1260750973),
  (838195206, 1774253895), (579625837, 1690787918), (1179735656, 1241207368),
  (590768354, 978592373), (32768, 2147450879), (0, 2147483646)
]

def prodBitsNat (acc : Nat × Nat) (steps : List (Nat × Nat)) (n : Nat) : Nat × Nat :=
  match steps with
  | [] => acc
  | s :: rest => prodBitsNat (if n % 2 = 1 then cmMulNat acc s else acc) rest (n / 2)

def gNat : Nat × Nat := (2, 1268011823)
def g0Lit : Nat × Nat := (1022251061, 788094511)
def stepsALit : List (Nat × Nat) :=
  [(0, 2147483646), (32768, 2147450879), (590768354, 978592373),
   (1179735656, 1241207368), (579625837, 1690787918), (838195206, 1774253895),
   (785043271, 1260750973), (13610297, 1064696601), (1434706457, 1835793811)]
def stepsBLit : List (Nat × Nat) :=
  [(996212859, 1140996376), (2015554631, 1088093947), (1420207432, 2023238517),
   (1330239767, 1446369578), (1543902459, 1632329423), (1389168750, 838891026),
   (438833264, 1327019128), (1799120754, 343598868), (595037635, 2111542451)]

/-- Matches `PTOP.Satisfier.Native.rev18` definitionally. -/
def rev18Pin3 (n : Nat) : Nat :=
  ∑ i : Fin 18, if n.testBit i.val then 2 ^ (17 - i.val) else 0

/-- Matches `PTOP.Satisfier.Native.circlePower` definitionally. -/
def circlePowerPin3 (n : Nat) : FieldInstance54.CM31 :=
  (⟨2, 1268011823⟩ : FieldInstance54.CM31) ^ (1024 + 4096 * rev18Pin3 n)

def ofNatCM (x : Nat × Nat) : FieldInstance54.CM31 :=
  ⟨(x.1 : FieldInstance54.M31), (x.2 : FieldInstance54.M31)⟩

def circleGen : FieldInstance54.CM31 := ⟨2, 1268011823⟩

def rev9High (i : Nat) : Nat :=
  ∑ k : Fin 9, if i.testBit k.val then 2 ^ (17 - k.val) else 0

def rev9Low (j : Nat) : Nat :=
  ∑ k : Fin 9, if j.testBit k.val then 2 ^ (8 - k.val) else 0

theorem ofNatCM_mul (x y : Nat × Nat) :
    ofNatCM (cmMulNat x y) = ofNatCM x * ofNatCM y := by
  have hP : (pNat : FieldInstance54.M31) = 0 := by
    change ((2147483647 : Nat) : ZMod 2147483647) = 0
    exact ZMod.natCast_self 2147483647
  have hle : (x.2 * y.2) % pNat ≤ x.1 * y.1 + pNat := by
    have hlt : (x.2 * y.2) % pNat < pNat := Nat.mod_lt _ (by decide)
    omega
  ext
  · simp only [ofNatCM, cmMulNat, QuadraticAlgebra.re_mul, ZMod.natCast_mod,
      Nat.cast_sub hle, Nat.cast_add, hP, add_zero, Nat.cast_mul,
      sub_eq_add_neg, neg_mul, one_mul]
  · simp only [ofNatCM, cmMulNat, QuadraticAlgebra.im_mul, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, zero_mul, add_zero]

theorem ofNatCM_checkSqChain (xs : List (Nat × Nat)) (h : checkSqChain xs = true)
    (i : Nat) (hi : i < xs.length) :
    ofNatCM (xs[i]'hi) = (ofNatCM (xs[0]'(by omega))) ^ (2 ^ i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp [pow_zero, pow_one]
    | succ k =>
      cases rest with
      | nil => simp at hi
      | cons b tail =>
        simp only [checkSqChain, Bool.and_eq_true, beq_iff_eq] at h
        have hi' : k < (b :: tail).length := Nat.lt_of_succ_lt_succ hi
        have hstep := ih h.2 k hi'
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hstep ⊢
        rw [hstep, h.1, ofNatCM_mul, ← sq, ← pow_mul, Nat.mul_comm 2, ← Nat.pow_succ]

theorem ofNatCM_prodBitsNat (acc : Nat × Nat) (steps : List (Nat × Nat)) (n : Nat) :
    ofNatCM (prodBitsNat acc steps n) =
      ofNatCM acc * ∏ k : Fin steps.length,
        if n.testBit k.val then ofNatCM (steps[k.val]'k.isLt) else 1 := by
  induction steps generalizing acc n with
  | nil => simp [prodBitsNat]
  | cons s rest ih =>
    simp only [prodBitsNat, Fin.prod_univ_succ, List.length_cons]
    rw [ih]
    have h0 : n.testBit 0 = (n % 2 = 1) := by
      cases h : n % 2 with
      | zero => simp [Nat.testBit_zero, h]
      | succ m =>
        have hm : m = 0 := by omega
        subst hm
        simp [Nat.testBit_zero, h]
    have hrest : (∏ x : Fin rest.length, if (n / 2).testBit x.val then ofNatCM rest[x.val] else 1) =
        ∏ x : Fin rest.length, if n.testBit (x.val + 1) then ofNatCM (s :: rest)[x.val + 1] else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      have hb : (n / 2).testBit x.val = n.testBit (x.val + 1) := by
        rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
      rw [hb]
      rfl
    rw [hrest]
    by_cases hodd : n % 2 = 1
    · have ht0 : n.testBit 0 = true := by rw [h0]; exact decide_eq_true hodd
      simp only [hodd, ↓reduceIte, Fin.val_zero, ht0, List.getElem_cons_zero, ofNatCM_mul, mul_assoc]
      rfl
    · have ht0 : n.testBit 0 = false := by rw [h0]; exact decide_eq_false hodd
      simp only [hodd, ↓reduceIte, Fin.val_zero, ht0, Bool.false_eq_true, one_mul]
      rfl

private theorem ofNatCM_gNat : ofNatCM gNat = circleGen := by
  ext <;> simp [ofNatCM, gNat, circleGen]

private theorem pow2Chain_ok : checkSqChain pow2Chain = true := by decide

private theorem pow2Chain_zero : pow2Chain[0]'(by decide) = gNat := by decide

private theorem ofNatCM_pow2Chain (i : Nat) (hi : i < pow2Chain.length) :
    ofNatCM (pow2Chain[i]'hi) = circleGen ^ (2 ^ i) := by
  rw [ofNatCM_checkSqChain pow2Chain pow2Chain_ok i hi, pow2Chain_zero, ofNatCM_gNat]

private theorem g0Lit_eq : g0Lit = pow2Chain[10]'(by decide) := by decide

private theorem stepsALit_get (k : Fin 9) :
    stepsALit[k.val]'(by simp [stepsALit]) = pow2Chain[29 - k.val]'(by simp [pow2Chain]; omega) := by
  fin_cases k <;> decide

private theorem stepsBLit_get (k : Fin 9) :
    stepsBLit[k.val]'(by simp [stepsBLit]) = pow2Chain[20 - k.val]'(by simp [pow2Chain]; omega) := by
  fin_cases k <;> decide

private theorem prod_pow_bits {M : Type*} [CommMonoid M] (g : M) (c : Nat) (n : Nat)
    (e : Fin 9 → Nat) (f : Fin 9 → M)
    (hf : ∀ k : Fin 9, f k = g ^ (c * e k)) :
    (∏ k : Fin 9, if n.testBit k.val then f k else 1) =
      g ^ (c * ∑ k : Fin 9, if n.testBit k.val then e k else 0) := by
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  cases hb : n.testBit k.val with
  | true => simp [hf k]
  | false => simp

private theorem stepsALit_val (k : Fin 9) :
    ofNatCM (stepsALit[k.val]'(by simp [stepsALit])) =
      circleGen ^ (4096 * 2 ^ (17 - k.val)) := by
  rw [stepsALit_get k, ofNatCM_pow2Chain,
    show (4096 : Nat) = 2 ^ 12 from rfl, ← pow_add,
    show 12 + (17 - k.val) = 29 - k.val by omega]

private theorem stepsBLit_val (k : Fin 9) :
    ofNatCM (stepsBLit[k.val]'(by simp [stepsBLit])) =
      circleGen ^ (4096 * 2 ^ (8 - k.val)) := by
  rw [stepsBLit_get k, ofNatCM_pow2Chain,
    show (4096 : Nat) = 2 ^ 12 from rfl, ← pow_add,
    show 12 + (8 - k.val) = 20 - k.val by omega]

theorem ofNatCM_prodBits_tableA (i : Nat) :
    ofNatCM (prodBitsNat g0Lit stepsALit i) =
      circleGen ^ (1024 + 4096 * rev9High i) := by
  rw [ofNatCM_prodBitsNat]
  have hg0 : ofNatCM g0Lit = circleGen ^ 1024 := by
    rw [g0Lit_eq, ofNatCM_pow2Chain, show (2 : Nat) ^ 10 = 1024 from rfl]
  rw [hg0, pow_add]
  refine congrArg (circleGen ^ 1024 * ·) ?_
  exact prod_pow_bits circleGen 4096 i (fun k => 2 ^ (17 - k.val))
    (fun k => ofNatCM (stepsALit[k.val]'(by simp [stepsALit]))) stepsALit_val

theorem ofNatCM_prodBits_tableB (j : Nat) :
    ofNatCM (prodBitsNat (1, 0) stepsBLit j) =
      circleGen ^ (4096 * rev9Low j) := by
  rw [ofNatCM_prodBitsNat]
  have h1 : ofNatCM (1, 0) = 1 := by ext <;> simp [ofNatCM]
  rw [h1, one_mul]
  exact prod_pow_bits circleGen 4096 j (fun k => 2 ^ (8 - k.val))
    (fun k => ofNatCM (stepsBLit[k.val]'(by simp [stepsBLit]))) stepsBLit_val

theorem rev18_split (idx : Nat) :
    rev18Pin3 idx = rev9High (idx % 512) + rev9Low (idx / 512) := by
  unfold rev18Pin3 rev9High rev9Low
  rw [Fin.sum_univ_add (a := 9) (b := 9) (f := fun k : Fin 18 => if idx.testBit k.val then 2 ^ (17 - k.val) else 0)]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    have hbit : (idx % 512).testBit k.val = idx.testBit k.val := by
      rw [show (512 : Nat) = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow]
      simp [k.isLt]
    change (if idx.testBit k.val then 2 ^ (17 - k.val) else 0) =
      if (idx % 512).testBit k.val then 2 ^ (17 - k.val) else 0
    rw [hbit]
  · apply Finset.sum_congr rfl
    intro k _
    have hbit : (idx / 512).testBit k.val = idx.testBit (9 + k.val) := by
      rw [show (512 : Nat) = 2 ^ 9 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    have hsub : 17 - (9 + k.val) = 8 - k.val := by omega
    change (if idx.testBit (9 + k.val) then 2 ^ (17 - (9 + k.val)) else 0) = _
    rw [hsub, ← hbit]

theorem tableA_mul_tableB_eq_circlePower (idx : Nat) :
    ofNatCM (prodBitsNat g0Lit stepsALit (idx % 512)) *
      ofNatCM (prodBitsNat (1, 0) stepsBLit (idx / 512)) =
    circlePowerPin3 idx := by
  rw [ofNatCM_prodBits_tableA, ofNatCM_prodBits_tableB, ← pow_add]
  have hexp : 1024 + 4096 * rev9High (idx % 512) + 4096 * rev9Low (idx / 512) =
      1024 + 4096 * rev18Pin3 idx := by
    rw [rev18_split idx, Nat.add_assoc, ← Nat.mul_add]
  rw [hexp]; rfl

theorem embed_lineNode_eq (x : FieldInstance54.M31) :
    (2 : FieldInstance54.QM31) * algebraMap FieldInstance54.M31 FieldInstance54.QM31 x *
        algebraMap FieldInstance54.M31 FieldInstance54.QM31 x - 1 =
      algebraMap FieldInstance54.M31 FieldInstance54.QM31 (2 * x * x - 1) := by
  simp only [map_sub, map_mul, map_ofNat, map_one]

#print axioms tableA_mul_tableB_eq_circlePower
#print axioms embed_lineNode_eq

end PTOP.QuickPin3.TableArith
end
