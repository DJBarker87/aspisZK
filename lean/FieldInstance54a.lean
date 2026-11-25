import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Field pass 54 (FieldInstance54a).  NEW file; imports Mathlib only.
The literal field tower of the pinned Rust (crates/aspis-core/src/field.rs at 881b95545d0):
  M31  = ZMod (2^31 - 1)                      (field.rs:19, P = 0x7fff_ffff)
  CM31 = M31[i]/(i^2 + 1)                     (field.rs:253)
  QM31 = CM31[u]/(u^2 - (2 + i))              (field.rs:430; non-residue R = 2 + i, mul_by_r at field.rs:873-882)
  E    = QM31[v]/(v^2 - u), u = (0,1) in QM31 (field/wide_exact.rs:5, the wide field of the challenge sampler).
The M31/CM31/QM31 part follows the exact tower of the V8 research branch (future-version,
AspisFormal/V5ComponentCQM31TowerExact.lean: m31PrimeFact, five_euler_certificate, cm31_qm31R_not_isSquare); that
module is not importable in this lane (a different package), so its mathematics is re-proved here, with the
repeated-squaring certificate for the Euler criterion.  The wide field E and its non-residue proof are new here. -/
set_option maxRecDepth 20000
namespace FieldInstance54

abbrev P : Nat := 2147483647

instance m31PrimeFact : Fact P.Prime := ⟨by norm_num [P]⟩

abbrev M31 := ZMod P

theorem m31_neg_one_not_isSquare : ¬ IsSquare (-1 : M31) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  norm_num [P]

/-- One square-and-multiply step for the exponent recurrence e_(k+1) = 2 e_k + 1. -/
def fivePowStep (z : M31) : M31 := z * z * 5

theorem fivePowStep_iterate (k : Nat) : fivePowStep^[k] 1 = (5 : M31) ^ (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ', Function.comp_apply, ih]
      unfold fivePowStep
      calc
        (5 : M31) ^ (2 ^ n - 1) * 5 ^ (2 ^ n - 1) * 5 = 5 ^ ((2 ^ n - 1) + (2 ^ n - 1)) * 5 := by rw [pow_add]
        _ = 5 ^ ((2 ^ n - 1) + (2 ^ n - 1) + 1) := by
          simpa using (pow_add (5 : M31) ((2 ^ n - 1) + (2 ^ n - 1)) 1).symm
        _ = 5 ^ (2 ^ (n + 1) - 1) := by
          congr 1
          rw [pow_succ]
          have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega

/-- The concrete Euler certificate: 5^((P-1)/2) != 1, by thirty field steps. -/
theorem five_euler_certificate : (5 : M31) ^ (P / 2) ≠ 1 := by
  rw [show P / 2 = 2 ^ 30 - 1 by norm_num [P], ← fivePowStep_iterate 30]
  decide

theorem m31_five_not_isSquare : ¬ IsSquare (5 : M31) := by
  rw [ZMod.euler_criterion P (by decide)]
  exact five_euler_certificate

abbrev CM31 := QuadraticAlgebra M31 (-1) 0

instance cm31Rootless : Fact (∀ r : M31, r ^ 2 ≠ (-1 : M31) + 0 * r) := ⟨by
  intro r hr
  apply m31_neg_one_not_isSquare
  refine ⟨r, ?_⟩
  simpa [pow_two] using hr.symm⟩

/-- The non-residue R = 2 + i of the Rust source. -/
def qm31R : CM31 := ⟨2, 1⟩

theorem cm31_norm_qm31R : QuadraticAlgebra.norm qm31R = (5 : M31) := by
  norm_num [qm31R, QuadraticAlgebra.norm_def]

theorem cm31_qm31R_not_isSquare : ¬ IsSquare qm31R := by
  rintro ⟨z, hz⟩
  apply m31_five_not_isSquare
  refine ⟨QuadraticAlgebra.norm z, ?_⟩
  calc (5 : M31) = QuadraticAlgebra.norm qm31R := cm31_norm_qm31R.symm
    _ = QuadraticAlgebra.norm (z * z) := congrArg QuadraticAlgebra.norm hz
    _ = QuadraticAlgebra.norm z * QuadraticAlgebra.norm z := QuadraticAlgebra.norm.map_mul z z

instance qm31Rootless : Fact (∀ z : CM31, z ^ 2 ≠ qm31R + 0 * z) := ⟨by
  intro z hz
  apply cm31_qm31R_not_isSquare
  refine ⟨z, ?_⟩
  simpa [pow_two] using hz.symm⟩

abbrev QM31 := QuadraticAlgebra CM31 qm31R 0

/-- The QM31 generator u = (0, 1) (WideExact::U in wide_exact.rs). -/
def wideU : QM31 := ⟨0, 1⟩

theorem cm31_neg_qm31R_not_isSquare : ¬ IsSquare (-qm31R) := by
  rintro ⟨z, hz⟩
  apply m31_five_not_isSquare
  refine ⟨QuadraticAlgebra.norm z, ?_⟩
  calc (5 : M31) = QuadraticAlgebra.norm qm31R := cm31_norm_qm31R.symm
    _ = QuadraticAlgebra.norm (-qm31R) := (QuadraticAlgebra.norm_neg qm31R).symm
    _ = QuadraticAlgebra.norm (z * z) := congrArg QuadraticAlgebra.norm hz
    _ = QuadraticAlgebra.norm z * QuadraticAlgebra.norm z := QuadraticAlgebra.norm.map_mul z z

/-- u is a non-square in QM31: its norm to CM31 is -(2+i), whose norm to M31 is 5. -/
theorem qm31_wideU_not_isSquare : ¬ IsSquare wideU := by
  rintro ⟨z, hz⟩
  apply cm31_neg_qm31R_not_isSquare
  refine ⟨QuadraticAlgebra.norm z, ?_⟩
  have h := congrArg QuadraticAlgebra.norm hz
  rw [QuadraticAlgebra.norm.map_mul] at h
  rw [← h]
  simp [QuadraticAlgebra.norm_def, wideU]

instance wideRootless : Fact (¬ IsSquare wideU) := ⟨qm31_wideU_not_isSquare⟩

abbrev WideE := QuadraticAlgebra QM31 wideU 0

example : Field M31 := inferInstance
example : Field CM31 := inferInstance
example : Field QM31 := inferInstance
example : Field WideE := inferInstance

/-! Coordinates and cardinalities. -/

/-- Four canonical M31 residues in Rust order (c0.a, c0.b, c1.a, c1.b). -/
def m31Res : Fin P ≃+* M31 := ZMod.finEquiv P

def limbsToQM31 (x : Fin 4 → Fin P) : QM31 :=
  ⟨⟨m31Res (x 0), m31Res (x 1)⟩, ⟨m31Res (x 2), m31Res (x 3)⟩⟩

def qm31ToLimbs (x : QM31) : Fin 4 → Fin P :=
  ![m31Res.symm x.re.re, m31Res.symm x.re.im, m31Res.symm x.im.re, m31Res.symm x.im.im]

def qm31LimbEquiv : (Fin 4 → Fin P) ≃ QM31 where
  toFun := limbsToQM31
  invFun := qm31ToLimbs
  left_inv x := by
    funext j
    fin_cases j <;> simp [qm31ToLimbs, limbsToQM31]
  right_inv x := by
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [qm31ToLimbs, limbsToQM31]

/-- Eight canonical residues (c0.c0.a, c0.c0.b, c0.c1.a, c0.c1.b, c1.c0.a, ..., c1.c1.b): decode8 of wide_exact.rs. -/
def wideLimbEquiv : (Fin 8 → Fin P) ≃ WideE where
  toFun d := ⟨limbsToQM31 (fun i => d ⟨i.val, by omega⟩), limbsToQM31 (fun i => d ⟨i.val + 4, by omega⟩)⟩
  invFun x := fun i => if h : i.val < 4 then qm31ToLimbs x.re ⟨i.val, h⟩ else qm31ToLimbs x.im ⟨i.val - 4, by omega⟩
  left_inv d := by
    funext i
    have h1 : ∀ (y : Fin 4 → Fin P), qm31ToLimbs (limbsToQM31 y) = y := fun y => qm31LimbEquiv.left_inv y
    by_cases h : i.val < 4
    · simp only [h, dite_true, h1]
    · simp only [h, dite_false, h1]
      congr 1; apply Fin.ext; simp; omega
  right_inv x := by
    have h2 : ∀ (y : QM31), limbsToQM31 (qm31ToLimbs y) = y := fun y => qm31LimbEquiv.right_inv y
    apply QuadraticAlgebra.ext
    · convert h2 x.re using 2
      funext i
      simp [i.isLt]
    · convert h2 x.im using 2
      funext i
      have : ¬ (i.val + 4 < 4) := by omega
      simp [this]

noncomputable instance : Fintype QM31 := Fintype.ofEquiv _ qm31LimbEquiv
noncomputable instance : Fintype WideE := Fintype.ofEquiv _ wideLimbEquiv

theorem qm31_card : Fintype.card QM31 = P ^ 4 := by
  rw [← Fintype.card_congr qm31LimbEquiv]; simp

theorem wide_card : Fintype.card WideE = P ^ 8 := by
  rw [← Fintype.card_congr wideLimbEquiv]; simp

#print axioms m31_neg_one_not_isSquare
#print axioms m31_five_not_isSquare
#print axioms cm31_qm31R_not_isSquare
#print axioms qm31_wideU_not_isSquare
#print axioms qm31_card
#print axioms wide_card

end FieldInstance54
