import AspisX1.Funs
import AspisV8R15.ExactTowerBase
import WideTower

/-! Limb abstraction for the pinned AspisX1 emission. No source or model is modified. -/
namespace AspisRefine
open Aeneas Aeneas.Std
open AspisV8R15.ExactTowerBase
open AspisX1

/-- Canonical emitted `aspis_core.field.M31` representatives of model `M31Exact`. -/
def CanonM31 (x : aspis_core.field.M31) : Prop := x.val < P
/-- Canonical emitted `aspis_core.field.CM31` representatives of model `CM31Exact`. -/
def CanonCM31 (x : aspis_core.field.CM31) : Prop := CanonM31 x.a ∧ CanonM31 x.b
/-- Canonical emitted `aspis_core.field.QM31` representatives of model `QM31Exact`. -/
def CanonQM31 (x : aspis_core.field.QM31) : Prop := CanonCM31 x.c0 ∧ CanonCM31 x.c1
/-- Canonical eight-limb emitted `wide_exact.WideExact` representatives of
`AspisWideTower.WideExact` (WideTower.lean). -/
def CanonE (x : aspis_core.field.wide_exact.WideExact) : Prop :=
  CanonQM31 x.c0 ∧ CanonQM31 x.c1

/-- Emitted `aspis_core.field.M31` to model `ExactTowerBase.M31Exact = ZMod P`. -/
def absM31 (x : aspis_core.field.M31) : M31Exact := (x.val : M31Exact)
/-- Emitted `aspis_core.field.CM31` to model `ExactTowerBase.CM31Exact`, in a,b order. -/
def absCM31 (x : aspis_core.field.CM31) : CM31Exact := ⟨absM31 x.a, absM31 x.b⟩
/-- Emitted `aspis_core.field.QM31` to model `ExactTowerBase.QM31Exact`, in c0,c1 order. -/
def absQM31 (x : aspis_core.field.QM31) : QM31Exact := ⟨absCM31 x.c0, absCM31 x.c1⟩
/-- Emitted `aspis_core.field.wide_exact.WideExact` to model
`AspisWideTower.WideExact` (WideTower.lean), preserving all eight limb positions. -/
def absE (x : aspis_core.field.wide_exact.WideExact) : AspisWideTower.WideExact :=
  ⟨absQM31 x.c0, absQM31 x.c1⟩

/-- Canonicality makes the M31 abstraction injective. -/
theorem absM31_injective_on (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) (h : absM31 x = absM31 y) : x = y := by
  apply UScalar.val_eq_imp
  have hv := congrArg ZMod.val h
  simpa only [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] using hv

/-- Every model M31 value has a canonical emitted representative. -/
theorem absM31_surjective (z : M31Exact) :
    ∃ x : aspis_core.field.M31, CanonM31 x ∧ absM31 x = z := by
  have hz := ZMod.val_lt z
  have hb : z.val < 2 ^ UScalarTy.U32.numBits := by
    change z.val < 4294967296
    change z.val < 2147483647 at hz
    omega
  refine ⟨U32.ofNatCore z.val hb, ?_, ?_⟩
  · simpa only [CanonM31, U32.ofNatCore_val_eq] using hz
  · simpa only [absM31, U32.ofNatCore_val_eq] using ZMod.natCast_zmod_val z

theorem m31_zero_canon : CanonM31 aspis_core.field.M31.ZERO := by
  unfold CanonM31 aspis_core.field.M31.ZERO
  decide
theorem m31_one_canon : CanonM31 aspis_core.field.M31.ONE := by
  unfold CanonM31 aspis_core.field.M31.ONE
  decide
theorem absM31_zero : absM31 aspis_core.field.M31.ZERO = 0 := by
  simp [absM31, aspis_core.field.M31.ZERO]
theorem absM31_one : absM31 aspis_core.field.M31.ONE = 1 := by
  simp [absM31, aspis_core.field.M31.ONE]

theorem cm31_zero_canon : CanonCM31 aspis_core.field.CM31.ZERO :=
  by
  unfold CanonCM31 aspis_core.field.CM31.ZERO CanonM31
  constructor <;> decide
theorem cm31_one_canon : CanonCM31 aspis_core.field.CM31.ONE :=
  by
  unfold CanonCM31 aspis_core.field.CM31.ONE CanonM31
  constructor <;> decide
theorem absCM31_zero : absCM31 aspis_core.field.CM31.ZERO = 0 := by
  simp [absM31, absCM31, aspis_core.field.CM31.ZERO]
theorem absCM31_one : absCM31 aspis_core.field.CM31.ONE = 1 := by
  simp [absM31, absCM31, aspis_core.field.CM31.ONE]

theorem qm31_zero_canon : CanonQM31 aspis_core.field.QM31.ZERO :=
  by
  unfold CanonQM31 aspis_core.field.QM31.ZERO CanonCM31 CanonM31
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
theorem qm31_one_canon : CanonQM31 aspis_core.field.QM31.ONE :=
  by
  unfold CanonQM31 aspis_core.field.QM31.ONE CanonCM31 CanonM31
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
theorem absQM31_zero : absQM31 aspis_core.field.QM31.ZERO = 0 := by
  simp [absM31, absCM31, absQM31, aspis_core.field.QM31.ZERO]
theorem absQM31_one : absQM31 aspis_core.field.QM31.ONE = 1 := by
  simp [absM31, absCM31, absQM31, aspis_core.field.QM31.ONE]

/-- The abstraction restricted to canonical emitted M31 values is a bijection. -/
theorem absM31_bijective : Function.Bijective
    (fun x : {x : aspis_core.field.M31 // CanonM31 x} => absM31 x.val) := by
  constructor
  · intro x y h
    exact Subtype.ext (absM31_injective_on x.val y.val x.property y.property h)
  · intro z
    obtain ⟨x, hx, he⟩ := absM31_surjective z
    exact ⟨⟨x, hx⟩, he⟩

theorem e_zero_canon : CanonE aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold CanonE aspis_core.field.wide_exact.WideExact.ZERO
  exact ⟨qm31_zero_canon, qm31_zero_canon⟩
theorem e_one_canon : CanonE aspis_core.field.wide_exact.WideExact.ONE := by
  unfold CanonE aspis_core.field.wide_exact.WideExact.ONE
  exact ⟨qm31_one_canon, qm31_zero_canon⟩
theorem absE_zero : absE aspis_core.field.wide_exact.WideExact.ZERO = 0 := by
  simp [absE, aspis_core.field.wide_exact.WideExact.ZERO, absQM31_zero]
theorem absE_one : absE aspis_core.field.wide_exact.WideExact.ONE = 1 := by
  simp [absE, aspis_core.field.wide_exact.WideExact.ONE, absQM31_zero, absQM31_one]

/-- S1 verifier:251 counterexample: the mask can equal P, not only P-1.
This refutes the listed intermediate bound, not the no-overflow conclusion. -/
theorem s1_verifier_251_mask_bound_false :
    ¬ ((2147483647 : Nat) &&& 2147483647 ≤ 2^31 - 2) := by decide

#print axioms absM31_bijective
#print axioms e_zero_canon
#print axioms e_one_canon
#print axioms absE_zero
#print axioms absE_one
#print axioms absM31_injective_on
#print axioms absM31_surjective
#print axioms m31_zero_canon
#print axioms m31_one_canon
#print axioms absM31_zero
#print axioms absM31_one
#print axioms cm31_zero_canon
#print axioms cm31_one_canon
#print axioms absCM31_zero
#print axioms absCM31_one
#print axioms qm31_zero_canon
#print axioms qm31_one_canon
#print axioms absQM31_zero
#print axioms absQM31_one
#print axioms s1_verifier_251_mask_bound_false
end AspisRefine
