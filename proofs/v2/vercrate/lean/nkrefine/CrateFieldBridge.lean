import nkrefine.CrateVerifierEq
import Field
import Inv
import Bytes
import Quintic
import Decic
import Five
import Sums
import Multiply
import Square
import Horner
import Frobenius
import Inverse
import QuinticInverse
import CircleDraw
import DecicProduct
import DecicScalars
import Cubic
import PrepBuild
import PrepDot
import PrepMultiply
import DenseFinish
import OrdinarySample
import Decode
import Pair
import SelectorsRefine

/-!
# Algebraic Bridge from `SolmathFields.Correct` to `AspisV2` (`CrateFieldBridge`)

Connects the crate's own Lean proofs (`Field.lean`, `Inv.lean`, `Bytes.lean`, `Quintic.lean`,
`Decic.lean`) to the pinned `AspisV2` refinement theorems (`Five`, `Sums`, `Multiply`, `Square`,
`Horner`, `Frobenius`, `Inverse`, `QuinticInverse`, `CircleDraw`, `DecicProduct`, `DecicScalars`,
`Cubic`, `PrepBuild`, `PrepDot`, `PrepMultiply`, `DenseFinish`, `OrdinarySample`, `Decode`,
`Pair`, `SelectorsRefine`).

Because `SolmathFields.Correct.F5` and `V2.Sound.F` are both `ZMod (2^31 - 1)[X] / (X^5 - X - 6)`
and `SolmathFields.Correct.G10` and `V2.Sound.G` are both `F5[Y] / (Y^2 + 1)`, ring isomorphisms
`eF5 : F5 ≃+* V2.Sound.F` and `eG10 : G10 ≃+* V2.Sound.G` combined with injectivity of `absF5` /
`absG10` on canonical representatives discharge every swapped M31, Quintic, Prepared, DenseDot,
ScalarDot, Decic, and DenseDotGF operation directly from the crate's theorems.
-/

namespace V2.NKRefine.CrateFieldBridge
open Aeneas Aeneas.Std Polynomial
open V2.NKRefine.CrateVerifierEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

noncomputable section

/-! ### 1. Field isomorphisms `eF5 : F5 ≃+* V2.Sound.F` and `eG10 : G10 ≃+* V2.Sound.G` -/

theorem p_eq : SolmathFields.Correct.p = V2.Sound.p := rfl

theorem base_F_eq : SolmathFields.Correct.F = V2.Sound.M := rfl

theorem quinticPoly_eq : SolmathFields.Correct.quinticPoly = V2.Sound.quintic := by
  unfold SolmathFields.Correct.quinticPoly V2.Sound.quintic
  simp only [Polynomial.C_ofNat]; rfl

private def eF5Hom : SolmathFields.Correct.F5 →+* V2.Sound.F :=
  AdjoinRoot.lift (AdjoinRoot.of V2.Sound.quintic) (AdjoinRoot.root V2.Sound.quintic) (by
    rw [quinticPoly_eq]; exact AdjoinRoot.eval₂_root V2.Sound.quintic)

private def eF5Inv : V2.Sound.F →+* SolmathFields.Correct.F5 :=
  AdjoinRoot.lift (AdjoinRoot.of SolmathFields.Correct.quinticPoly)
    SolmathFields.Correct.xF5 (by
      rw [← quinticPoly_eq]; exact AdjoinRoot.eval₂_root SolmathFields.Correct.quinticPoly)

private theorem eF5Hom_of (a : SolmathFields.Correct.F) :
    eF5Hom (AdjoinRoot.of SolmathFields.Correct.quinticPoly a) = AdjoinRoot.of V2.Sound.quintic a :=
  AdjoinRoot.lift_of _

private theorem eF5Hom_root :
    eF5Hom SolmathFields.Correct.xF5 = AdjoinRoot.root V2.Sound.quintic :=
  AdjoinRoot.lift_root _

private theorem eF5Inv_of (a : V2.Sound.M) :
    eF5Inv (AdjoinRoot.of V2.Sound.quintic a) = AdjoinRoot.of SolmathFields.Correct.quinticPoly a :=
  AdjoinRoot.lift_of _

private theorem eF5Inv_root :
    eF5Inv (AdjoinRoot.root V2.Sound.quintic) = SolmathFields.Correct.xF5 :=
  AdjoinRoot.lift_root _

/-- Ring isomorphism `SolmathFields.Correct.F5 ≃+* V2.Sound.F`. -/
def eF5 : SolmathFields.Correct.F5 ≃+* V2.Sound.F :=
  { toFun := eF5Hom
    invFun := eF5Inv
    left_inv := fun z => by
      have h : eF5Inv.comp eF5Hom = RingHom.id SolmathFields.Correct.F5 := by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro a
          change eF5Inv (eF5Hom (AdjoinRoot.of SolmathFields.Correct.quinticPoly a)) =
            AdjoinRoot.of SolmathFields.Correct.quinticPoly a
          rw [eF5Hom_of a]; exact eF5Inv_of a
        · change eF5Inv (eF5Hom SolmathFields.Correct.xF5) = SolmathFields.Correct.xF5
          rw [eF5Hom_root, eF5Inv_root]
      exact RingHom.congr_fun h z
    right_inv := fun z => by
      have h : eF5Hom.comp eF5Inv = RingHom.id V2.Sound.F := by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro a
          change eF5Hom (eF5Inv (AdjoinRoot.of V2.Sound.quintic a)) =
            AdjoinRoot.of V2.Sound.quintic a
          rw [eF5Inv_of a]; exact eF5Hom_of a
        · change eF5Hom (eF5Inv (AdjoinRoot.root V2.Sound.quintic)) =
            AdjoinRoot.root V2.Sound.quintic
          rw [eF5Inv_root, eF5Hom_root]
      exact RingHom.congr_fun h z
    map_mul' := eF5Hom.map_mul
    map_add' := eF5Hom.map_add }

theorem eF5_algebraMap (a : SolmathFields.Correct.F) :
    eF5 (algebraMap SolmathFields.Correct.F SolmathFields.Correct.F5 a) =
      algebraMap V2.Sound.M V2.Sound.F a :=
  eF5Hom_of a

theorem eF5_xF5 : eF5 SolmathFields.Correct.xF5 = AdjoinRoot.root V2.Sound.quintic :=
  eF5Hom_root

theorem eF5_eval5 (a b c d e : SolmathFields.Correct.F) :
    eF5 (SolmathFields.Correct.eval5 a b c d e) = V2.Refine.eval5 a b c d e := by
  unfold SolmathFields.Correct.eval5 V2.Refine.eval5
  simp only [map_add, map_mul, map_pow, eF5_xF5]
  rw [eF5_algebraMap a, eF5_algebraMap b, eF5_algebraMap c, eF5_algebraMap d, eF5_algebraMap e]

private def eG10Hom : SolmathFields.Correct.G10 →+* V2.Sound.G :=
  AdjoinRoot.lift ((algebraMap V2.Sound.F V2.Sound.G).comp eF5.toRingHom)
    (AdjoinRoot.root (V2.Sound.quadratic V2.Sound.F)) (by
      rw [SolmathFields.Correct.decicPoly_eq]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
      have hr : (AdjoinRoot.root (V2.Sound.quadratic V2.Sound.F)) ^ 2 = -1 := V2.Refine.root2
      rw [hr]; ring)

private def eG10Inv : V2.Sound.G →+* SolmathFields.Correct.G10 :=
  AdjoinRoot.lift ((algebraMap SolmathFields.Correct.F5 SolmathFields.Correct.G10).comp eF5.symm.toRingHom)
    SolmathFields.Correct.yG10 (by
      have hq : V2.Sound.quadratic V2.Sound.F = X ^ 2 + 1 := by
        unfold V2.Sound.quadratic; simp
      rw [hq]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
      rw [SolmathFields.Correct.yG10_sq]; ring)

/-- Ring isomorphism `SolmathFields.Correct.G10 ≃+* V2.Sound.G`. -/
def eG10 : SolmathFields.Correct.G10 ≃+* V2.Sound.G :=
  { toFun := eG10Hom
    invFun := eG10Inv
    left_inv := fun z => by
      have h : eG10Inv.comp eG10Hom = RingHom.id SolmathFields.Correct.G10 := by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro a
          change eG10Inv (eG10Hom (AdjoinRoot.of _ a)) = AdjoinRoot.of _ a
          simp [eG10Hom, eG10Inv]
        · simp [eG10Hom, eG10Inv, SolmathFields.Correct.yG10]
      exact RingHom.congr_fun h z
    right_inv := fun z => by
      have h : eG10Hom.comp eG10Inv = RingHom.id V2.Sound.G := by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro a
          change eG10Hom (eG10Inv (AdjoinRoot.of _ a)) = AdjoinRoot.of _ a
          simp [eG10Hom, eG10Inv]
        · simp [eG10Hom, eG10Inv, SolmathFields.Correct.yG10]
      exact RingHom.congr_fun h z
    map_mul' := eG10Hom.map_mul
    map_add' := eG10Hom.map_add }

theorem eG10_algebraMap (a : SolmathFields.Correct.F5) :
    eG10 (algebraMap SolmathFields.Correct.F5 SolmathFields.Correct.G10 a) =
      algebraMap V2.Sound.F V2.Sound.G (eF5 a) := by
  change eG10Hom (AdjoinRoot.of SolmathFields.Correct.decicPoly a) = _
  simp [eG10Hom]

theorem eG10_yG10 : eG10 SolmathFields.Correct.yG10 = AdjoinRoot.root (V2.Sound.quadratic V2.Sound.F) := by
  change eG10Hom (AdjoinRoot.root SolmathFields.Correct.decicPoly) = _
  simp [eG10Hom]

/-! ### 2. Canonicality equivalence and `absF5` / `absG10` injectivity -/

abbrev toCrateDecic (d : AspisV2.aspis_core.field.decic.Decic) : SolmathFields.decic.Decic :=
  { lo := d.lo, hi := d.hi }

abbrev fromCrateDecic (d : SolmathFields.decic.Decic) : AspisV2.aspis_core.field.decic.Decic :=
  { lo := d.lo, hi := d.hi }

theorem canon5_iff_refine_canonF (x : AspisV2.aspis_core.field.quintic.Quintic) :
    SolmathFields.Correct.Canon5 x ↔ V2.Refine.CanonF x := Iff.rfl

theorem canon5_iff_forall (x : AspisV2.aspis_core.field.quintic.Quintic) :
    SolmathFields.Correct.Canon5 x ↔ ∀ i < 5, (x.val[i]?.getD 0#u32).val < 2147483647 := by
  constructor
  · intro hx i hi
    exact (SolmathFields.Correct.canon5_forall x).mp hx i hi
  · intro h
    exact (SolmathFields.Correct.canon5_forall x).mpr (fun i hi => h i hi)

theorem canon10_iff_refine_canonG (d : AspisV2.aspis_core.field.decic.Decic) :
    SolmathFields.Correct.Canon10 (toCrateDecic d) ↔ V2.Refine.CanonG d := Iff.rfl

theorem eF5_absF5 (x : AspisV2.aspis_core.field.quintic.Quintic) :
    eF5 (SolmathFields.Correct.absF5 x) = V2.Refine.absF x := by
  unfold SolmathFields.Correct.absF5 V2.Refine.absF
  exact eF5_eval5 _ _ _ _ _

theorem eG10_absG10 (d : AspisV2.aspis_core.field.decic.Decic) :
    eG10 (SolmathFields.Correct.absG10 (toCrateDecic d)) = V2.Refine.absG d := by
  unfold SolmathFields.Correct.absG10 V2.Refine.absG toCrateDecic
  simp only [map_add, map_mul, eG10_algebraMap, eG10_yG10, eF5_absF5]

theorem u32_eq_of_absM31 {a b : Std.U32}
    (ha : a.val < SolmathFields.Correct.p) (hb : b.val < SolmathFields.Correct.p)
    (h : (a.val : SolmathFields.Correct.F) = (b.val : SolmathFields.Correct.F)) : a = b := by
  apply UScalar.val_eq_imp
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hval

theorem absF5_inj {x y : AspisV2.aspis_core.field.quintic.Quintic}
    (hx : SolmathFields.Correct.Canon5 x) (hy : SolmathFields.Correct.Canon5 y)
    (h : SolmathFields.Correct.absF5 x = SolmathFields.Correct.absF5 y) : x = y := by
  have hc := SolmathFields.Correct.quintic_coords x
  have hc' := SolmathFields.Correct.quintic_coords y
  rw [h] at hc
  have hlim : ∀ i : Fin 5,
      SolmathFields.Correct.q5Limb x i.val = SolmathFields.Correct.q5Limb y i.val := by
    intro i
    have hxi := (SolmathFields.Correct.canon5_forall x).mp hx i.val i.isLt
    have hyi := (SolmathFields.Correct.canon5_forall y).mp hy i.val i.isLt
    have hci : SolmathFields.Correct.absM31 (SolmathFields.Correct.q5Limb x i.val) =
        SolmathFields.Correct.absM31 (SolmathFields.Correct.q5Limb y i.val) := by
      have h0 : SolmathFields.Correct.quinticBasis (SolmathFields.Correct.absF5 y) i = _ :=
        congrFun hc i
      have h1 : SolmathFields.Correct.quinticBasis (SolmathFields.Correct.absF5 y) i = _ :=
        congrFun hc' i
      fin_cases i <;> simp_all
    exact u32_eq_of_absM31 hxi hyi hci
  rw [← SolmathFields.Correct.expand_five x, ← SolmathFields.Correct.expand_five y]
  rw [hlim ⟨0, by decide⟩, hlim ⟨1, by decide⟩, hlim ⟨2, by decide⟩,
      hlim ⟨3, by decide⟩, hlim ⟨4, by decide⟩]

theorem absG10_inj {x y : AspisV2.aspis_core.field.decic.Decic}
    (hx : SolmathFields.Correct.Canon10 (toCrateDecic x))
    (hy : SolmathFields.Correct.Canon10 (toCrateDecic y))
    (h : SolmathFields.Correct.absG10 (toCrateDecic x) =
         SolmathFields.Correct.absG10 (toCrateDecic y)) : x = y := by
  let pb := AdjoinRoot.powerBasis SolmathFields.Correct.decic_irreducible.ne_zero
  have hd : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis SolmathFields.Correct.decic_irreducible.ne_zero).dim = 2
    rw [AdjoinRoot.powerBasis_dim, SolmathFields.Correct.decicPoly_eq,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have h0lt : 0 < pb.dim := by rw [hd]; decide
  have h1lt : 1 < pb.dim := by rw [hd]; decide
  let i0 : Fin pb.dim := ⟨0, h0lt⟩
  let i1 : Fin pb.dim := ⟨1, h1lt⟩
  have hne01 : i0 ≠ i1 := fun he => by
    have := congrArg Fin.val he; simp [i0, i1] at this
  have hne10 : i1 ≠ i0 := hne01.symm
  have hrep : ∀ a b : SolmathFields.Correct.F5,
      algebraMap SolmathFields.Correct.F5 SolmathFields.Correct.G10 a +
        SolmathFields.Correct.yG10 * algebraMap SolmathFields.Correct.F5 SolmathFields.Correct.G10 b =
      a • pb.basis i0 + b • pb.basis i1 := by
    intro a b
    simp only [pb, i0, i1, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
      Algebra.smul_def, mul_one, mul_comm SolmathFields.Correct.yG10]
    rfl
  unfold SolmathFields.Correct.absG10 toCrateDecic at h
  rw [hrep, hrep] at h
  have h0 := congrArg (fun z => pb.basis.repr z i0) h
  have h1 := congrArg (fun z => pb.basis.repr z i1) h
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one,
    Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne10,
    mul_zero, add_zero, zero_add] at h0 h1
  have hlo : x.lo = y.lo := absF5_inj hx.1 hy.1 h0
  have hhi : x.hi = y.hi := absF5_inj hx.2 hy.2 h1
  cases x; cases y; simp only at hlo hhi; subst hlo; subst hhi; rfl

/-- Master transfer lemma for `Quintic`-valued operations: matching canonical abstractions
implies identical `Result Quintic` values plus canonicality. -/
theorem quintic_eq_of_abs
    {r1 r2 : Result AspisV2.aspis_core.field.quintic.Quintic}
    {v : SolmathFields.Correct.F5}
    (h1 : ∃ q1, r1 = Result.ok q1 ∧ SolmathFields.Correct.Canon5 q1 ∧
      SolmathFields.Correct.absF5 q1 = v)
    (h2 : ∃ q2, r2 = Result.ok q2 ∧ V2.Refine.CanonF q2 ∧ V2.Refine.absF q2 = eF5 v) :
    r1 = r2 ∧ ∃ q, r1 = Result.ok q ∧ SolmathFields.Correct.Canon5 q := by
  obtain ⟨q1, hr1, hc1, ha1⟩ := h1
  obtain ⟨q2, hr2, hc2, ha2⟩ := h2
  have heq : q1 = q2 := absF5_inj hc1 hc2 (eF5.injective (by rw [ha1, eF5_absF5, ha2]))
  subst heq
  exact ⟨by rw [hr1, hr2], q1, hr1, hc1⟩

/-- Master transfer lemma for `Decic`-valued operations. -/
theorem decic_eq_of_abs
    {r1 r2 : Result AspisV2.aspis_core.field.decic.Decic}
    {v : SolmathFields.Correct.G10}
    (h1 : ∃ d1, r1 = Result.ok d1 ∧ SolmathFields.Correct.Canon10 (toCrateDecic d1) ∧
      SolmathFields.Correct.absG10 (toCrateDecic d1) = v)
    (h2 : ∃ d2, r2 = Result.ok d2 ∧ V2.Refine.CanonG d2 ∧ V2.Refine.absG d2 = eG10 v) :
    r1 = r2 ∧ ∃ d, r1 = Result.ok d ∧ SolmathFields.Correct.Canon10 (toCrateDecic d) := by
  obtain ⟨d1, hr1, hc1, ha1⟩ := h1
  obtain ⟨d2, hr2, hc2, ha2⟩ := h2
  have heq : d1 = d2 := absG10_inj hc1 hc2 (eG10.injective (by rw [ha1, eG10_absG10, ha2]))
  subst heq
  exact ⟨by rw [hr1, hr2], d1, hr1, hc1⟩

theorem option_laws_proved : V2.Refine.OptionLaws := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      Aeneas.Std.bind_ok]
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      Aeneas.Std.bind_ok]
  · simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Aeneas.Std.bind_ok]

/-! ### 3. `M31` operations discharged via `Field.lean` -/

theorem eq_crate_M31_ONE :
    AspisV2Pin8.aspis_core.field.M31.ONE = Result.ok AspisV2.aspis_core.field.M31.ONE := by
  unfold AspisV2Pin8.aspis_core.field.M31.ONE AspisV2.aspis_core.field.M31.ONE
  rw [eq_crate_m31_M31_get, eq_crate_m31_M31_ONE]
  unfold SolmathFields.m31.M31.get SolmathFields.m31.M31.ONE
  simp [Aeneas.Std.bind_ok]

private theorem reduce_u64_spec (x : Std.U64) :
    ∃ r : Std.U32, SolmathFields.m31.M31.reduce x = Result.ok r ∧
      r.val = x.val % 2147483647 ∧ r.val < 2147483647 := by
  obtain ⟨r, hr, hlt, hmod⟩ := SolmathFields.Correct.reduce_correct x
  refine ⟨r, hr, ?_, hlt⟩
  have h1 := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] at h1
  exact h1

private theorem reduce_u32_of_lt (x : Std.U32) (hx : x.val < 2147483647) :
    SolmathFields.m31.M31.reduce (UScalar.cast .U64 x) = Result.ok x := by
  obtain ⟨r, hr, hval, _⟩ := reduce_u64_spec (UScalar.cast .U64 x)
  rw [U32.cast_U64_val_eq, Nat.mod_eq_of_lt hx] at hval
  have heq : r = x := by apply UScalar.val_eq_imp; exact hval
  rw [hr, heq]

theorem eq_vercrate_M31_reduce_u64 :
    AspisV2Pin8.aspis_core.field.M31.reduce_u64 = AspisV2.aspis_core.field.M31.reduce_u64 := by
  funext x
  unfold AspisV2Pin8.aspis_core.field.M31.reduce_u64 AspisV2.aspis_core.field.M31.reduce_u64
    AspisV2.aspis_core.field.reduce_u64
  rw [eq_crate_m31_M31_reduce, eq_crate_m31_M31_get]
  obtain ⟨r, hr, hval, hlt⟩ := reduce_u64_spec x
  rw [hr]
  simp only [SolmathFields.m31.M31.get, Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  have hp_val : AspisV2.aspis_core.field.P.val = 2147483647 := by
    unfold AspisV2.aspis_core.field.P; rfl
  have hx := x.hBounds
  change x.val < 18446744073709551616 at hx
  have hp64 : (UScalar.cast .U64 AspisV2.aspis_core.field.P).val = 2147483647 := by
    rw [U32.cast_U64_val_eq, hp_val]
  have hand1 : (x &&& UScalar.cast .U64 AspisV2.aspis_core.field.P).val = x.val % 2147483648 := by
    rw [UScalar.val_and, hp64]; exact Nat.and_two_pow_sub_one_eq_mod x.val 31
  have hshr1 : (Std.U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
    change (x.bv.ushiftRight (31 % 64)).toNat = _
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  set v1 : Std.U64 := Std.U64.wrapping_add (x &&& UScalar.cast .U64 AspisV2.aspis_core.field.P)
      (Std.U64.wrapping_shr x 31#u32)
  have hv1 : v1.val = x.val % 2147483648 + x.val / 2147483648 := by
    rw [Std.U64.wrapping_add_val_eq, UScalar.size_def, hand1, hshr1]
    change (x.val % 2147483648 + x.val / 2147483648) % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hand2 : (v1 &&& UScalar.cast .U64 AspisV2.aspis_core.field.P).val = v1.val % 2147483648 := by
    rw [UScalar.val_and, hp64]; exact Nat.and_two_pow_sub_one_eq_mod v1.val 31
  have hshr2 : (Std.U64.wrapping_shr v1 31#u32).val = v1.val / 2147483648 := by
    change (v1.bv.ushiftRight (31 % 64)).toNat = _
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  set v2 : Std.U64 := Std.U64.wrapping_add (v1 &&& UScalar.cast .U64 AspisV2.aspis_core.field.P)
      (Std.U64.wrapping_shr v1 31#u32)
  have hv2 : v2.val = v1.val % 2147483648 + v1.val / 2147483648 := by
    rw [Std.U64.wrapping_add_val_eq, UScalar.size_def, hand2, hshr2]
    change (v1.val % 2147483648 + v1.val / 2147483648) % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hmod1 : v1.val % 2147483647 = x.val % 2147483647 := by
    have h : x.val = (x.val / 2147483648) * 2147483647 + v1.val := by omega
    conv_rhs => rw [h, Nat.mul_add_mod_self_right]
  have hmod2 : v2.val % 2147483647 = x.val % 2147483647 := by
    have h : v1.val = (v1.val / 2147483648) * 2147483647 + v2.val := by omega
    rw [← hmod1]; conv_rhs => rw [h, Nat.mul_add_mod_self_right]
  have hv2_lt : v2.val < 2 * 2147483647 := by omega
  have hv2_u32 : (UScalar.cast .U32 v2).val = v2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change v2.val < 4294967296; omega)
  split_ifs with hge
  · simp only [Bind.bind, Aeneas.Std.bind_ok]
    congr 1; apply UScalar.val_eq_imp
    have hge' : v2.val ≥ 2147483647 := by
      have : AspisV2.aspis_core.field.P.val ≤ (UScalar.cast .U32 v2).val := hge; omega
    have hsub : (Std.U32.wrapping_sub (UScalar.cast .U32 v2) AspisV2.aspis_core.field.P).val =
        v2.val - 2147483647 := by
      rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hv2_u32, hp_val]
      change (v2.val + (4294967296 - 2147483647)) % 4294967296 = _; omega
    rw [hsub, hval]
    have : (v2.val - 2147483647) % 2147483647 = v2.val % 2147483647 := by
      conv_rhs => rw [show v2.val = (v2.val - 2147483647) + 2147483647 by omega, Nat.add_mod_right]
    omega
  · simp only [Bind.bind, Aeneas.Std.bind_ok]
    congr 1; apply UScalar.val_eq_imp
    have hlt2 : v2.val < 2147483647 := by
      have : ¬ (AspisV2.aspis_core.field.P.val ≤ (UScalar.cast .U32 v2).val) := hge; omega
    rw [hv2_u32, hval, ← hmod2]
    omega

theorem eq_vercrate_M31_mul :
    AspisV2Pin8.aspis_core.field.M31.mul = AspisV2.aspis_core.field.M31.mul := by
  funext a b
  unfold AspisV2Pin8.aspis_core.field.M31.mul AspisV2.aspis_core.field.M31.mul
  rw [eq_crate_m31_M31_reduce, eq_crate_m31_M31_mul, eq_crate_m31_M31_get]
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨ra, hra, hva, hlta⟩ := reduce_u64_spec (UScalar.cast .U64 a)
  obtain ⟨rb, hrb, hvb, hltb⟩ := reduce_u64_spec (UScalar.cast .U64 b)
  obtain ⟨rm, hrm, hltm, hmodm⟩ := SolmathFields.Correct.mul_correct ra rb hlta hltb
  simp only [hra, hrb, hrm, SolmathFields.m31.M31.get, Bind.bind, Aeneas.Std.bind_ok]
  have h5 : AspisV2.aspis_core.field.reduce_u64
      (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)) =
      AspisV2.aspis_core.field.M31.reduce_u64
        (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)) := by
    unfold AspisV2.aspis_core.field.M31.reduce_u64
    cases AspisV2.aspis_core.field.reduce_u64 (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)) with
    | ret x => simp [Bind.bind, Aeneas.Std.bind_ok]
    | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis]
    | div => simp [Bind.bind, Aeneas.Std.bind_div]
  rw [h5, ← eq_vercrate_M31_reduce_u64]
  unfold AspisV2Pin8.aspis_core.field.M31.reduce_u64
  rw [eq_crate_m31_M31_reduce, eq_crate_m31_M31_get]
  obtain ⟨r2, hr2, hv2, hlt2⟩ := reduce_u64_spec (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  rw [hr2]; simp only [SolmathFields.m31.M31.get, Bind.bind, Aeneas.Std.bind_ok]
  congr 1; apply UScalar.val_eq_imp
  have hmv : rm.val = (ra.val * rb.val) % 2147483647 := by
    have h1 := congrArg ZMod.val hmodm
    rw [ZMod.val_natCast_of_lt hltm, ← Nat.cast_mul, ZMod.val_natCast] at h1
    exact h1
  have hprod : (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    rw [Std.U64.wrapping_mul_val_eq, UScalar.size_def, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    have ha := a.hBounds; have hb := b.hBounds
    change a.val < 4294967296 at ha; change b.val < 4294967296 at hb
    change (a.val * b.val) % 18446744073709551616 = a.val * b.val
    exact Nat.mod_eq_of_lt (by nlinarith)
  rw [U32.cast_U64_val_eq] at hva hvb
  rw [hmv, hv2, hprod, hva, hvb, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem M31_sub_eq_of_canon (a b : AspisV2.aspis_core.field.M31)
    (ha : a.val < 2147483647) (hb : b.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.M31.sub a b = AspisV2.aspis_core.field.M31.sub a b ∧
    ∃ r, AspisV2Pin8.aspis_core.field.M31.sub a b = Result.ok r ∧ r.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.M31.sub AspisV2.aspis_core.field.M31.sub
  rw [eq_crate_m31_M31_reduce, eq_crate_m31_M31_sub, eq_crate_m31_M31_get]
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [reduce_u32_of_lt a ha, reduce_u32_of_lt b hb]
  obtain ⟨r, hr, hltr, hmod⟩ := SolmathFields.Correct.sub_correct a b ha hb
  simp only [Bind.bind, Aeneas.Std.bind_ok, hr, SolmathFields.m31.M31.get]
  have hp_val : AspisV2.aspis_core.field.P.val = 2147483647 := by
    unfold AspisV2.aspis_core.field.P; rfl
  set s := Std.U32.wrapping_sub (Std.U32.wrapping_add a AspisV2.aspis_core.field.P) b
  have hs_val : s.val = a.val + 2147483647 - b.val := by
    have hadd : (Std.U32.wrapping_add a AspisV2.aspis_core.field.P).val = a.val + 2147483647 := by
      rw [Std.U32.wrapping_add_val_eq, UScalar.size_def, hp_val]
      change (a.val + 2147483647) % 4294967296 = _; omega
    rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hadd]
    change (a.val + 2147483647 + (4294967296 - b.val)) % 4294967296 = _; omega
  have hr_val : r.val = (a.val + 2147483647 - b.val) % 2147483647 := by
    have h1 : (r.val : SolmathFields.Correct.F) = ((a.val + 2147483647 - b.val : ℕ) : SolmathFields.Correct.F) := by
      rw [hmod]
      have hcast : ((a.val + 2147483647 - b.val : ℕ) : SolmathFields.Correct.F) + (b.val : SolmathFields.Correct.F) =
          (a.val : SolmathFields.Correct.F) := by
        rw [← Nat.cast_add, show a.val + 2147483647 - b.val + b.val = a.val + 2147483647 by omega,
            Nat.cast_add, show ((2147483647 : ℕ) : SolmathFields.Correct.F) = 0 by decide, add_zero]
      exact (eq_sub_of_add_eq hcast).symm
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hltr, ZMod.val_natCast] at h2
    exact h2
  refine ⟨?_, r, rfl, hltr⟩
  split_ifs with hge
  · congr 1; apply UScalar.val_eq_imp
    have hge' : s.val ≥ 2147483647 := by
      have : AspisV2.aspis_core.field.P.val ≤ s.val := hge; omega
    have hsub : (Std.U32.wrapping_sub s AspisV2.aspis_core.field.P).val = s.val - 2147483647 := by
      rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hp_val]
      change (s.val + (4294967296 - 2147483647)) % 4294967296 = _; omega
    rw [hsub, hr_val, ← hs_val]
    have : (s.val - 2147483647) % 2147483647 = s.val % 2147483647 := by
      conv_rhs => rw [show s.val = (s.val - 2147483647) + 2147483647 by omega, Nat.add_mod_right]
    omega
  · congr 1; apply UScalar.val_eq_imp
    have hlt' : s.val < 2147483647 := by
      have : ¬ (AspisV2.aspis_core.field.P.val ≤ s.val) := hge; omega
    rw [hr_val, ← hs_val]; omega

theorem M31_double_eq_of_canon (a : AspisV2.aspis_core.field.M31)
    (ha : a.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.M31.double a = AspisV2.aspis_core.field.M31.double a ∧
    ∃ r, AspisV2Pin8.aspis_core.field.M31.double a = Result.ok r ∧ r.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.M31.double AspisV2.aspis_core.field.M31.double
    AspisV2.aspis_core.field.M31.add
  rw [eq_crate_m31_M31_reduce, eq_crate_m31_M31_double, eq_crate_m31_M31_get]
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [reduce_u32_of_lt a ha]
  unfold SolmathFields.m31.M31.double
  obtain ⟨r, hr, hltr, hmod⟩ := SolmathFields.Correct.add_correct a a ha ha
  simp only [Bind.bind, Aeneas.Std.bind_ok, hr, SolmathFields.m31.M31.get]
  have hp_eq : AspisV2.aspis_core.field.P = AspisV2.aspis_core.field.quintic.P_U32 := by
    unfold AspisV2.aspis_core.field.P AspisV2.aspis_core.field.quintic.P_U32; rfl
  obtain ⟨hc, hadd⟩ := V2.Refine.plus_ok a a ha ha
  have h5 : (if Std.U32.wrapping_add a a >= AspisV2.aspis_core.field.P
             then Result.ok (Std.U32.wrapping_sub (Std.U32.wrapping_add a a) AspisV2.aspis_core.field.P)
             else Result.ok (Std.U32.wrapping_add a a)) =
            Result.ok (V2.Refine.plus a a) := by
    unfold V2.Refine.plus; dsimp only; rw [hp_eq]; split_ifs <;> rfl
  rw [h5]
  have heq : r = V2.Refine.plus a a := u32_eq_of_absM31 hltr hc (hmod.trans hadd.symm)
  exact ⟨by rw [heq], r, rfl, hltr⟩

/-! ### 4. Direct crate constants & reducers (`solmath_fields.quintic.*`) -/

theorem eq_crate_P_U64_old :
    AspisV2Pin8.solmath_fields.quintic.P_U64 = AspisV2.aspis_core.field.quintic.P_U64 := by
  rw [eq_crate_quintic_P_U64]
  unfold SolmathFields.quintic.P_U64 AspisV2.aspis_core.field.quintic.P_U64; rfl

theorem eq_crate_P_U32_old :
    AspisV2Pin8.solmath_fields.quintic.P_U32 = AspisV2.aspis_core.field.quintic.P_U32 := by
  rw [eq_crate_quintic_P_U32]
  unfold SolmathFields.quintic.P_U32 AspisV2.aspis_core.field.quintic.P_U32; rfl

theorem crate_fold_m31_ok (x : Std.U64) :
    ∃ y : Std.U64, AspisV2Pin8.solmath_fields.quintic.fold_m31 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 := by
  rw [eq_crate_quintic_fold_m31]
  obtain ⟨y, hy, hlt, hmod⟩ := SolmathFields.Correct.fold_m31_canonical x
  refine ⟨y, hy, ?_, hlt⟩
  have h1 := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] at h1
  exact h1

theorem crate_red1_ok (x : Std.U64) :
    ∃ y : Std.U32, AspisV2Pin8.solmath_fields.quintic.red1 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 := by
  rw [eq_crate_quintic_red1]
  obtain ⟨y, hy, hlt, hmod⟩ := SolmathFields.Correct.red1_correct x
  unfold SolmathFields.Correct.absM31 at hmod
  refine ⟨y, hy, ?_, hlt⟩
  have h1 := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] at h1
  exact h1

theorem crate_red_u64_ok (x : Std.U64) :
    ∃ y : Std.U32, AspisV2Pin8.solmath_fields.quintic.red_u64 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 := by
  rw [eq_crate_quintic_red_u64]
  obtain ⟨y, hy, hlt, hmod⟩ := SolmathFields.Correct.red_u64_correct x
  unfold SolmathFields.Correct.absM31 at hmod
  refine ⟨y, hy, ?_, hlt⟩
  have h1 := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] at h1
  exact h1

/-! ### 5. `Quintic` operations discharged via `Quintic.lean` + `V2.Refine` -/

theorem eq_vercrate_Quintic_ZERO :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO =
      AspisV2.aspis_core.field.quintic.Quintic.ZERO := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO
    AspisV2.aspis_core.field.quintic.Quintic.ZERO
  rw [eq_crate_quintic_Quintic_ZERO]
  unfold SolmathFields.quintic.Quintic.ZERO; rfl

theorem eq_vercrate_Quintic_ONE :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.ONE =
      AspisV2.aspis_core.field.quintic.Quintic.ONE := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.ONE
    AspisV2.aspis_core.field.quintic.Quintic.ONE
  rw [eq_crate_quintic_Quintic_ONE]
  unfold SolmathFields.quintic.Quintic.ONE; rfl

private theorem eq_crate_Quintic_from_limbs :
    SolmathFields.quintic.Quintic.from_limbs =
      AspisV2.aspis_core.field.quintic.Quintic.from_limbs := by
  funext limbs
  unfold SolmathFields.quintic.Quintic.from_limbs
    AspisV2.aspis_core.field.quintic.Quintic.from_limbs
  have hp : SolmathFields.quintic.P_U32 = AspisV2.aspis_core.field.quintic.P_U32 := by
    unfold SolmathFields.quintic.P_U32 AspisV2.aspis_core.field.quintic.P_U32; rfl
  rw [hp]

theorem eq_vercrate_Quintic_from_le_bytes :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.from_le_bytes =
      AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes := by
  funext b
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.from_le_bytes
  rw [eq_crate_quintic_Quintic_from_le_bytes]
  have hbody : SolmathFields.quintic.Quintic.from_le_bytes b =
      AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes b := by
    unfold SolmathFields.quintic.Quintic.from_le_bytes
      AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes
    rw [eq_crate_Quintic_from_limbs]
  rw [hbody]
  cases AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes b with
  | ret o => cases o <;> simp [Bind.bind, Aeneas.Std.bind_ok]
  | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
  | div => simp [Bind.bind, Aeneas.Std.bind_div]

theorem Quintic_from_m31_eq_of_canon (v : AspisV2.aspis_core.field.M31)
    (hv : v.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31 v =
      AspisV2.aspis_core.field.quintic.Quintic.from_m31 v ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31 v = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31
    AspisV2.aspis_core.field.quintic.Quintic.from_m31
  rw [eq_crate_m31_M31_reduce, eq_crate_quintic_Quintic_from_m31]
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [reduce_u32_of_lt v hv]
  unfold SolmathFields.quintic.Quintic.from_m31
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  refine ⟨trivial, Array.make 5#usize [v, 0#u32, 0#u32, 0#u32, 0#u32], rfl, ?_⟩
  simp [SolmathFields.Correct.Canon5, SolmathFields.Correct.q5Limb,
    SolmathFields.Correct.CanonM31, SolmathFields.Correct.p, hv]

theorem Quintic_add_eq_of_canon (x y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) (hy : SolmathFields.Correct.Canon5 y) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.add x y =
      AspisV2.aspis_core.field.quintic.Quintic.add x y ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.add x y = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add
  rw [eq_crate_quintic_Quintic_add]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_add_correct x y hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.f_add x y hx hy
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_add, eF5_absF5, eF5_absF5]⟩

theorem Quintic_sub_eq_of_canon (x y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) (hy : SolmathFields.Correct.Canon5 y) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.sub x y =
      AspisV2.aspis_core.field.quintic.Quintic.sub x y ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.sub x y = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.sub
  rw [eq_crate_quintic_Quintic_sub]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_sub_correct x y hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.f_sub x y hx hy
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_sub, eF5_absF5, eF5_absF5]⟩

theorem Quintic_add_m31_eq_of_canon (x : AspisV2.aspis_core.field.quintic.Quintic) (c : Std.U32)
    (hx : SolmathFields.Correct.Canon5 x) (hc : c.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 x c =
      AspisV2.aspis_core.field.quintic.Quintic.add_m31 x c ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 x c = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31
  rw [eq_crate_quintic_Quintic_add_m31]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_add_m31_correct x c hx hc
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨cp, ep⟩ := V2.Refine.plus_ok (V2.Refine.limb x 0) c x0 hc
  have h5 : AspisV2.aspis_core.field.quintic.Quintic.add_m31 x c =
      Result.ok (V2.Refine.five (V2.Refine.plus (V2.Refine.limb x 0) c)
        (V2.Refine.limb x 1) (V2.Refine.limb x 2) (V2.Refine.limb x 3) (V2.Refine.limb x 4)) := by
    unfold AspisV2.aspis_core.field.quintic.Quintic.add_m31 V2.Refine.plus V2.Refine.five
    dsimp only
    simp only [V2.Refine.idx0, V2.Refine.idx1, V2.Refine.idx2, V2.Refine.idx3, V2.Refine.idx4,
      Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
    split_ifs <;> simp [Bind.bind, Aeneas.Std.bind_ok]
  have hc2 : V2.Refine.CanonF (V2.Refine.five (V2.Refine.plus (V2.Refine.limb x 0) c)
      (V2.Refine.limb x 1) (V2.Refine.limb x 2) (V2.Refine.limb x 3) (V2.Refine.limb x 4)) :=
    ⟨cp, x1, x2, x3, x4⟩
  have ha2 : V2.Refine.absF (V2.Refine.five (V2.Refine.plus (V2.Refine.limb x 0) c)
      (V2.Refine.limb x 1) (V2.Refine.limb x 2) (V2.Refine.limb x 3) (V2.Refine.limb x 4)) =
      eF5 (SolmathFields.Correct.absF5 x +
        algebraMap SolmathFields.Correct.F SolmathFields.Correct.F5 (SolmathFields.Correct.absM31 c)) := by
    rw [V2.Refine.abs_five, ep, map_add, eF5_absF5, eF5_algebraMap]
    unfold V2.Refine.absF V2.Refine.eval5
    dsimp only; rw [map_add]
    have hc_eq : V2.Refine.absM31 c = SolmathFields.Correct.absM31 c := rfl
    rw [hc_eq]; ring
  exact quintic_eq_of_abs ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩ ⟨_, h5, hc2, ha2⟩

theorem Quintic_mul_eq_of_canon (x y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) (hy : SolmathFields.Correct.Canon5 y) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul x y =
      AspisV2.aspis_core.field.quintic.Quintic.mul x y ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul x y = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul
  rw [eq_crate_quintic_Quintic_mul]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_mul_correct x y hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.f_mul x y hx hy
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_mul, eF5_absF5, eF5_absF5]⟩

theorem Quintic_mul_add_eq_of_canon (x y w : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) (hy : SolmathFields.Correct.Canon5 y)
    (hw : SolmathFields.Correct.Canon5 w) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add x y w =
      AspisV2.aspis_core.field.quintic.Quintic.mul_add x y w ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add x y w = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add
  rw [eq_crate_quintic_Quintic_mul_add]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_mul_add_correct x y w hx hy hw
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.f_mul_add x y w hx hy hw
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_add, map_mul, eF5_absF5, eF5_absF5, eF5_absF5]⟩

theorem Quintic_square_eq_of_canon (x : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.square x =
      AspisV2.aspis_core.field.quintic.Quintic.square x ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.square x = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.square
  rw [eq_crate_quintic_Quintic_square]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_square_correct x hx
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.f_square x hx
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_pow, eF5_absF5]⟩

theorem Quintic_pow5_eq_of_canon (x : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 x =
      AspisV2.aspis_core.field.quintic.Quintic.pow5 x ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 x = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5
    AspisV2.aspis_core.field.quintic.Quintic.pow5
  rw [eq_crate_quintic_Quintic_pow5]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.quintic_pow5_correct x hx
  obtain ⟨s, hs, cs, abs_s⟩ := V2.Refine.f_square x hx
  obtain ⟨s2, hs2, cs2, abs_s2⟩ := V2.Refine.f_square s cs
  obtain ⟨p5, hp5, cp5, ap5⟩ := V2.Refine.f_mul s2 x cs2 hx
  have h5 : (AspisV2.aspis_core.field.quintic.Quintic.square x >>= fun s =>
      AspisV2.aspis_core.field.quintic.Quintic.square s >>= fun q =>
      AspisV2.aspis_core.field.quintic.Quintic.mul q x) = Result.ok p5 := by
    simp only [hs, hs2, hp5, Bind.bind, Aeneas.Std.bind_ok]
  have ha5 : V2.Refine.absF p5 = eF5 (SolmathFields.Correct.absF5 x ^ 5) := by
    rw [ap5, abs_s2, abs_s, map_pow, eF5_absF5]; ring
  exact quintic_eq_of_abs ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩ ⟨p5, h5, cp5, ha5⟩

theorem Quintic_inv_f_eq_of_canon (x : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) :
    AspisV2Pin8.solmath_fields.quintic.inv_f x =
      AspisV2.aspis_core.field.quintic.inv_f x ∧
    (∀ q, AspisV2Pin8.solmath_fields.quintic.inv_f x = Result.ok (some q) →
      SolmathFields.Correct.Canon5 q) := by
  rw [eq_crate_quintic_inv_f]
  obtain ⟨r1, hr1, hnone1, hsome1⟩ := SolmathFields.Correct.inv_f_correct x hx
  obtain ⟨r2, hr2, hmap2, hcan2⟩ := V2.Refine.f_inverse x hx
  have heq : r1 = r2 := by
    cases r1 with
    | none =>
      have hz : SolmathFields.Correct.absF5 x = 0 := hnone1.mp rfl
      have hz2 : V2.Refine.absF x = 0 := by rw [← eF5_absF5, hz, map_zero]
      rw [if_pos hz2] at hmap2
      cases r2 with
      | none => rfl
      | some q2 => simp at hmap2
    | some q1 =>
      have hnz : SolmathFields.Correct.absF5 x ≠ 0 := fun h => by
        have := hnone1.mpr h; cases this
      have hnz2 : V2.Refine.absF x ≠ 0 := fun h => hnz (eF5.injective (by rw [eF5_absF5, h, map_zero]))
      rw [if_neg hnz2] at hmap2
      cases r2 with
      | none => simp at hmap2
      | some q2 =>
        obtain ⟨hc1, hinv1⟩ := hsome1 q1 rfl
        have hc2 : V2.Refine.CanonF q2 := hcan2 q2 rfl
        have hinv2 : V2.Refine.absF q2 = (V2.Refine.absF x)⁻¹ := by
          simpa using hmap2
        congr 1
        exact absF5_inj hc1 hc2 (eF5.injective (by
          rw [hinv1, eF5_absF5, hinv2, map_inv₀, eF5_absF5]))
  refine ⟨by rw [hr1, hr2, heq], ?_⟩
  intro q hq
  rw [hr1, Result.ok.injEq] at hq
  exact (hsome1 q hq).1

theorem Quintic_double_x_f_eq_of_canon (x : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) :
    AspisV2Pin8.aspis_core.field.quintic.double_x_f x =
      AspisV2.aspis_core.field.quintic.double_x_f x ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.double_x_f x = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.double_x_f
    AspisV2.aspis_core.field.quintic.double_x_f
  rw [eq_crate_quintic_double_x_f]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.double_x_f_correct x hx
  have h1c : V2.Refine.CanonF AspisV2.aspis_core.field.quintic.Quintic.ONE ∧
      V2.Refine.absF AspisV2.aspis_core.field.quintic.Quintic.ONE = 1 := by
    rw [AspisV2.aspis_core.field.quintic.Quintic.ONE]
    exact ⟨by unfold V2.Refine.CanonF V2.Refine.CanonM31; decide,
      by simp [V2.Refine.absF, V2.Refine.limb, V2.Refine.absM31, V2.Refine.eval5]⟩
  obtain ⟨s, hs, cs, abs_s⟩ := V2.Refine.f_square x hx
  obtain ⟨d, hd, cd, ad⟩ := V2.Refine.f_add s s cs cs
  obtain ⟨r, hr, cr, ar⟩ := V2.Refine.f_sub d _ cd h1c.1
  have h5 : (AspisV2.aspis_core.field.quintic.Quintic.square x >>= fun s =>
      AspisV2.aspis_core.field.quintic.Quintic.add s s >>= fun q =>
      AspisV2.aspis_core.field.quintic.Quintic.sub q AspisV2.aspis_core.field.quintic.Quintic.ONE) =
      Result.ok r := by simp only [hs, hd, hr, Bind.bind, Aeneas.Std.bind_ok]
  have ha5 : V2.Refine.absF r = eF5 (2 * SolmathFields.Correct.absF5 x ^ 2 - 1) := by
    rw [ar, ad, abs_s, h1c.2, map_sub, map_mul, map_ofNat, map_pow, map_one, eF5_absF5]; ring
  exact quintic_eq_of_abs ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩ ⟨r, h5, cr, ha5⟩

theorem Quintic_circle_point_from_param_f_eq_of_canon (t : AspisV2.aspis_core.field.quintic.Quintic)
    (ht : SolmathFields.Correct.Canon5 t) :
    AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f t =
      AspisV2.aspis_core.field.quintic.circle_point_from_param_f t ∧
    (∀ pt, AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f t = Result.ok (some pt) →
      SolmathFields.Correct.Canon5 pt.x ∧ SolmathFields.Correct.Canon5 pt.y) := by
  unfold AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f
  rw [eq_crate_quintic_circle_point_from_param_f]
  obtain ⟨r1, hr1, hnone1, hsome1⟩ := SolmathFields.Correct.circle_point_from_param_f_correct t ht
  obtain ⟨r2, hr2, hnone2, hsome2⟩ := V2.Refine.circle_draw option_laws_proved t ht
  have hexcl : (∃ a : SolmathFields.Correct.F,
      SolmathFields.Correct.absF5 t = algebraMap SolmathFields.Correct.F SolmathFields.Correct.F5 a) ↔
      V2.Refine.absF t ∈ V2.Sound.Record.excluded := by
    rw [← V2.Refine.base_value t ht]
    constructor
    · rintro ⟨a, ha⟩
      have hc := SolmathFields.Correct.quintic_coords t
      rw [ha] at hc
      have h0 : ∀ i : Fin 5, i.val ≠ 0 →
          SolmathFields.Correct.absM31 (SolmathFields.Correct.q5Limb t i.val) = 0 := by
        intro i hi
        have hci := congrFun hc i
        have hb : SolmathFields.Correct.quinticBasis
            (algebraMap SolmathFields.Correct.F SolmathFields.Correct.F5 a) i = 0 := by
          have : algebraMap SolmathFields.Correct.F SolmathFields.Correct.F5 a =
              SolmathFields.Correct.quinticBasis.symm ![a, 0, 0, 0, 0] := by
            rw [SolmathFields.Correct.basis5]; simp [SolmathFields.Correct.eval5]
          rw [this, Equiv.apply_symm_apply]
          fin_cases i <;> simp_all
        fin_cases i <;> simp_all
      have hzero : ∀ i : Fin 5, i.val ≠ 0 → SolmathFields.Correct.q5Limb t i.val = 0#u32 := by
        intro i hi
        exact u32_eq_of_absM31 ((SolmathFields.Correct.canon5_forall t).mp ht i.val i.isLt) (by decide) (h0 i hi)
      exact ⟨hzero ⟨1, by decide⟩ (by decide), hzero ⟨2, by decide⟩ (by decide),
             hzero ⟨3, by decide⟩ (by decide), hzero ⟨4, by decide⟩ (by decide)⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨SolmathFields.Correct.absM31 (SolmathFields.Correct.q5Limb t 0), ?_⟩
      unfold SolmathFields.Correct.absF5 SolmathFields.Correct.eval5
      have e1 : SolmathFields.Correct.q5Limb t 1 = 0#u32 := h1
      have e2 : SolmathFields.Correct.q5Limb t 2 = 0#u32 := h2
      have e3 : SolmathFields.Correct.q5Limb t 3 = 0#u32 := h3
      have e4 : SolmathFields.Correct.q5Limb t 4 = 0#u32 := h4
      rw [e1, e2, e3, e4]
      simp [SolmathFields.Correct.absM31]
  rw [hr1]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  cases r1 with
  | none =>
    have hmem : V2.Refine.absF t ∈ V2.Sound.Record.excluded := hexcl.mp (hnone1.mp rfl)
    have hr2n : r2 = none := hnone2.mpr hmem
    rw [hr2, hr2n]
    exact ⟨rfl, fun _ h => by rw [Result.ok.injEq] at h; cases h⟩
  | some pt1 =>
    have hnmem : V2.Refine.absF t ∉ V2.Sound.Record.excluded := fun h => by
      have := hnone1.mpr (hexcl.mpr h); cases this
    cases r2 with
    | none => exact absurd (hnone2.mp rfl) hnmem
    | some pt2 =>
      obtain ⟨hx1, hy1, hax1, hay1, _⟩ := hsome1 pt1 rfl
      obtain ⟨hx2, hy2, hax2, hay2⟩ := hsome2 pt2 rfl
      have hpx : pt1.x = pt2.x := absF5_inj hx1 hx2 (eF5.injective (by
        rw [hax1, eF5_absF5, hax2, map_div₀, map_sub, map_add, map_one, map_pow, eF5_absF5]))
      have hpy : pt1.y = pt2.y := absF5_inj hy1 hy2 (eF5.injective (by
        rw [hay1, eF5_absF5, hay2, map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow, eF5_absF5]; ring))
      have hpt : ({ x := pt1.x, y := pt1.y } : AspisV2.aspis_core.field.quintic.QuinticCirclePoint) = pt2 := by
        cases pt2; simp only at hpx hpy; subst hpx; subst hpy; rfl
      dsimp only
      rw [hr2, hpt]
      exact ⟨rfl, fun pt h => by rw [Result.ok.injEq] at h; injection h with h'; subst h'; exact ⟨hx2, hy2⟩⟩

theorem Quintic_pack_base4_eq_of_canon (u : Slice AspisV2.aspis_core.field.quintic.Quintic)
    (a b c d : AspisV2.aspis_core.field.quintic.Quintic)
    (ha : Slice.index_usize u 0#usize = Result.ok a)
    (hb : Slice.index_usize u 1#usize = Result.ok b)
    (hc : Slice.index_usize u 2#usize = Result.ok c)
    (hd : Slice.index_usize u 3#usize = Result.ok d)
    (ca : SolmathFields.Correct.Canon5 a) (cb : SolmathFields.Correct.Canon5 b)
    (cc : SolmathFields.Correct.Canon5 c) (cd : SolmathFields.Correct.Canon5 d) :
    AspisV2Pin8.aspis_core.field.quintic.pack_base4 u =
      AspisV2.aspis_core.field.quintic.pack_base4 u ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.pack_base4 u = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.pack_base4
  rw [eq_crate_quintic_pack_base4]
  let s4 := Array.to_slice (Array.make 4#usize [a, b, c, d])
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.pack_base4_correct s4 a b c d rfl rfl rfl rfl ca cb cc cd
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.OnlineProof.pack_base4_refines u a b c d ha hb hc hd ca cb cc cd
  exact quintic_eq_of_abs
    ⟨z1, by
      simp only [ha, hb, hc, hd, Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
      dsimp only [s4] at hz1
      rw [hz1]; simp only [Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by
      rw [ha2, map_add, map_add, map_add, map_mul, map_mul, map_mul,
          map_pow, map_pow, eF5_absF5, eF5_absF5, eF5_absF5, eF5_absF5, eF5_xF5]⟩

/-! ### 6. `Prepared`, `DenseDot`, `ScalarDot` relations discharged via `Quintic.lean` -/

def PreparedRel (p9 : AspisV2Pin8.aspis_core.field.quintic.Prepared)
    (p5 : AspisV2.aspis_core.field.quintic.Prepared) : Prop :=
  SolmathFields.Correct.PreparedValid p9 ∧ V2.Refine.built p5 ∧
  p9.value = p5.value ∧ SolmathFields.Correct.Canon5 p5.value

theorem Prepared_new_rel (y : AspisV2.aspis_core.field.quintic.Quintic)
    (hy : SolmathFields.Correct.Canon5 y) :
    ∃ p9 p5,
      AspisV2Pin8.aspis_core.field.quintic.Prepared.new y = Result.ok p9 ∧
      AspisV2.aspis_core.field.quintic.Prepared.new y = Result.ok p5 ∧
      PreparedRel p9 p5 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.new
  rw [eq_crate_quintic_Prepared_new]
  obtain ⟨p9, hp9, hv9, hval9⟩ := SolmathFields.Correct.prepared_new_correct y hy
  obtain ⟨p5, hp5, hv5, hbuilt5⟩ := V2.Refine.build_multiplier y hy
  exact ⟨p9, p5, by simp [hp9, Bind.bind, Aeneas.Std.bind_ok], hp5, hval9, hbuilt5, by rw [hv9, hv5], by rw [hv5]; exact hy⟩

theorem Prepared_mul_eq_of_rel {p9 : AspisV2Pin8.aspis_core.field.quintic.Prepared}
    {p5 : AspisV2.aspis_core.field.quintic.Prepared} (hrel : PreparedRel p9 p5)
    (x : AspisV2.aspis_core.field.quintic.Quintic) (hx : SolmathFields.Correct.Canon5 x) :
    AspisV2Pin8.aspis_core.field.quintic.Prepared.mul p9 x =
      AspisV2.aspis_core.field.quintic.Prepared.mul p5 x ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Prepared.mul p9 x = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.mul
  rw [eq_crate_quintic_Prepared_mul]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.prepared_mul_correct p9 x hrel.1 hx
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.prepared_mul p5 x hrel.2.1 hx
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_mul, eF5_absF5, eF5_absF5, hrel.2.2.1]⟩

theorem Prepared_mul_add_eq_of_rel {p9 : AspisV2Pin8.aspis_core.field.quintic.Prepared}
    {p5 : AspisV2.aspis_core.field.quintic.Prepared} (hrel : PreparedRel p9 p5)
    (x w : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) (hw : SolmathFields.Correct.Canon5 w) :
    AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p9 x w =
      AspisV2.aspis_core.field.quintic.Prepared.mul_add p5 x w ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p9 x w = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add
  rw [eq_crate_quintic_Prepared_mul_add]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.prepared_mul_add_correct p9 x w hrel.1 hx hw
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.prepared_mul_add p5 x w hrel.2.1 hx hw
  exact quintic_eq_of_abs
    ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_add, map_mul, eF5_absF5, eF5_absF5, eF5_absF5, hrel.2.2.1]⟩

/-- Old `AspisV2.DenseDot` accumulator invariant (directly over `V2.Refine`). -/
def OldDenseVal (s : AspisV2.aspis_core.field.quintic.DenseDot) (n : ℕ) (v : V2.Sound.F) : Prop :=
  (∀ i < 5, (V2.Refine.limb s.sums i).val ≤ n * V2.Refine.cap) ∧
  V2.Refine.eval5 (V2.Refine.limb s.sums 0).val (V2.Refine.limb s.sums 1).val
    (V2.Refine.limb s.sums 2).val (V2.Refine.limb s.sums 3).val
    (V2.Refine.limb s.sums 4).val = v

private theorem old_dense_init :
    ∃ s, AspisV2.aspis_core.field.quintic.DenseDot.new = Result.ok s ∧ OldDenseVal s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change V2.Refine.eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0
    simp [V2.Refine.eval5]

private theorem old_dense_step {s : AspisV2.aspis_core.field.quintic.DenseDot} {n : ℕ} {v : V2.Sound.F}
    (hs : OldDenseVal s n v) (room : (n + 1) * V2.Refine.cap < 18446744073709551616)
    {x y : AspisV2.aspis_core.field.quintic.Quintic} (cx : V2.Refine.CanonF x) (cy : V2.Refine.CanonF y) :
    ∃ t, AspisV2.aspis_core.field.quintic.DenseDot.push s x y = Result.ok t ∧
      OldDenseVal t (n + 1) (v + V2.Refine.absF x * V2.Refine.absF y) := by
  obtain ⟨r, er, a, b, c, d, e, ha, hb, hc, hd, he, val⟩ := V2.Refine.raw_product x y cx cy
  let w : ℕ → Std.U64 := fun i => Std.U64.wrapping_add (V2.Refine.limb s.sums i) (V2.Refine.limb r i)
  have hw_val : ∀ i < 5, (V2.Refine.limb r i).val ≤ V2.Refine.cap →
      (w i).val = (V2.Refine.limb s.sums i).val + (V2.Refine.limb r i).val ∧
      (w i).val ≤ (n + 1) * V2.Refine.cap := by
    intro i hi hri
    have hsi := hs.1 i hi
    have hsum : (V2.Refine.limb s.sums i).val + (V2.Refine.limb r i).val < 18446744073709551616 := by
      have h1 : n * V2.Refine.cap + V2.Refine.cap = (n + 1) * V2.Refine.cap := by ring
      omega
    have hv : (w i).val = (V2.Refine.limb s.sums i).val + (V2.Refine.limb r i).val := by
      rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt hsum
    have hle : (w i).val ≤ (n + 1) * V2.Refine.cap := by
      have h1 : n * V2.Refine.cap + V2.Refine.cap = (n + 1) * V2.Refine.cap := by ring
      omega
    exact ⟨hv, hle⟩
  have h0 := hw_val 0 (by decide) ha.1
  have h1 := hw_val 1 (by decide) hb.1
  have h2 := hw_val 2 (by decide) hc.1
  have h3 := hw_val 3 (by decide) hd.1
  have h4 := hw_val 4 (by decide) he.1
  refine ⟨⟨V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)⟩, ?_, ?_, ?_⟩
  · unfold AspisV2.aspis_core.field.quintic.DenseDot.push
    rw [er]
    simp only [V2.Refine.idx0, V2.Refine.idx1, V2.Refine.idx2, V2.Refine.idx3, V2.Refine.idx4,
      Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
    rw [← V2.Refine.expand_five s.sums]
    simp [V2.Refine.five, V2.Refine.limb, Array.update, Array.make, Bind.bind, Aeneas.Std.bind_ok, w]
  · intro i hi
    have hli : V2.Refine.limb (V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)) i = w i := by
      interval_cases i <;> rfl
    rw [hli]
    interval_cases i
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2
  · have hli0 : V2.Refine.limb (V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)) 0 = w 0 := rfl
    have hli1 : V2.Refine.limb (V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)) 1 = w 1 := rfl
    have hli2 : V2.Refine.limb (V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)) 2 = w 2 := rfl
    have hli3 : V2.Refine.limb (V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)) 3 = w 3 := rfl
    have hli4 : V2.Refine.limb (V2.Refine.five (w 0) (w 1) (w 2) (w 3) (w 4)) 4 = w 4 := rfl
    rw [hli0, hli1, hli2, hli3, hli4, h0.1, h1.1, h2.1, h3.1, h4.1]
    simp only [Nat.cast_add, ha.2, hb.2, hc.2, hd.2, he.2]
    rw [V2.Refine.eval5_add, hs.2, val]

def DenseDotRelC (n : ℕ) (d9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot)
    (d5 : AspisV2.aspis_core.field.quintic.DenseDot) : Prop :=
  ∃ v : SolmathFields.Correct.F5,
    SolmathFields.Correct.DenseDotInv d9 n v ∧ OldDenseVal d5 n (eF5 v)

theorem DenseDot_new_relC :
    ∃ d9 d5,
      AspisV2Pin8.aspis_core.field.quintic.DenseDot.new = Result.ok d9 ∧
      AspisV2.aspis_core.field.quintic.DenseDot.new = Result.ok d5 ∧
      DenseDotRelC 0 d9 d5 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.new
  rw [eq_crate_quintic_DenseDot_new]
  obtain ⟨d9, h9, inv9⟩ := SolmathFields.Correct.dense_dot_new_correct
  obtain ⟨d5, h5, inv5⟩ := old_dense_init
  refine ⟨d9, d5, by simp [h9, Bind.bind, Aeneas.Std.bind_ok], h5, 0, inv9, ?_⟩
  rw [map_zero]; exact inv5

theorem DenseDot_push_relC {n : ℕ} (hn : n < 1000000)
    {d9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot}
    {d5 : AspisV2.aspis_core.field.quintic.DenseDot}
    (hrel : DenseDotRelC n d9 d5)
    (x y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : SolmathFields.Correct.Canon5 x) (hy : SolmathFields.Correct.Canon5 y) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 x y = Result.ok d9' ∧
      AspisV2.aspis_core.field.quintic.DenseDot.push d5 x y = Result.ok d5' ∧
      DenseDotRelC (n + 1) d9' d5' := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.push
  rw [eq_crate_quintic_DenseDot_push]
  obtain ⟨v, inv9, inv5⟩ := hrel
  have hroom9 : (n + 1) * SolmathFields.Correct.cap5 < 18446744073709551616 := by
    change (n + 1) * 137438953408 < 18446744073709551616; omega
  have hroom5 : (n + 1) * V2.Refine.cap < 18446744073709551616 := by
    change (n + 1) * 137438953408 < 18446744073709551616; omega
  obtain ⟨d9', h9', inv9'⟩ := SolmathFields.Correct.dense_dot_push_correct inv9 hroom9 hx hy
  obtain ⟨d5', h5', inv5'⟩ := old_dense_step inv5 hroom5 hx hy
  refine ⟨d9', d5', by simp [h9', Bind.bind, Aeneas.Std.bind_ok], h5',
    v + SolmathFields.Correct.absF5 x * SolmathFields.Correct.absF5 y, inv9', ?_⟩
  rw [map_add, map_mul, eF5_absF5, eF5_absF5]; exact inv5'

theorem DenseDot_finish_eqC {n : ℕ}
    {d9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot}
    {d5 : AspisV2.aspis_core.field.quintic.DenseDot}
    (hrel : DenseDotRelC n d9 d5) :
    AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish d9 =
      AspisV2.aspis_core.field.quintic.DenseDot.finish d5 ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish d9 = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish
  rw [eq_crate_quintic_DenseDot_finish]
  obtain ⟨v, inv9, inv5⟩ := hrel
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.dense_dot_finish_correct d9
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.dense_finish d5
  rw [inv9.2] at ha1
  rw [inv5.2] at ha2
  exact quintic_eq_of_abs ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩ ⟨z2, hz2, hc2, ha2⟩

def ScalarDotRelC (n : ℕ) (d9 : AspisV2Pin8.aspis_core.field.quintic.ScalarDot)
    (d5 : AspisV2.aspis_core.field.quintic.ScalarDot) : Prop :=
  ∃ v : SolmathFields.Correct.F5,
    SolmathFields.Correct.ScalarDotInv d9 n v ∧ V2.Refine.OnlineProof.ScalarDotVal d5 n (eF5 v)

theorem ScalarDot_new_relC :
    ∃ d9 d5,
      AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new = Result.ok d9 ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.new = Result.ok d5 ∧
      ScalarDotRelC 0 d9 d5 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new
  rw [eq_crate_quintic_ScalarDot_new]
  obtain ⟨d9, h9, inv9⟩ := SolmathFields.Correct.scalar_dot_new_correct
  obtain ⟨d5, h5, inv5⟩ := V2.Refine.OnlineProof.scalar_dot_init
  refine ⟨d9, d5, by simp [h9, Bind.bind, Aeneas.Std.bind_ok], h5, 0, inv9, ?_⟩
  rw [map_zero]; exact inv5

private theorem usize_size_ge_32 : 4294967296 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  have hbits : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) hbits)

theorem ScalarDot_push_relC {n : ℕ} (hn : n + 1 < 4294967296)
    {d9 : AspisV2Pin8.aspis_core.field.quintic.ScalarDot}
    {d5 : AspisV2.aspis_core.field.quintic.ScalarDot}
    (hrel : ScalarDotRelC n d9 d5)
    (x : AspisV2.aspis_core.field.quintic.Quintic) (y : AspisV2.aspis_core.field.M31)
    (hx : SolmathFields.Correct.Canon5 x) (hy : y.val < 2147483647) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push d9 x y = Result.ok d9' ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.push d5 x y = Result.ok d5' ∧
      ScalarDotRelC (n + 1) d9' d5' := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push
  rw [eq_crate_m31_M31_reduce, eq_crate_quintic_ScalarDot_push]
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [reduce_u32_of_lt y hy]
  obtain ⟨v, inv9, inv5⟩ := hrel
  have hcnt : n + 1 < UScalar.size .Usize := lt_of_lt_of_le hn usize_size_ge_32
  obtain ⟨d9', h9', inv9'⟩ := SolmathFields.Correct.scalar_dot_push_correct inv9 hcnt hx hy
  obtain ⟨d5', h5', inv5'⟩ := V2.Refine.OnlineProof.scalar_dot_push inv5 hcnt hx hy
  refine ⟨d9', d5', by simp [Bind.bind, Aeneas.Std.bind_ok, h9'], h5',
    v + SolmathFields.Correct.absF5 x *
      algebraMap SolmathFields.Correct.F SolmathFields.Correct.F5 (SolmathFields.Correct.absM31 y),
    inv9', ?_⟩
  rw [map_add, map_mul, eF5_absF5, eF5_algebraMap]; exact inv5'

theorem ScalarDot_finish_eqC {n : ℕ}
    {d9 : AspisV2Pin8.aspis_core.field.quintic.ScalarDot}
    {d5 : AspisV2.aspis_core.field.quintic.ScalarDot}
    (hrel : ScalarDotRelC n d9 d5) :
    AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish d9 =
      AspisV2.aspis_core.field.quintic.ScalarDot.finish d5 ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish d9 = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish
  rw [eq_crate_quintic_ScalarDot_finish]
  obtain ⟨v, inv9, inv5⟩ := hrel
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.scalar_dot_finish_correct d9
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.OnlineProof.scalar_dot_finish inv5
  rw [inv9.2.2] at ha1
  exact quintic_eq_of_abs ⟨z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩ ⟨z2, hz2, hc2, ha2⟩

theorem Quintic_sum_products4_eq_of_canon
    (x y : Array AspisV2.aspis_core.field.quintic.Quintic 4#usize)
    (hx : ∀ i : Fin 4, SolmathFields.Correct.Canon5 (x.val[i.val]?.getD (Array.repeat 5#usize 0#u32)))
    (hy : ∀ i : Fin 4, SolmathFields.Correct.Canon5 (y.val[i.val]?.getD (Array.repeat 5#usize 0#u32))) :
    AspisV2Pin8.aspis_core.field.quintic.sum_products4 x y =
      AspisV2.aspis_core.field.quintic.sum_products4 x y ∧
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.sum_products4 x y = Result.ok q ∧
      SolmathFields.Correct.Canon5 q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.sum_products4
    AspisV2.aspis_core.field.quintic.sum_products4
  rw [eq_crate_quintic_sum_products4]
  let xi : ℕ → AspisV2.aspis_core.field.quintic.Quintic := fun k => x.val[k]?.getD (Array.repeat 5#usize 0#u32)
  let yi : ℕ → AspisV2.aspis_core.field.quintic.Quintic := fun k => y.val[k]?.getD (Array.repeat 5#usize 0#u32)
  have hxi : ∀ i : Usize, i.val < 4 → Array.index_usize x i = Result.ok (xi i.val) := by
    intro i hi; have hlt : i.val < x.val.length := by rw [x.property]; exact hi
    simp [Array.index_usize, xi, List.getElem?_eq_getElem hlt]
  have hyi : ∀ i : Usize, i.val < 4 → Array.index_usize y i = Result.ok (yi i.val) := by
    intro i hi; have hlt : i.val < y.val.length := by rw [y.property]; exact hi
    simp [Array.index_usize, yi, List.getElem?_eq_getElem hlt]
  have hgetD_x : ∀ i < 4, x.val.getD i SolmathFields.quintic.Quintic.ZERO = xi i := by
    intro i hi
    have hlt : i < x.val.length := by rw [x.property]; exact hi
    simp [xi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hgetD_y : ∀ i < 4, y.val.getD i SolmathFields.quintic.Quintic.ZERO = yi i := by
    intro i hi
    have hlt : i < y.val.length := by rw [y.property]; exact hi
    simp [yi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.sum_products4_correct x y
    (fun i hi => by rw [hgetD_x i hi]; exact hx ⟨i, hi⟩)
    (fun i hi => by rw [hgetD_y i hi]; exact hy ⟨i, hi⟩)
  rw [hgetD_x 0 (by decide), hgetD_x 1 (by decide), hgetD_x 2 (by decide), hgetD_x 3 (by decide),
      hgetD_y 0 (by decide), hgetD_y 1 (by decide), hgetD_y 2 (by decide), hgetD_y 3 (by decide)] at ha1
  have hx0 : V2.Refine.CanonF (xi 0) := hx ⟨0, by decide⟩
  have hx1 : V2.Refine.CanonF (xi 1) := hx ⟨1, by decide⟩
  have hx2 : V2.Refine.CanonF (xi 2) := hx ⟨2, by decide⟩
  have hx3 : V2.Refine.CanonF (xi 3) := hx ⟨3, by decide⟩
  have hy0 : V2.Refine.CanonF (yi 0) := hy ⟨0, by decide⟩
  have hy1 : V2.Refine.CanonF (yi 1) := hy ⟨1, by decide⟩
  have hy2 : V2.Refine.CanonF (yi 2) := hy ⟨2, by decide⟩
  have hy3 : V2.Refine.CanonF (yi 3) := hy ⟨3, by decide⟩
  obtain ⟨d50, h50, inv0⟩ := old_dense_init
  obtain ⟨d51, h51, inv1⟩ := old_dense_step inv0 (by change 1 * 137438953408 < 18446744073709551616; decide) hx0 hy0
  obtain ⟨d52, h52, inv2⟩ := old_dense_step inv1 (by change 2 * 137438953408 < 18446744073709551616; decide) hx1 hy1
  obtain ⟨d53, h53, inv3⟩ := old_dense_step inv2 (by change 3 * 137438953408 < 18446744073709551616; decide) hx2 hy2
  obtain ⟨d54, h54, inv4⟩ := old_dense_step inv3 (by change 4 * 137438953408 < 18446744073709551616; decide) hx3 hy3
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.dense_finish d54
  rw [inv4.2] at ha2
  have h5 : (AspisV2.aspis_core.field.quintic.DenseDot.new >>= fun dot =>
      Array.index_usize x 0#usize >>= fun q => Array.index_usize y 0#usize >>= fun q1 =>
      AspisV2.aspis_core.field.quintic.DenseDot.push dot q q1 >>= fun dot1 =>
      Array.index_usize x 1#usize >>= fun q2 => Array.index_usize y 1#usize >>= fun q3 =>
      AspisV2.aspis_core.field.quintic.DenseDot.push dot1 q2 q3 >>= fun dot2 =>
      Array.index_usize x 2#usize >>= fun q4 => Array.index_usize y 2#usize >>= fun q5 =>
      AspisV2.aspis_core.field.quintic.DenseDot.push dot2 q4 q5 >>= fun dot3 =>
      Array.index_usize x 3#usize >>= fun q6 => Array.index_usize y 3#usize >>= fun q7 =>
      AspisV2.aspis_core.field.quintic.DenseDot.push dot3 q6 q7 >>= fun dot4 =>
      AspisV2.aspis_core.field.quintic.DenseDot.finish dot4) = Result.ok z2 := by
    simp only [h50, hxi 0#usize (by decide), hyi 0#usize (by decide),
      hxi 1#usize (by decide), hyi 1#usize (by decide),
      hxi 2#usize (by decide), hyi 2#usize (by decide),
      hxi 3#usize (by decide), hyi 3#usize (by decide),
      UScalar.ofNatCore_val_eq, Bind.bind, Aeneas.Std.bind_ok]
    rw [h51]; simp only [Bind.bind, Aeneas.Std.bind_ok]
    rw [h52]; simp only [Bind.bind, Aeneas.Std.bind_ok]
    rw [h53]; simp only [Bind.bind, Aeneas.Std.bind_ok]
    rw [h54]; simp only [Bind.bind, Aeneas.Std.bind_ok]
    exact hz2
  have expand4 : ∀ (dflt : AspisV2.aspis_core.field.quintic.Quintic)
      (a : Array AspisV2.aspis_core.field.quintic.Quintic 4#usize),
      Array.make 4#usize [a.val[0]?.getD dflt, a.val[1]?.getD dflt,
        a.val[2]?.getD dflt, a.val[3]?.getD dflt] (by simp) = a := by
    intro dflt a; apply Aeneas.Std.Array.ext
    have h := a.property
    simp only [Array.make_val]
    generalize a.val = l at h ⊢
    match l with
    | [a0, a1, a2, a3] => rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  exact quintic_eq_of_abs
    ⟨z1, by
      simp only [hxi 0#usize (by decide), hxi 1#usize (by decide),
        hxi 2#usize (by decide), hxi 3#usize (by decide),
        hyi 0#usize (by decide), hyi 1#usize (by decide),
        hyi 2#usize (by decide), hyi 3#usize (by decide),
        UScalar.ofNatCore_val_eq, Bind.bind, Aeneas.Std.bind_ok]
      have hx4 : Array.make 4#usize [xi 0, xi 1, xi 2, xi 3] (by simp) = x :=
        expand4 (Array.repeat 5#usize 0#u32) x
      have hy4 : Array.make 4#usize [yi 0, yi 1, yi 2, yi 3] (by simp) = y :=
        expand4 (Array.repeat 5#usize 0#u32) y
      rw [hx4, hy4, hz1]
      simp only [Bind.bind, Aeneas.Std.bind_ok], hc1, ha1⟩
    ⟨z2, h5, hc2, by
      rw [ha2, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
          eF5_absF5, eF5_absF5, eF5_absF5, eF5_absF5, eF5_absF5, eF5_absF5, eF5_absF5, eF5_absF5]
      change 0 + V2.Refine.absF (xi 0) * V2.Refine.absF (yi 0) +
        V2.Refine.absF (xi 1) * V2.Refine.absF (yi 1) +
        V2.Refine.absF (xi 2) * V2.Refine.absF (yi 2) +
        V2.Refine.absF (xi 3) * V2.Refine.absF (yi 3) = _
      ring⟩

/-! ### 7. `Decic` and `DenseDotGF` operations discharged via `Decic.lean` + `V2.Refine` -/

theorem eq_vercrate_Decic_ZERO :
    AspisV2Pin8.aspis_core.field.decic.Decic.ZERO =
      AspisV2.aspis_core.field.decic.Decic.ZERO := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.ZERO
    AspisV2.aspis_core.field.decic.Decic.ZERO
  rw [eq_crate_decic_Decic_ZERO]
  unfold SolmathFields.decic.Decic.ZERO SolmathFields.quintic.Quintic.ZERO
    AspisV2.aspis_core.field.quintic.Quintic.ZERO
  rfl

theorem eq_vercrate_Decic_ONE :
    AspisV2Pin8.aspis_core.field.decic.Decic.ONE =
      AspisV2.aspis_core.field.decic.Decic.ONE := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.ONE
    AspisV2.aspis_core.field.decic.Decic.ONE
  rw [eq_crate_decic_Decic_ONE]
  unfold SolmathFields.decic.Decic.ONE SolmathFields.quintic.Quintic.ONE
    SolmathFields.quintic.Quintic.ZERO
    AspisV2.aspis_core.field.quintic.Quintic.ONE
    AspisV2.aspis_core.field.quintic.Quintic.ZERO
  rfl

theorem eq_vercrate_Decic_new :
    AspisV2Pin8.aspis_core.field.decic.Decic.new =
      AspisV2.aspis_core.field.decic.Decic.new := by
  funext lo hi
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.new AspisV2.aspis_core.field.decic.Decic.new
  rw [eq_crate_decic_Decic_new]
  unfold SolmathFields.decic.Decic.new
  simp [Bind.bind, Aeneas.Std.bind_ok]

theorem Decic_add_eq_of_canon (x y : AspisV2.aspis_core.field.decic.Decic)
    (hx : V2.Refine.CanonG x) (hy : V2.Refine.CanonG y) :
    AspisV2Pin8.aspis_core.field.decic.Decic.add x y =
      AspisV2.aspis_core.field.decic.Decic.add x y ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.add x y = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.add
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_add]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_add_correct (toCrateDecic x) (toCrateDecic y) hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.g_add x y hx hy
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_add, eG10_absG10, eG10_absG10]⟩

theorem Decic_sub_eq_of_canon (x y : AspisV2.aspis_core.field.decic.Decic)
    (hx : V2.Refine.CanonG x) (hy : V2.Refine.CanonG y) :
    AspisV2Pin8.aspis_core.field.decic.Decic.sub x y =
      AspisV2.aspis_core.field.decic.Decic.sub x y ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.sub x y = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.sub
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_sub]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_sub_correct (toCrateDecic x) (toCrateDecic y) hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.g_sub x y hx hy
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_sub, eG10_absG10, eG10_absG10]⟩

theorem Decic_add_f_eq_of_canon (x : AspisV2.aspis_core.field.decic.Decic)
    (y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : V2.Refine.CanonG x) (hy : SolmathFields.Correct.Canon5 y) :
    AspisV2Pin8.aspis_core.field.decic.Decic.add_f x y =
      AspisV2.aspis_core.field.decic.Decic.add_f x y ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.add_f x y = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.add_f
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_add_f]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_add_f_correct (toCrateDecic x) y hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.add_f x y hx hy
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_add, eG10_absG10, eG10_algebraMap, eF5_absF5]⟩

theorem Decic_sub_f_eq_of_canon (x : AspisV2.aspis_core.field.decic.Decic)
    (y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : V2.Refine.CanonG x) (hy : SolmathFields.Correct.Canon5 y) :
    AspisV2Pin8.aspis_core.field.decic.Decic.sub_f x y =
      AspisV2.aspis_core.field.decic.Decic.sub_f x y ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.sub_f x y = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.sub_f
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_sub_f]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_sub_f_correct (toCrateDecic x) y hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.sub_f x y hx hy
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_sub, eG10_absG10, eG10_algebraMap, eF5_absF5]⟩

theorem Decic_mul_m31_eq_of_canon (x : AspisV2.aspis_core.field.decic.Decic)
    (s : AspisV2.aspis_core.field.M31)
    (hx : V2.Refine.CanonG x) (hs : s.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 x s =
      AspisV2.aspis_core.field.decic.Decic.mul_m31 x s ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 x s = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31
  rw [eq_crate_decic_Decic_new, eq_crate_m31_M31_reduce, eq_crate_decic_Decic_mul_m31]
  unfold SolmathFields.decic.Decic.new
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [reduce_u32_of_lt s hs]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_mul_m31_correct (toCrateDecic x) s hx hs
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.scale_base_g x s hx hs
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by simp [hz1, Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by
      rw [ha2, map_mul, eG10_absG10, eG10_algebraMap, eF5_algebraMap]; rfl⟩

theorem Decic_mul_f_eq_of_canon (x : AspisV2.aspis_core.field.decic.Decic)
    (y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : V2.Refine.CanonG x) (hy : SolmathFields.Correct.Canon5 y) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_f x y =
      AspisV2.aspis_core.field.decic.Decic.mul_f x y ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.mul_f x y = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_f
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_mul_f]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_mul_f_correct (toCrateDecic x) y hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.scale_g x y hx hy
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_mul, eG10_absG10, eG10_algebraMap, eF5_absF5]⟩

theorem Decic_mul_f_add_eq_of_canon (x w : AspisV2.aspis_core.field.decic.Decic)
    (y : AspisV2.aspis_core.field.quintic.Quintic)
    (hx : V2.Refine.CanonG x) (hy : SolmathFields.Correct.Canon5 y) (hw : V2.Refine.CanonG w) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add x y w =
      AspisV2.aspis_core.field.decic.Decic.mul_f_add x y w ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add x y w = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add
    AspisV2.aspis_core.field.decic.Decic.mul_f_add
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_mul_f_add]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_mul_f_add_correct (toCrateDecic x) (toCrateDecic w) y hx hw hy
  obtain ⟨qlo, hlo, clo, alo⟩ := V2.Refine.f_mul_add x.lo y w.lo hx.1 hy hw.1
  obtain ⟨qhi, hhi, chi, ahi⟩ := V2.Refine.f_mul_add x.hi y w.hi hx.2 hy hw.2
  have h5 : (AspisV2.aspis_core.field.quintic.Quintic.mul_add x.lo y w.lo >>= fun q =>
      AspisV2.aspis_core.field.quintic.Quintic.mul_add x.hi y w.hi >>= fun q1 =>
      Result.ok ({ lo := q, hi := q1 } : AspisV2.aspis_core.field.decic.Decic)) =
      Result.ok { lo := qlo, hi := qhi } := by
    simp only [hlo, hhi, Bind.bind, Aeneas.Std.bind_ok]
  have ha5 : V2.Refine.absG { lo := qlo, hi := qhi } =
      eG10 (SolmathFields.Correct.absG10 (toCrateDecic x) *
        algebraMap SolmathFields.Correct.F5 SolmathFields.Correct.G10 (SolmathFields.Correct.absF5 y) +
        SolmathFields.Correct.absG10 (toCrateDecic w)) := by
    rw [map_add, map_mul, eG10_absG10, eG10_absG10, eG10_algebraMap, eF5_absF5]
    unfold V2.Refine.absG
    rw [alo, ahi, map_add, map_mul, map_add, map_mul]; ring
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨{ lo := qlo, hi := qhi }, h5, ⟨clo, chi⟩, ha5⟩

theorem Decic_mul_eq_of_canon (x y : AspisV2.aspis_core.field.decic.Decic)
    (hx : V2.Refine.CanonG x) (hy : V2.Refine.CanonG y) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul x y =
      AspisV2.aspis_core.field.decic.Decic.mul x y ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.mul x y = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_mul]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_mul_correct (toCrateDecic x) (toCrateDecic y) hx hy
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.g_mul x y hx hy
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_mul, eG10_absG10, eG10_absG10]⟩

theorem Decic_mul_add_eq_of_canon (x y w : AspisV2.aspis_core.field.decic.Decic)
    (hx : V2.Refine.CanonG x) (hy : V2.Refine.CanonG y) (hw : V2.Refine.CanonG w) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_add x y w =
      AspisV2.aspis_core.field.decic.Decic.mul_add x y w ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.Decic.mul_add x y w = Result.ok d ∧ V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_mul_add]
  unfold SolmathFields.decic.Decic.new
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, hc1, ha1⟩ := SolmathFields.Correct.decic_mul_add_correct (toCrateDecic x) (toCrateDecic y) (toCrateDecic w) hx hy hw
  obtain ⟨z2, hz2, hc2, ha2⟩ := V2.Refine.g_mul_add x y w hx hy hw
  exact decic_eq_of_abs
    ⟨fromCrateDecic z1, by rw [hz1]; simp [Bind.bind, Aeneas.Std.bind_ok, fromCrateDecic], hc1, ha1⟩
    ⟨z2, hz2, hc2, by rw [ha2, map_add, map_mul, eG10_absG10, eG10_absG10, eG10_absG10]⟩

def DenseDotGFRelC (n : ℕ) (d9 : AspisV2Pin8.aspis_core.field.decic.DenseDotGF)
    (d5 : AspisV2.aspis_core.field.decic.DenseDotGF) : Prop :=
  DenseDotRelC n d9.lo d5.lo ∧ DenseDotRelC n d9.hi d5.hi

theorem DenseDotGF_new_relC :
    ∃ d9 d5,
      AspisV2Pin8.aspis_core.field.decic.DenseDotGF.new = Result.ok d9 ∧
      AspisV2.aspis_core.field.decic.DenseDotGF.new = Result.ok d5 ∧
      DenseDotGFRelC 0 d9 d5 := by
  unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.new
    AspisV2.aspis_core.field.decic.DenseDotGF.new
  rw [eq_crate_decic_DenseDotGF_new]
  unfold SolmathFields.decic.DenseDotGF.new
  obtain ⟨d9, d5, h9, h5, hrel⟩ := DenseDot_new_relC
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.new at h9
  rw [eq_crate_quintic_DenseDot_new] at h9
  have h9' : SolmathFields.quintic.DenseDot.new = Result.ok d9 := by
    cases hm : SolmathFields.quintic.DenseDot.new with
    | ret a => rw [hm] at h9; simp [Bind.bind, Aeneas.Std.bind_ok] at h9; rw [h9]
    | vis e k => rw [hm] at h9; cases e; simp [Bind.bind, Aeneas.Std.bind_vis] at h9
    | div => rw [hm] at h9; simp [Bind.bind, Aeneas.Std.bind_div] at h9
  exact ⟨{ lo := d9, hi := d9 }, { lo := d5, hi := d5 },
    by simp [h9', Bind.bind, Aeneas.Std.bind_ok], by simp [h5, Bind.bind, Aeneas.Std.bind_ok], hrel, hrel⟩

theorem DenseDotGF_push_relC {n : ℕ} (hn : n < 1000000)
    {d9 : AspisV2Pin8.aspis_core.field.decic.DenseDotGF}
    {d5 : AspisV2.aspis_core.field.decic.DenseDotGF}
    (hrel : DenseDotGFRelC n d9 d5)
    (g : AspisV2.aspis_core.field.decic.Decic) (f : AspisV2.aspis_core.field.quintic.Quintic)
    (hg : V2.Refine.CanonG g) (hf : SolmathFields.Correct.Canon5 f) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.decic.DenseDotGF.push d9 g f = Result.ok d9' ∧
      AspisV2.aspis_core.field.decic.DenseDotGF.push d5 g f = Result.ok d5' ∧
      DenseDotGFRelC (n + 1) d9' d5' := by
  unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.push
    AspisV2.aspis_core.field.decic.DenseDotGF.push
  rw [eq_crate_decic_Decic_new, eq_crate_decic_DenseDotGF_push]
  unfold SolmathFields.decic.Decic.new SolmathFields.decic.DenseDotGF.push
  obtain ⟨lo9, lo5, hlo9, hlo5, rlo⟩ := DenseDot_push_relC hn hrel.1 g.lo f hg.1 hf
  obtain ⟨hi9, hi5, hhi9, hhi5, rhi⟩ := DenseDot_push_relC hn hrel.2 g.hi f hg.2 hf
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.push at hlo9 hhi9
  rw [eq_crate_quintic_DenseDot_push] at hlo9 hhi9
  have unb : ∀ {α : Type} (r : Result α) (x : α), (r >>= fun a => Result.ok a) = Result.ok x → r = Result.ok x := by
    intro α r x h; cases r with
    | ret a => simp [Bind.bind, Aeneas.Std.bind_ok] at h; rw [h]
    | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis] at h
    | div => simp [Bind.bind, Aeneas.Std.bind_div] at h
  exact ⟨{ lo := lo9, hi := hi9 }, { lo := lo5, hi := hi5 },
    by simp [unb _ _ hlo9, unb _ _ hhi9, Bind.bind, Aeneas.Std.bind_ok],
    by simp [hlo5, hhi5, Bind.bind, Aeneas.Std.bind_ok], rlo, rhi⟩

theorem DenseDotGF_finish_eqC {n : ℕ}
    {d9 : AspisV2Pin8.aspis_core.field.decic.DenseDotGF}
    {d5 : AspisV2.aspis_core.field.decic.DenseDotGF}
    (hrel : DenseDotGFRelC n d9 d5) :
    AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish d9 =
      AspisV2.aspis_core.field.decic.DenseDotGF.finish d5 ∧
    ∃ d, AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish d9 = Result.ok d ∧
      V2.Refine.CanonG d := by
  unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish
    AspisV2.aspis_core.field.decic.DenseDotGF.finish
  rw [eq_crate_decic_DenseDotGF_finish]
  unfold SolmathFields.decic.DenseDotGF.finish
  obtain ⟨hlo, qlo, hqlo, clo⟩ := DenseDot_finish_eqC hrel.1
  obtain ⟨hhi, qhi, hqhi, chi⟩ := DenseDot_finish_eqC hrel.2
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish at hlo hqlo hhi hqhi
  rw [eq_crate_quintic_DenseDot_finish] at hlo hqlo hhi hqhi
  have unb : ∀ {α : Type} (r : Result α) (x : α), (r >>= fun a => Result.ok a) = Result.ok x → r = Result.ok x := by
    intro α r x h; cases r with
    | ret a => simp [Bind.bind, Aeneas.Std.bind_ok] at h; rw [h]
    | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis] at h
    | div => simp [Bind.bind, Aeneas.Std.bind_div] at h
  have hlo9 := unb _ _ hqlo
  have hhi9 := unb _ _ hqhi
  have hlo5 : AspisV2.aspis_core.field.quintic.DenseDot.finish d5.lo = Result.ok qlo := by
    rw [← hlo, hlo9]; simp [Bind.bind, Aeneas.Std.bind_ok]
  have hhi5 : AspisV2.aspis_core.field.quintic.DenseDot.finish d5.hi = Result.ok qhi := by
    rw [← hhi, hhi9]; simp [Bind.bind, Aeneas.Std.bind_ok]
  exact ⟨by simp [hlo9, hhi9, hlo5, hhi5, Bind.bind, Aeneas.Std.bind_ok],
    { lo := qlo, hi := qhi }, by simp [hlo9, hhi9, Bind.bind, Aeneas.Std.bind_ok], ⟨clo, chi⟩⟩

/-! ### 8. Unconditional byte & sampling equalities -/

theorem eq_vercrate_Quintic_to_le_bytes :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.to_le_bytes =
      AspisV2.aspis_core.field.quintic.Quintic.to_le_bytes := by
  funext q
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.to_le_bytes
    AspisV2.aspis_core.field.quintic.Quintic.to_le_bytes
  rw [eq_crate_quintic_Quintic_to_le_bytes]
  unfold SolmathFields.quintic.Quintic.to_le_bytes
    SolmathFields.quintic.Quintic.write_le_bytes
    AspisV2.aspis_core.field.quintic.Quintic.write_le_bytes
  rfl

theorem eq_vercrate_Decic_to_le_bytes :
    AspisV2Pin8.aspis_core.field.decic.Decic.to_le_bytes =
      AspisV2.aspis_core.field.decic.Decic.to_le_bytes := by
  funext d
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.to_le_bytes
    AspisV2.aspis_core.field.decic.Decic.to_le_bytes
  rw [eq_crate_decic_Decic_new, eq_crate_decic_Decic_to_le_bytes]
  unfold SolmathFields.decic.Decic.new SolmathFields.decic.Decic.to_le_bytes
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  have hq : SolmathFields.quintic.Quintic.to_le_bytes =
      AspisV2.aspis_core.field.quintic.Quintic.to_le_bytes := by
    have := eq_vercrate_Quintic_to_le_bytes
    funext x
    have hx := congrFun this x
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.to_le_bytes at hx
    rw [eq_crate_quintic_Quintic_to_le_bytes] at hx
    exact hx
  rw [hq]

theorem eq_vercrate_Decic_from_le_bytes :
    AspisV2Pin8.aspis_core.field.decic.Decic.from_le_bytes =
      AspisV2.aspis_core.field.decic.Decic.from_le_bytes := by
  funext b
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.from_le_bytes
  rw [eq_crate_decic_Decic_from_le_bytes]
  have hq : SolmathFields.quintic.Quintic.from_le_bytes =
      AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes := by
    funext s
    unfold SolmathFields.quintic.Quintic.from_le_bytes
      AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes
    rw [eq_crate_Quintic_from_limbs]
  have hopt1 : @SolmathFields.core.option.Option.Insts.CoreOpsTry_traitTry.branch
      AspisV2.aspis_core.field.quintic.Quintic =
      @_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch
      AspisV2.aspis_core.field.quintic.Quintic := by
    funext x; cases x <;> simp [SolmathFields.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
  have hopt2 : SolmathFields.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      SolmathFields.decic.Decic =
      fun x => match x with | none => Result.ok none | some n => nomatch n := by
    funext x; cases x with
    | none => simp [SolmathFields.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Aeneas.Std.bind_ok]
    | some n => exact nomatch n
  have hopt3 : _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      AspisV2.aspis_core.field.decic.Decic =
      fun x => match x with | none => Result.ok none | some n => nomatch n := by
    funext x; cases x with
    | none => simp [_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Aeneas.Std.bind_ok]
    | some n => exact nomatch n
  unfold SolmathFields.decic.Decic.from_le_bytes AspisV2.aspis_core.field.decic.Decic.from_le_bytes
  rw [hq, hopt1, hopt2, hopt3]
  by_cases hlen : b.len ≠ 40#usize
  · simp [hlen, Bind.bind, Aeneas.Std.bind_ok]
  · simp only [hlen, ↓reduceIte]
    have hlen40 : b.val.length = 40 := by
      have : ¬ (b.val.length ≠ 40) := by
        intro h; exact hlen (by intro he; exact h (congrArg UScalar.val he))
      omega
    obtain ⟨l, r, _, _, hl, hr⟩ := V2.Refine.halves b hlen40
    simp only [hl, hr, Bind.bind, Aeneas.Std.bind_ok]
    obtain ⟨o1, ho1, _, _⟩ := V2.Refine.f_decode l
    rw [ho1]; simp only [Bind.bind, Aeneas.Std.bind_ok]
    cases o1 with
    | none => simp [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Aeneas.Std.bind_ok]
    | some q1 =>
      simp only [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Aeneas.Std.bind_ok]
      obtain ⟨o2, ho2, _, _⟩ := V2.Refine.f_decode r
      rw [ho2]; simp only [Bind.bind, Aeneas.Std.bind_ok]
      cases o2 with
      | none => simp [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Aeneas.Std.bind_ok]
      | some q2 => simp [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          hlen40, Bind.bind, Aeneas.Std.bind_ok]

theorem eq_vercrate_ordinary_sample_f :
    AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f =
      AspisV2.aspis_core.field.quintic.ordinary_sample_f := by
  funext block
  unfold AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f
  rw [eq_crate_quintic_ordinary_sample_f]
  have hp : SolmathFields.quintic.ordinary_sample_f.M =
      AspisV2.aspis_core.field.quintic.ordinary_sample_f.M := by
    unfold SolmathFields.quintic.ordinary_sample_f.M SolmathFields.quintic.P_U64
      AspisV2.aspis_core.field.quintic.ordinary_sample_f.M; rfl
  have hbody : SolmathFields.quintic.ordinary_sample_f block =
      AspisV2.aspis_core.field.quintic.ordinary_sample_f block := by
    unfold SolmathFields.quintic.ordinary_sample_f
      AspisV2.aspis_core.field.quintic.ordinary_sample_f
    simp only [hp, SolmathFields.Correct.cn_add64, SolmathFields.Correct.cn_sub64,
      SolmathFields.Correct.cn_mul64]
  rw [hbody]
  cases AspisV2.aspis_core.field.quintic.ordinary_sample_f block with
  | ret q => simp [Bind.bind, Aeneas.Std.bind_ok]
  | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis]
  | div => simp [Bind.bind, Aeneas.Std.bind_div]

theorem eq_vercrate_gamma_sample_f :
    AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f =
      AspisV2.aspis_core.field.quintic.gamma_sample_f := by
  funext block
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f
  rw [eq_crate_quintic_gamma_sample_f]
  have hp : SolmathFields.quintic.gamma_sample_f.M =
      AspisV2.aspis_core.field.quintic.gamma_sample_f.M := by
    unfold SolmathFields.quintic.gamma_sample_f.M SolmathFields.quintic.P_U64
      AspisV2.aspis_core.field.quintic.gamma_sample_f.M; rfl
  have hl0b : SolmathFields.quintic.gamma_sample_f_loop0.body =
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0.body := by
    unfold SolmathFields.quintic.gamma_sample_f_loop0.body
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0.body
    simp only [hp, SolmathFields.Correct.cn_add64, SolmathFields.Correct.cn_sub64,
      SolmathFields.Correct.cn_mul64, SolmathFields.Correct.cn_add_usize]
  have hl0 : SolmathFields.quintic.gamma_sample_f_loop0 =
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0 := by
    unfold SolmathFields.quintic.gamma_sample_f_loop0
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0
    rw [hl0b]
  have hl1b : SolmathFields.quintic.gamma_sample_f_loop1.body =
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1.body := by
    unfold SolmathFields.quintic.gamma_sample_f_loop1.body
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1.body
    simp only [hp, SolmathFields.Correct.cn_add64, SolmathFields.Correct.cn_sub64,
      SolmathFields.Correct.cn_mul64, SolmathFields.Correct.cn_add_usize]
  have hl1 : SolmathFields.quintic.gamma_sample_f_loop1 =
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1 := by
    unfold SolmathFields.quintic.gamma_sample_f_loop1
      AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1
    rw [hl1b]
  have hbody : SolmathFields.quintic.gamma_sample_f block =
      AspisV2.aspis_core.field.quintic.gamma_sample_f block := by
    unfold SolmathFields.quintic.gamma_sample_f
      AspisV2.aspis_core.field.quintic.gamma_sample_f
    simp only [hp, hl0, hl1, SolmathFields.Correct.cn_add64, SolmathFields.Correct.cn_sub64,
      SolmathFields.Correct.cn_mul64, SolmathFields.Correct.cn_add_usize]
  rw [hbody]
  cases AspisV2.aspis_core.field.quintic.gamma_sample_f block with
  | ret q => simp [Bind.bind, Aeneas.Std.bind_ok]
  | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis]
  | div => simp [Bind.bind, Aeneas.Std.bind_div]

theorem eq_vercrate_ordinary_sample_g :
    AspisV2Pin8.aspis_core.field.decic.ordinary_sample_g =
      AspisV2.aspis_core.field.decic.ordinary_sample_g := by
  funext b0 b1
  unfold AspisV2Pin8.aspis_core.field.decic.ordinary_sample_g
    AspisV2.aspis_core.field.decic.ordinary_sample_g
  rw [eq_crate_decic_ordinary_sample_g]
  unfold SolmathFields.decic.ordinary_sample_g
  obtain ⟨q0, hq0, _, _⟩ := SolmathFields.Correct.ordinary_sample_f_correct b0
  obtain ⟨q1, hq1, _, _⟩ := SolmathFields.Correct.ordinary_sample_f_correct b1
  have h0 : AspisV2.aspis_core.field.quintic.ordinary_sample_f b0 = Result.ok q0 := by
    have := congrFun eq_vercrate_ordinary_sample_f b0
    unfold AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f at this
    rw [eq_crate_quintic_ordinary_sample_f, hq0, Aeneas.Std.bind_ok] at this
    exact this.symm
  have h1 : AspisV2.aspis_core.field.quintic.ordinary_sample_f b1 = Result.ok q1 := by
    have := congrFun eq_vercrate_ordinary_sample_f b1
    unfold AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f at this
    rw [eq_crate_quintic_ordinary_sample_f, hq1, Aeneas.Std.bind_ok] at this
    exact this.symm
  simp only [hq0, hq1, h0, h1, Bind.bind, Aeneas.Std.bind_ok]

theorem eq_vercrate_gamma_sample_g :
    AspisV2Pin8.aspis_core.field.decic.gamma_sample_g =
      AspisV2.aspis_core.field.decic.gamma_sample_g := by
  funext b0 b1
  unfold AspisV2Pin8.aspis_core.field.decic.gamma_sample_g
    AspisV2.aspis_core.field.decic.gamma_sample_g
  rw [eq_crate_decic_gamma_sample_g]
  unfold SolmathFields.decic.gamma_sample_g
  obtain ⟨q0, hq0, _, _, _⟩ := SolmathFields.Correct.gamma_sample_f_correct b0
  obtain ⟨q1, hq1, _, _⟩ := SolmathFields.Correct.ordinary_sample_f_correct b1
  have h0 : AspisV2.aspis_core.field.quintic.gamma_sample_f b0 = Result.ok q0 := by
    have := congrFun eq_vercrate_gamma_sample_f b0
    unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f at this
    rw [eq_crate_quintic_gamma_sample_f, hq0, Aeneas.Std.bind_ok] at this
    exact this.symm
  have h1 : AspisV2.aspis_core.field.quintic.ordinary_sample_f b1 = Result.ok q1 := by
    have := congrFun eq_vercrate_ordinary_sample_f b1
    unfold AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f at this
    rw [eq_crate_quintic_ordinary_sample_f, hq1, Aeneas.Std.bind_ok] at this
    exact this.symm
  simp only [hq0, hq1, h0, h1, Bind.bind, Aeneas.Std.bind_ok]

end

end V2.NKRefine.CrateFieldBridge
