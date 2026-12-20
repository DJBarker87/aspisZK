import M31WideExactPacking

/-! The value path for the retained eight-limb pack, with charges for
the leaf reads, residue conversions and the three levels of constructors. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1.RetainedExactLimbCodec
open M31AcceptFiber M31RetryOutputFiber

structure WidePackWork where
  limbReads : Nat
  residueConversions : Nat
  cm31Assemblies : Nat
  qm31Assemblies : Nat
  wideAssemblies : Nat
  deriving DecidableEq

def WidePackWork.add (a b : WidePackWork) : WidePackWork :=
  ⟨a.limbReads + b.limbReads, a.residueConversions + b.residueConversions,
    a.cm31Assemblies + b.cm31Assemblies, a.qm31Assemblies + b.qm31Assemblies,
    a.wideAssemblies + b.wideAssemblies⟩

/-- Charges for the value schedule of a number of successful wide packs. -/
def WidePackWork.ofPacks (n : Nat) : WidePackWork :=
  ⟨8 * n, 8 * n, 4 * n, 2 * n, n⟩

theorem WidePackWork.ofPacks_add (m n : Nat) :
    WidePackWork.ofPacks (m + n) = (WidePackWork.ofPacks m).add (WidePackWork.ofPacks n) := by
  simp only [WidePackWork.ofPacks, WidePackWork.add, Nat.mul_add]

private def packResidue (xs : OutputQM31Limbs) (i : Fin 4) : M31Exact × WidePackWork :=
  (m31ResidueEquiv (xs i), ⟨1, 1, 0, 0, 0⟩)

private def packCM31 (a b : M31Exact × WidePackWork) : CM31Exact × WidePackWork :=
  (⟨a.1, b.1⟩, (a.2.add b.2).add ⟨0, 0, 1, 0, 0⟩)

def meteredQM31Pack (xs : OutputQM31Limbs) : QM31Exact × WidePackWork :=
  let real := packCM31 (packResidue xs 0) (packResidue xs 1)
  let imag := packCM31 (packResidue xs 2) (packResidue xs 3)
  (⟨real.1, imag.1⟩, (real.2.add imag.2).add ⟨0, 0, 0, 1, 0⟩)

theorem meteredQM31Pack_spec (xs : OutputQM31Limbs) :
    meteredQM31Pack xs = (limbsToQM31Exact xs, ⟨4, 4, 2, 1, 0⟩) := rfl

private theorem wideAssembly_eq (a b : QM31Exact) :
    (⟨a, b⟩ : WideExact) = (QuadraticAlgebra.equivProd wideU 0).symm (a, b) := rfl

def meteredTowerPack (ys : EightValues) : WideExactOutput × WidePackWork :=
  let limbs := outputLimbsEquiv ys
  let real := meteredQM31Pack limbs.1
  let imag := meteredQM31Pack limbs.2
  (⟨real.1, imag.1⟩, (real.2.add imag.2).add ⟨0, 0, 0, 0, 1⟩)

theorem meteredTowerPack_spec (ys : EightValues) :
    meteredTowerPack ys = (outputToWideExact ys, WidePackWork.ofPacks 1) := by
  simp only [meteredTowerPack, meteredQM31Pack_spec, outputToWideExact_apply]
  exact Prod.ext (wideAssembly_eq _ _) rfl

#print axioms WidePackWork.ofPacks_add
#print axioms meteredQM31Pack_spec
#print axioms meteredTowerPack_spec

end AspisE2E.F2Night
