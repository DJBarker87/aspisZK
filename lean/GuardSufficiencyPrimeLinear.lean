import GuardSufficiencyGDOwnZero
import GuardSufficiencySourceCompensation
import Mathlib.Data.ZMod.Basic

/-! At the prime base field, additive source maps are automatically linear.
This constructs S from the actual sL, rather than assuming AddedSource. -/
noncomputable section
namespace PTOP.GuardSufficiencyPrimeLinear
variable {p : ℕ} [Fact p.Prime]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  [Module (ZMod p) A] [Module (ZMod p) B]

def additiveLinear (L : A →+ B) : A →ₗ[ZMod p] B where
  toFun := L
  map_add' := L.map_add
  map_smul' a x := by
    have ha : (a.val : ZMod p)=a := ZMod.natCast_zmod_val a
    rw [← ha]
    simp only [RingHom.id_apply,Nat.cast_smul_eq_nsmul,map_nsmul]

variable {K E Ch : Type} [Field K] [Field E]
  [Algebra (ZMod p) K] [Algebra (ZMod p) E]

/-- Literal S, for any actual source carrier with the base scalar action. -/
def sourceLinear (pivot : Fin 10 → Bool)
    (aSource : A →+ PTOP.EarlyRows.Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) :
    A →ₗ[ZMod p] PTOP.LateRowsPivot.Full K E 10 64 22 :=
  additiveLinear (PTOP.SpecAttemptPivot.sL pivot aSource c)

theorem sourceLinear_apply (pivot : Fin 10 → Bool)
    (aSource : A →+ PTOP.EarlyRows.Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) :
    sourceLinear (p:=p) pivot aSource c a=PTOP.SpecAttemptPivot.sL pivot aSource c a := rfl

#print axioms additiveLinear
#print axioms sourceLinear_apply
end PTOP.GuardSufficiencyPrimeLinear
