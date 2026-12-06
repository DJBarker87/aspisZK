import I3AssembledDegree
import I3PublicDigestCompleteModel
import I3GuardedReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

abbrev pointHighPolynomial (point : Nat → Polynomial QM31Exact) := selectorTree point 6
abbrev pointLowPolynomial (point : Nat → Polynomial QM31Exact) := selectorTree (fun j => point (6+j)) 4

def selectedOpeningPolynomial (claims : Nat → Polynomial QM31Exact) (w : Nat) :=
  guardedPolynomial (fun j => claims (w*28+j)) 16

def copyVariantModel : aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant → CopyVariant
  | .PrivateTransfer => .PrivateTransfer
  | .Withdrawal => .Withdrawal

theorem copy_variant_readback (v : aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant)
    (out : CopyVariant) (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant v=ok out) :
    out=copyVariantModel v := by
  cases v <;> exact (Result.ok_injective success).symm

def completeCompositionPolynomial (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta : QM31Exact)
    (claims point : Nat → Polynomial QM31Exact) :=
  assembledCompositionPolynomial sp lambda chi theta sp.transition.live_snapshot.next_pair_index (copyVariantModel sp.variant)
    (pointHighPolynomial point) (pointLowPolynomial point)
    (selectedOpeningPolynomial claims 0) (selectedOpeningPolynomial claims 1) (selectedOpeningPolynomial claims 2)
    (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) (selectedOpeningPolynomial claims 0))
    (claims 26)

#print axioms copy_variant_readback
end I3
