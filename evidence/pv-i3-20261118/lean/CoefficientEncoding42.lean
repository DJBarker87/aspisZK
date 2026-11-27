import ChallengeEncoding42
import RowEquivalence42
import OracleMatch41d
import I3ResultValue
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- The actual emitted coefficient constructor on a canonical D row array.
No totality is postulated; successful returns are identified below. -/
def coefficientRows42 (column : Column QM31Exact 10) : Array aspis_core.field.QM31 1024#usize :=
  emittedArray42 (fun r : Fin 1024 => column (rowBits42 r)) 1024#usize rfl

def emittedCoefficients42 (variant : transport.Variant) (column : Column QM31Exact 10) :
    Array aspis_core.field.QM31 1024#usize :=
  successfulValue (transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant (coefficientRows42 column))

/-- ADDED one public-record statement for order/first, to the linking lane.
This is exactly 56 coefficient-value equations on arbitrary D columns,
through the emitted Variant::coefficients constructor, with physical rows
MSB first. It contains no terminal, oracle or degree assertion. -/
def PublicCoefficients42
    (dc : Column QM31Exact 10 →ₗ[QM31Exact] PTOP.ProtocolRecords.Vec QM31Exact 56)
    (variant : transport.Variant) : Prop :=
  ∀ column (i : Fin 56), absQM31 (emittedCoefficients42 variant column).val[i.val]! = dc column i

theorem coefficients42_of_record
    (dc : Column QM31Exact 10 →ₗ[QM31Exact] PTOP.ProtocolRecords.Vec QM31Exact 56)
    (variant : transport.Variant) (added_coefficients : PublicCoefficients42 dc variant)
    (column : Column QM31Exact 10) : ExtraCoefficients41 dc column (emittedCoefficients42 variant column) :=
  added_coefficients column

theorem emittedCoefficients42_of_ok (variant : transport.Variant) (column : Column QM31Exact 10)
    (out : Array aspis_core.field.QM31 1024#usize)
    (h : transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant (coefficientRows42 column) = Result.ok out) :
    emittedCoefficients42 variant column = out :=
  successfulValue_eq _ _ h

#print axioms coefficients42_of_record
#print axioms emittedCoefficients42_of_ok
end I3
