import CompilerRowValueOpen23
import I3ValuePackedModel

/-! NOT an owner row: an open proof obligation about the prover's own trace (writer-bit attachment).
The 31 partial-range summands of the packed value lane vanish at every Boolean row.  This needs
column agreement at the 30 newly used cells (rows 1014, 1015, 1018), booleanity of the written
bits, their reconstruction and partial < 2^30.  Stated ONCE here; every theorem that takes it is
conditional on it. -/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def PartialBlockZeroS7 (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) : Prop :=
  ∀ j, j < 31 → (valueConservationSelector (pointHighPolynomial point) (pointLowPolynomial point) *
    partialRangePolynomial z succ xor j).eval x = 0

end I3
end
