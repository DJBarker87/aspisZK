import TerminalMatch42a
import FieldInstance54a
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- Canonical emitted representative, in c0.a,c0.b,c1.a,c1.b order. -/
def baseWord42 (x : M31Exact) : aspis_core.field.M31 :=
  UScalar.ofNatCore x.val (by
    have h := ZMod.val_lt x
    change x.val < 2^32
    change x.val < 2147483647 at h
    omega)

theorem baseWord42_val (x : M31Exact) : (baseWord42 x).val = x.val := rfl

theorem abs_baseWord42 (x : M31Exact) : absM31 (baseWord42 x) = x := by
  change (x.val : M31Exact) = x
  exact ZMod.natCast_zmod_val x

def emittedRep42 (x : QM31Exact) : aspis_core.field.QM31 :=
  ⟨⟨baseWord42 x.re.re, baseWord42 x.re.im⟩, ⟨baseWord42 x.im.re, baseWord42 x.im.im⟩⟩

theorem abs_emittedRep42 (x : QM31Exact) : absQM31 (emittedRep42 x) = x := by
  cases x with
  | mk x y =>
    cases x
    cases y
    simp only [emittedRep42, absQM31, absCM31, abs_baseWord42]

/-- The literal composition field has the same carrier and operations as
QM31Exact. This uses the field instance read at the composition pin. -/
def fieldInstanceExact42 : FieldInstance54.QM31 ≃+* QM31Exact := RingEquiv.refl _

def terminalTransport42 (base : Subfield QM31Exact) (embedding : Embedding39 QM31Exact base) :
    TerminalTransport40 QM31Exact base embedding where
  exact := RingEquiv.refl _
  lambdaRep := emittedRep42
  lambda_correct := abs_emittedRep42
  base_correct := fun w hw => embedding.value w hw

#print axioms abs_emittedRep42
#print axioms fieldInstanceExact42
#print axioms terminalTransport42
end I3
