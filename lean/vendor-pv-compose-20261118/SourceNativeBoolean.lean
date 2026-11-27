import SourceMultilinearFold

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
noncomputable section
local instance : DecidableEq K := Classical.decEq _

/-- Source equality tests all four native limbs, without a field-decoder premise. -/
theorem qm31_native_eq (a b : K) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b = ok (decide (a = b)) := by
  rcases a with ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩
  rcases b with ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩
  simp only [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,bind_ok]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;>
    by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp_all

def NativeBoolean (q : K) : Prop :=
  q = aspis_core.field.QM31.ZERO ∨ q = aspis_core.field.QM31.ONE

#print axioms qm31_native_eq
end
end PVSim.SourceGuard
