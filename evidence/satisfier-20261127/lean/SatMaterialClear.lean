import SatMaterialDecision

noncomputable section
namespace PTOP.Satisfier.NativePole
open I3 PTOP.Satisfier PTOP.Satisfier.Payment
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
set_option autoImplicit false
set_option maxHeartbeats 500000
attribute [local irreducible] pre

/-- This exact row44 pole is excluded by the proposed clearance restriction.
No law about an opaque standard-library function is needed here. -/
theorem pole_not_clear :
    ¬ helperClear23 pre 0 .privateTransfer 0 ((1124073481 : Nat) : F) := by
  intro h
  have hb := PTOP.TraceReadGeometryP.row_physical (44 : Fin 1024)
  have ha : R0P.CopyActiveRow (44 : Fin 1024) := by
    change (6145 : Nat).testBit 12 = true
    decide
  have hc := h (PTOP.TraceModelP.physicalRow 44) (by rw [hb]; exact ha)
  dsimp only at hc
  rw [hb,Pole.accumulated_zero,Pole.tagRow44] at hc
  exact hc.1 0 one_ne_zero rfl

theorem pole_material_not_clear (t : F) :
    ¬ helperClear23 pre 0 .privateTransfer
      (rep (poleColumns t).2.lambda) (rep (poleColumns t).2.chi) := by
  have hl := congrArg SemanticChallenges22.lambda (pole_challenges t)
  have hc := congrArg SemanticChallenges22.chi (pole_challenges t)
  change rep (poleColumns t).2.lambda = 0 at hl
  change rep (poleColumns t).2.chi = ((1124073481 : Nat) : F) at hc
  rw [hl,hc]
  exact pole_not_clear

#print axioms pole_not_clear
#print axioms pole_material_not_clear
end PTOP.Satisfier.NativePole
end
