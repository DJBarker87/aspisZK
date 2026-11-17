import AspisPinnedTerminalArguments
/-! Named symbolic parts of the unchanged masked terminal. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower

def terminalPublic := SpendDataMap.mapPublic ExactBaseProjection.embed AspisRefine.Pinned.pinnedDecodedPublic
def terminalAlpha : Fin 10 → WideExact := fun j => TerminalChallenges ⟨15+j.val,by omega⟩
def terminalZc : Fin 10 → WideExact := R0P.SemSource.preZc (fun j => TerminalChallenges ⟨j.val,by omega⟩)
def terminalOpenings : R0P.Openings WideExact :=
  ⟨fun c => PinnedY 0 (Fin.castLE (by omega) c),
   fun c => PinnedY 1 (Fin.castLE (by omega) c),
   fun c => PinnedY 2 (Fin.castLE (by omega) c)⟩
def terminalSelector := R0P.SemSource.selAt terminalAlpha
def terminalLane (k : Fin 29) : WideExact := R0P.SemSource.laneAt terminalPublic
  (TerminalChallenges 0) (TerminalChallenges 1) ConcretePackBasis.basis
  terminalOpenings (PinnedY 0 26) terminalSelector k
def terminalMask : WideExact := R0P.Mask.maskClaimsR0 ConcretePackBasis.basis
  (PinnedY 0) (PinnedY 3) terminalAlpha

attribute [local irreducible] TerminalChallenges PinnedY word

theorem terminal_parts : terminalArithmetic = terminalMask + TerminalChallenges 14 *
    (R0P.SemSource.eqValue terminalZc terminalAlpha *
      (∑ k : Fin 29, TerminalChallenges 2 ^ k.val * terminalLane k) +
      TerminalChallenges 13 * PinnedY 0 26 +
      TerminalChallenges 13 * TerminalChallenges 13 *
        ((1 - R0P.SemSource.activeAt terminalAlpha) * PinnedY 0 26)) := by
  unfold terminalArithmetic R0P.Mask.terminalZ R0P.SemSource.terminalValue
  unfold terminalMask terminalLane terminalPublic terminalAlpha terminalZc terminalOpenings terminalSelector
  rfl
#print axioms terminal_parts
end AspisRefine.PinnedArithmetic
