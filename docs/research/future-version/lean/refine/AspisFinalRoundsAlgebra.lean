import AspisFinalSumcheckModel

/-! Algebraic interpretation of the emitted arithmetic order. No transcript,
parser, or arithmetic execution refinement is asserted here. -/
namespace AspisRefine
open AspisFuture.StageD

variable {K E : Type} [Field K] [Field E]

def finalRoundsHorner (e : K →+* E) : List (K × E × E) → E → E
  | [], cl => cl
  | (r,c0,c2) :: rs, cl =>
      finalRoundsHorner e rs (c0+((cl-c0-c0-c2)+c2*e r)*e r)

theorem final_round_horner_next (e : K →+* E) (cl c0 c2 : E) (r : K) :
    c0+((cl-c0-c0-c2)+c2*e r)*e r = nextClaim e cl (r,c0,c2) := by
  exact (proverPoly_eval cl c0 c2 (e r)).symm

theorem final_rounds_horner_claim (e : K →+* E) (rounds : List (K × E × E)) (cl : E) :
    finalRoundsHorner e rounds cl = finalClaim e rounds cl := by
  induction rounds generalizing cl with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,c0,c2⟩
    simpa only [finalRoundsHorner,finalClaim,final_round_horner_next] using
      ih (c0+((cl-c0-c0-c2)+c2*e r)*e r)

#print axioms final_round_horner_next
#print axioms final_rounds_horner_claim
end AspisRefine
