import AspisPinnedArithmeticCertificates
import AspisR33Decision

/-! Symbolic certificate interface for one final-sumcheck update. Concrete
arithmetic consumers supply bounded cells; no recurrence is normalized. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisFuture.StageD

/-- Each premise concerns a single field operation. -/
theorem next_claim_cells {K E : Type} [Field K] [Field E]
    (iota : K →+* E) (r : K) (cl c0 c2 a b c d z : E)
    (h0 : cl - c0 = a) (h1 : a - c0 = b) (h2 : b - c2 = c)
    (h3 : c + iota r * c2 = d) (h4 : c0 + iota r * d = z) :
    nextClaim iota cl (r,c0,c2) = z := by
  rw [nextClaim,proverPoly_eval]
  change c0 + ((cl-c0-c0-c2)+c2*iota r)*iota r = z
  rw [h0,h1,h2,mul_comm c2 (iota r),h3,mul_comm d (iota r),h4]

/-- Fold a checked head without exposing the remaining recurrence. -/
theorem final_claim_cons {K E : Type} [Field K] [Field E]
    (iota : K →+* E) (x : K × E × E) (xs : List (K × E × E)) (a b z : E)
    (head : nextClaim iota a x = b) (tail : finalClaim iota xs b = z) :
    finalClaim iota (x::xs) a = z := by rw [finalClaim,head,tail]

#print axioms next_claim_cells
#print axioms final_claim_cons
end AspisRefine.PinnedArithmetic
