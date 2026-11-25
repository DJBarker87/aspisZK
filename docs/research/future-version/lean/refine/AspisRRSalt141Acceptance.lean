import AspisRRSalt138Acc

set_option autoImplicit false
namespace AspisRR.RoundSalt141

/-- An early private mask failure precedes the transcript-dependent checks. -/
inductive Verdict where
  | rejected | accepted | terminal
  deriving DecidableEq

/-- The private result and the public/scanner observation are separate inputs.
    An early terminal error does not trigger another attempt. -/
def attemptVerdict {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p : Private) (q : Public) : Verdict :=
  match early p with
  | none => .terminal
  | some false => .rejected
  | some true => if check p q then .accepted else .rejected

theorem early_terminal {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p : Private) (q : Public)
    (h : early p = none) : attemptVerdict early check p q = .terminal := by
  simp [attemptVerdict, h]

theorem early_rejected {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p : Private) (q : Public)
    (h : early p = some false) : attemptVerdict early check p q = .rejected := by
  simp [attemptVerdict, h]

/-- Equality of the actual early outcome and late check is sufficient for
    verdict transport; no independence of salt-derived oracle values is assumed. -/
theorem verdict_transport {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p p' : Private) (q q' : Public)
    (he : early p = early p') (hc : check p q = check p' q') :
    attemptVerdict early check p q = attemptVerdict early check p' q' := by
  simp only [attemptVerdict, he, hc]

#print axioms early_terminal
#print axioms early_rejected
#print axioms verdict_transport
end AspisRR.RoundSalt141
