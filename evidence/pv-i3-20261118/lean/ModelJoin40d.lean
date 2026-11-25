import ModelJoin40c
noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.SpecAttemptPivot PTOP.ComposeArithmetic22P PTOP.TypedSpecPivot
open PTOP.SpecAttempt (Public)

/-- The per-issued-challenge shape, with arbitrary source maps; this is
a definition of the goal, not a theorem asserting it. -/
def DegreeJoinGoal40 {E A B T : Type} [Field E] [AddCommGroup A] [AddCommGroup B]
    (pivot : Fin 10 → Bool) (base : Subfield QM31Exact)
    (aSource : A →+ Columns QM31Exact 10) (bSource : B →+ Columns QM31Exact 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : T → Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic) : Prop :=
    ∀ c, specPassT pivot base aSource bSource (issued c) bTyped →
      terminalDegree (terminal40 tr sp) (issued c)

/- In probe d005, after introducing c, pass and columns, Lean reported:
⊢ Degree27 10 (issued c).alpha
    (oracle (issued c).w (PTOP.LateRowsPivot.extraCoefficients (issued c).order (issued c).first) (issued c).shift
      (terminal40 tr sp) (issued c).challenge (issued c).eta columns)
-/
#check PTOP.ComposeInstance42P.issued42
#check DegreeJoinGoal40
#check PTOP.TypedSpecPivot.specPassT
#check PTOP.SpecAttemptPivot.terminalDegree
end I3
