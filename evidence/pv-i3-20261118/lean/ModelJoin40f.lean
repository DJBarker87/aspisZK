import ModelJoin40d
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.TypedSpecPivot PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)

/-- The specific unproved oracle-transport proposition on the QM31Exact
specialization. Its existential encoder and coefficient map must work for
ALL model columns in TerminalIsEmitted39; this is not an adopted row. -/
def ModelOracleMatch40 {E A B T : Type} [Field E] [AddCommGroup A] [AddCommGroup B]
    (pivot : Fin 10 → Bool) (base : Subfield QM31Exact)
    (aSource : A →+ Columns QM31Exact 10) (bSource : B →+ Columns QM31Exact 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : T → Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic) : Prop :=
  ∀ c, specPassT pivot base aSource bSource (issued c) bTyped →
    ∃ (challenge : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
      (coefficients : Columns QM31Exact 10 → Array aspis_core.field.QM31 1024#usize)
      (encode : Columns QM31Exact 10 → QColumns),
      TerminalIsEmitted39 (issued c) (terminal40 tr sp) sp challenge eta coefficients encode

#check ModelOracleMatch40
end I3
