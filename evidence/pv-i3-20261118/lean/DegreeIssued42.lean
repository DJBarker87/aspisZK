import DegreeJoin42
noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.SpecAttemptPivot PTOP.ComposeArithmetic22P PTOP.TypedSpecPivot
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] Degree27

theorem terminalDegree_join42 {E : Type} [Field E] (base : Subfield QM31Exact)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (added_encoding42 : OracleEncoding42 base tr sp pub) : terminalDegree (terminal40 tr sp) pub := by
  intro columns
  exact degree_join42 base tr sp pub added_encoding42 columns

theorem degree_join_issued42 {E A B T : Type} [Field E] [AddCommGroup A] [AddCommGroup B]
    (pivot : Fin 10 → Bool) (base : Subfield QM31Exact)
    (aSource : A →+ Columns QM31Exact 10) (bSource : B →+ Columns QM31Exact 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : T → Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    {embedding : Embedding39 QM31Exact base}
    (tr : TerminalTransport40 QM31Exact base embedding) (sp : DigestPublic)
    (added_record_encoding42 : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped →
      Nonempty (OracleEncoding42 base tr sp (issued c))) :
    DegreeJoinGoal40 pivot base aSource bSource bTyped issued tr sp := by
  intro c hp
  obtain ⟨e⟩ := added_record_encoding42 c hp
  exact terminalDegree_join42 base tr sp (issued c) e

#print axioms terminalDegree_join42
#print axioms degree_join_issued42
end I3
