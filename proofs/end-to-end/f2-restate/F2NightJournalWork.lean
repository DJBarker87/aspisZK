import F2CountCampaign

/-! Units exposed by the campaign journal. A callback dispatch and its
oracle reads are distinct units. Callback instructions are outside this meter. -/
set_option autoImplicit false
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2

variable {Public Request Publication Q A Ctx : Type}

inductive JournalOp where
  | checkCall | publicAnswer | startSampler | startCode | patchAttempt
  | resumeCall | prepareSubmission | verifySubmission | resumeSubmit
  | read (origin : Origin)
  deriving DecidableEq

abbrev JournalEntry (Public Request Publication Q A Ctx : Type) :=
  Entry Public Request Publication Q A Ctx ⊕ Aux Q A

def entryOps : JournalEntry Public Request Publication Q A Ctx → List JournalOp
  | .inl (.read origin _ _) => [.read origin]
  | .inl (.event (.checked _ _ true)) => [.checkCall, .publicAnswer]
  | .inl (.event (.checked _ _ false)) => [.checkCall]
  | .inl (.event (.samplerStarts _)) => [.startSampler]
  | .inl (.event (.codeStarts _)) => [.startCode]
  | .inl (.event (.replyReturned _ _ _)) => [.resumeCall]
  | .inl (.event (.submitted _ _ _)) => [.prepareSubmission, .verifySubmission, .resumeSubmit]
  | .inr (.patch _ _ _ _) => [.patchAttempt]
  | _ => []

def journalUnits (op : JournalOp) (log : List (JournalEntry Public Request Publication Q A Ctx)) : Nat :=
  (log.flatMap entryOps).count op

theorem journalUnits_append (op : JournalOp)
    (x y : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits op (x ++ y) = journalUnits op x + journalUnits op y := by
  simp only [journalUnits, List.flatMap_append, List.count_append]

/-- Independent evaluation of the number of visited Ask nodes in an external
program. External programs can read installed patches but cannot install any. -/
def programReads {R : Type} (answer : Q → A) : Program Q A R → Nat
  | .done _ => 0
  | .ask q next => 1 + programReads answer (next (answer q))

section External
variable {Secrets Witness Store SimStore Seed Sample SimSample R : Type} [DecidableEq Q]
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem external_journalUnits (origin : Origin) (code : Program Q A R)
    (H : Q → A) (s : OracleState Q A) (st : Store) (ss : SimStore) (op : JournalOp) :
    journalUnits op ((embed (external P origin code st ss)).runFrom H s).journal =
      if op = .read origin then programReads (effective s.patches H) code else 0 := by
  induction code generalizing s st ss with
  | done =>
    simp only [external, embed, PTrace.runFrom, journalUnits, List.flatMap_nil, List.count_nil,
      programReads, ite_self]
  | ask q k ih =>
    simp only [external, embed, AspisRR.RealSimSplit.runFrom_read_eq, programReads]
    rw [show ∀ (e : JournalEntry Public Request Publication Q A Ctx) es,
      journalUnits op (e :: es) = journalUnits op [e] + journalUnits op es from
        fun e es => journalUnits_append op [e] es]
    rw [journalUnits_append, ih]
    have hhit : journalUnits op
        (AspisRR.RealSimSplit.hitList (Public := Public) (Request := Request)
          (Publication := Publication) (Ctx := Ctx) s.patches origin q) = 0 := by
      unfold AspisRR.RealSimSplit.hitList
      split <;> rfl
    rw [hhit]
    by_cases h : op = .read origin
    · subst op
      simp [journalUnits, entryOps]
    · simp [journalUnits, entryOps, h, Ne.symm h]

end External

#print axioms journalUnits_append
#print axioms external_journalUnits
end AspisE2E.F2Night
