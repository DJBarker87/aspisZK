import F2NightJournalWork

/-! The call and submit equations charge the visited branches of compileJ,
including refusal and the resumed continuation. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisWX
open AspisE2E.F2Count AspisE2E.F2Reduction

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable {R S : Type}

theorem tree_eval_push (O : Ctx × Request → Option Public) (F : Point → AspisE2E.WitnessHardnessN1.Key)
    (p : Tree Ctx Request Public R) (f : R → S) :
    (push p f).eval O F = (f (p.eval O F).1, (p.eval O F).2) := by
  induction p with
  | done => rfl
  | pub q k ih => simp only [push, Inter.eval, ih]
  | kdf q k ih => exact ih (F q)

private theorem units_cons (op : JournalOp) (e : JournalEntry Public Request Publication Q A Ctx)
    (es : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits op (e :: es) = (entryOps e).count op + journalUnits op es := by
  simp only [journalUnits, List.flatMap_cons, List.count_append]

private theorem count_op_cons (op tag : JournalOp) (tags : List JournalOp) :
    (tag :: tags).count op = (if op = tag then 1 else 0) + tags.count op := by
  by_cases h : op = tag
  · subst op
    simp [List.count_cons, Nat.add_comm]
  · simp [List.count_cons, h, Ne.symm h]

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (v : WView Q A Seed) (x0 : Public)
variable (O : Ctx × Request → Option Public) (F : Point → AspisE2E.WitnessHardnessN1.Key)
variable (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A)

theorem call_units_allowed (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Explicit Public Witness Request Publication Q A Ctx)
    (h : RP.base.allowed c r) (op : JournalOp) :
    let x := (O (c, r)).getD x0
    let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
    let z := (compileJ RP E v x0 (next (if deliver then some t.result.1 else none))
      c st t.result.2 (i+1) j o t.final).eval O F
    journalUnits op ((compileJ RP E v x0 (.call r deliver next) c st ss i j o s).eval O F).1.journal =
      (if op = .checkCall then 1 else 0) + (if op = .publicAnswer then 1 else 0) +
        journalUnits op t.journal + (if op = .resumeCall then 1 else 0) + journalUnits op z.1.journal := by
  have guard := @decide_eq_true _ (RP.base.allowedDecidable c r) h
  simp only [compileJ, guard, ite_true, Inter.eval, tree_eval_push,
    units_cons, journalUnits_append, entryOps, count_op_cons, List.count_nil, Nat.zero_add]
  omega

theorem call_units_denied (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Explicit Public Witness Request Publication Q A Ctx)
    (h : ¬ RP.base.allowed c r) (op : JournalOp) :
    let z := (compileJ RP E v x0 (next (if deliver then some none else none))
      c st ss (i+1) j o s).eval O F
    journalUnits op ((compileJ RP E v x0 (.call r deliver next) c st ss i j o s).eval O F).1.journal =
      (if op = .checkCall then 1 else 0) + (if op = .resumeCall then 1 else 0) +
        journalUnits op z.1.journal := by
  have guard := @decide_eq_false _ (RP.base.allowedDecidable c r) h
  simp only [compileJ, guard, Bool.false_eq_true, ite_false, tree_eval_push,
    units_cons, entryOps, List.count_nil, count_op_cons, Nat.zero_add, Nat.add_zero]
  omega

theorem submit_units (code : Program Q A Publication)
    (next : Bool → Explicit Public Witness Request Publication Q A Ctx)
    (op : JournalOp) :
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1)
      t.result.2.1 t.result.2.2)).runFrom v.oracle t.final
    let z := (compileJ RP E v x0 (next u.result.1) c u.result.2.1 u.result.2.2
      i (j+1) o u.final).eval O F
    journalUnits op ((compileJ RP E v x0 (.submit code next) c st ss i j o s).eval O F).1.journal =
      (if op = .read .requester then programReads (effective s.patches v.oracle) code else 0) +
        (if op = .read (.verifier j) then
          programReads (effective t.final.patches v.oracle) (E.verify t.result.1) else 0) +
        (if op = .prepareSubmission then 1 else 0) +
        (if op = .verifySubmission then 1 else 0) +
        (if op = .resumeSubmit then 1 else 0) + journalUnits op z.1.journal := by
  simp only [compileJ, tree_eval_push, journalUnits_append, external_journalUnits, units_cons,
    entryOps, count_op_cons, List.count_nil, Nat.add_zero]
  omega

#print axioms tree_eval_push
#print axioms call_units_allowed
#print axioms call_units_denied
#print axioms submit_units
end AspisE2E.F2Night
