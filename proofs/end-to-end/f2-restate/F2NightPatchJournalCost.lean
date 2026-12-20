import F2NightPatchCompare
import F2NightReadOrigins

/-! Recover the installer comparison count from the chronological journal.
The reconstructed state follows reads, allowed patches, and refusals
exactly as the trace runs. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit (runFrom_read_eq hitList)
open AspisRR.RealCoupling (readsFrom_cons_event readsFrom_cons_read)

variable {Public Request Publication Q A Ctx : Type} [DecidableEq Q]

def patchJournalMeter : List (JournalEntry Public Request Publication Q A Ctx) →
    OracleState Q A → OracleState Q A × Nat
  | [], s => (s, 0)
  | .inl (.read o q _) :: rest, s => patchJournalMeter rest { s with reads := (q, o) :: s.reads }
  | .inl (.event _) :: rest, s => patchJournalMeter rest s
  | .inr (.patchedRead _ _ _) :: rest, s => patchJournalMeter rest s
  | .inr (.patch owner q a _) :: rest, s =>
    let tail := patchJournalMeter rest (install owner [(q, a)] s).1
    (tail.1, (classifyMetered s q).2 + tail.2)

theorem patchJournalMeter_append (l r : List (JournalEntry Public Request Publication Q A Ctx))
    (s : OracleState Q A) :
    patchJournalMeter (l ++ r) s =
      let left := patchJournalMeter l s
      let right := patchJournalMeter r left.1
      (right.1, left.2 + right.2) := by
  induction l generalizing s with
  | nil => simp only [List.nil_append, patchJournalMeter, Nat.zero_add, Prod.eta]
  | cons e l ih =>
    cases e with
    | inl e => cases e <;> simp only [List.cons_append, patchJournalMeter, ih]
    | inr a => cases a <;> simp only [List.cons_append, patchJournalMeter, ih, Nat.add_assoc]

theorem patchJournalMeter_install (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    patchJournalMeter ((install owner p s).2.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) s =
      ((install owner p s).1, installComparisons owner p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨q, a⟩ := entry
    rw [install_cons_step owner q a tail s]
    simp only [List.map_append, patchJournalMeter_append, install_one_log, List.map_cons,
      List.map_nil, patchJournalMeter, Nat.add_zero, ih, installComparisons]

/-- Address equality tests at the programming nodes visited by this trace
under its actual oracle and start state. -/
def traceInstallComparisons {R : Type} (H : Q → A) :
    PTrace Public Request Publication Q A Ctx R → OracleState Q A → Nat
  | .done _, _ => 0
  | .read o q next, s =>
    traceInstallComparisons H (next (effective s.patches H q)) { s with reads := (q, o) :: s.reads }
  | .mark _ next, s => traceInstallComparisons H next s
  | .program owner p next, s =>
    installComparisons owner p s + traceInstallComparisons H next (install owner p s).1

theorem patchJournalMeter_runFrom {R : Type} (H : Q → A)
    (t : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    patchJournalMeter (t.runFrom H s).journal s =
      ((t.runFrom H s).final, traceInstallComparisons H t s) := by
  induction t generalizing s with
  | done => rfl
  | read o q next ih =>
    rw [runFrom_read_eq]
    simp only [traceInstallComparisons, patchJournalMeter, hitList]
    cases findPatch s.patches q <;> simpa only [List.nil_append, List.cons_append, patchJournalMeter] using
      (ih (effective s.patches H q) { s with reads := (q, o) :: s.reads })
  | mark e next ih =>
    exact ih s
  | program owner p next ih =>
    simp only [PTrace.runFrom, traceInstallComparisons, patchJournalMeter_append, patchJournalMeter_install, ih]

omit [DecidableEq Q] in
private theorem patchAttempt_cons (e : JournalEntry Public Request Publication Q A Ctx)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits .patchAttempt (e :: J) =
      (match e with | .inr (.patch _ _ _ _) => 1 | _ => 0) + journalUnits .patchAttempt J := by
  have h := journalUnits_append .patchAttempt [e] J
  change journalUnits .patchAttempt (e :: J) = _ at h
  rw [h]
  cases e with
  | inr a => cases a <;> rfl
  | inl e =>
    cases e with
    | read => rfl
    | event e =>
      cases e <;> try rfl
      case checked n x ok => cases ok <;> rfl

theorem patchJournalMeter_le (J : List (JournalEntry Public Request Publication Q A Ctx))
    (s : OracleState Q A) (limit : Nat)
    (h : oracleSize s + readsFrom (entries J) (fun _ => true) + journalUnits .patchAttempt J ≤ limit) :
    (patchJournalMeter J s).2 ≤ journalUnits .patchAttempt J * limit := by
  induction J generalizing s with
  | nil => exact Nat.zero_le _
  | cons e J ih =>
    rw [patchAttempt_cons] at h ⊢
    cases e with
    | inl e =>
      cases e with
      | event e =>
        simpa only [patchJournalMeter, Nat.zero_add] using
          (ih s (by simpa only [entries_inl, readsFrom_cons_event, Nat.zero_add] using h))
      | read o q a =>
        simp only [patchJournalMeter, entries_inl, readsFrom_cons_read, ite_true, Nat.zero_add] at h ⊢
        apply ih
        simp only [oracleSize, List.length_cons] at h ⊢
        omega
    | inr a =>
      cases a with
      | patchedRead =>
        simpa only [patchJournalMeter, Nat.zero_add] using
          (ih s (by simpa only [entries_inr, Nat.zero_add] using h))
      | patch owner q a outcome =>
        simp only [patchJournalMeter, entries_inr] at h ⊢
        have hs := install_one_size_le owner q a s
        have hhead : (classifyMetered s q).2 ≤ limit := (classifyMetered_le s q).trans (by omega)
        have hrest := ih (install owner [(q, a)] s).1 (by omega)
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hhead hrest

#print axioms patchJournalMeter_append
#print axioms patchJournalMeter_install
#print axioms patchJournalMeter_runFrom
#print axioms patchJournalMeter_le
end AspisE2E.F2Night
