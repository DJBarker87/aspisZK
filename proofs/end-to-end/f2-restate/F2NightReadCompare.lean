import F2NightPatchJournalCost

/-! Charge both patch-list searches in the read clause of the programmed
trace: one for the effective answer and one for the diagnostic marker. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit (runFrom_read_eq hitList)
open AspisRR.RealCoupling (readsFrom_cons_event readsFrom_cons_read)

variable {Public Request Publication Q A Ctx : Type} [DecidableEq Q]

def effectiveMetered (ps : List (Q × A × Nat)) (H : Q → A) (q : Q) : A × Nat :=
  let hit := lookupAddress q ps
  (match hit.1 with | some (a, _) => a | none => H q, hit.2)

def hitListMetered (ps : List (Q × A × Nat)) (o : Origin) (q : Q) :
    List (JournalEntry Public Request Publication Q A Ctx) × Nat :=
  let hit := lookupAddress q ps
  (match hit.1 with | some (_, owner) => [.inr (.patchedRead o q owner)] | none => [], hit.2)

theorem effectiveMetered_fst (ps : List (Q × A × Nat)) (H : Q → A) (q : Q) :
    (effectiveMetered ps H q).1 = effective ps H q := by
  simp only [effectiveMetered, effective, lookupAddress_patch]
  cases findPatch ps q <;> rfl

theorem hitListMetered_fst (ps : List (Q × A × Nat)) (o : Origin) (q : Q) :
    (hitListMetered (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) ps o q).1 = hitList ps o q := by
  simp only [hitListMetered, hitList, lookupAddress_patch]
  cases findPatch ps q <;> rfl

def readComparisons (s : OracleState Q A) (q : Q) : Nat :=
  2 * (lookupAddress q s.patches).2

/-- Sum the read costs while reconstructing the same state as the installer
meter. Auxiliary hit records themselves do not perform a search. -/
def readJournalMeter : List (JournalEntry Public Request Publication Q A Ctx) →
    OracleState Q A → OracleState Q A × Nat
  | [], s => (s, 0)
  | .inl (.read o q _) :: rest, s =>
    let tail := readJournalMeter rest { s with reads := (q, o) :: s.reads }
    (tail.1, readComparisons s q + tail.2)
  | .inl (.event _) :: rest, s => readJournalMeter rest s
  | .inr (.patchedRead _ _ _) :: rest, s => readJournalMeter rest s
  | .inr (.patch owner q a _) :: rest, s =>
    readJournalMeter rest (install owner [(q, a)] s).1

theorem readJournalMeter_state (J : List (JournalEntry Public Request Publication Q A Ctx))
    (s : OracleState Q A) : (readJournalMeter J s).1 = (patchJournalMeter J s).1 := by
  induction J generalizing s with
  | nil => rfl
  | cons e J ih =>
    cases e with
    | inl e => cases e <;> exact ih _
    | inr a => cases a <;> exact ih _

theorem readJournalMeter_install (owner : Nat) (p : Patch Q A)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) (s : OracleState Q A) :
    readJournalMeter ((install owner p s).2.map Sum.inr ++ J) s =
      readJournalMeter J (install owner p s).1 := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨q, a⟩ := e
    rw [install_cons_step owner q a p s]
    simp only [install_one_log, List.map_cons, List.cons_append,
      List.nil_append, readJournalMeter, ih]

def traceReadComparisons {R : Type} (H : Q → A) :
    PTrace Public Request Publication Q A Ctx R → OracleState Q A → Nat
  | .done _, _ => 0
  | .read o q next, s =>
    let answer := effectiveMetered s.patches H q
    let marker := hitListMetered (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) s.patches o q
    answer.2 + marker.2 +
      traceReadComparisons H (next answer.1) { s with reads := (q, o) :: s.reads }
  | .mark _ next, s => traceReadComparisons H next s
  | .program owner p next, s => traceReadComparisons H next (install owner p s).1

theorem readJournalMeter_runFrom {R : Type} (H : Q → A)
    (t : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    readJournalMeter (t.runFrom H s).journal s =
      ((t.runFrom H s).final, traceReadComparisons H t s) := by
  induction t generalizing s with
  | done => rfl
  | read o q next ih =>
    rw [runFrom_read_eq]
    simp only [traceReadComparisons, effectiveMetered_fst, readJournalMeter, hitList]
    cases findPatch s.patches q <;>
      simp only [List.nil_append, List.cons_append, readJournalMeter, ih, effectiveMetered,
        hitListMetered, readComparisons, Nat.two_mul]
  | mark e next ih => exact ih s
  | program owner p next ih =>
    simp only [PTrace.runFrom, traceReadComparisons, readJournalMeter_install, ih]

omit [DecidableEq Q] in
private theorem readCompare_patchAttempt_cons (e : JournalEntry Public Request Publication Q A Ctx)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits .patchAttempt (e :: J) =
      (match e with | .inr (.patch _ _ _ _) => 1 | _ => 0) + journalUnits .patchAttempt J := by
  rw [show e :: J = [e] ++ J by rfl, journalUnits_append]
  cases e with
  | inr a => cases a <;> rfl
  | inl e =>
    cases e with
    | read => rfl
    | event e =>
      cases e <;> try rfl
      case checked n x ok => cases ok <;> rfl

private theorem readCompare_install_patches_le (owner : Nat) (q : Q) (a : A)
    (s : OracleState Q A) :
    (install owner [(q, a)] s).1.patches.length ≤ s.patches.length + 1 := by
  cases h : classify s q <;> simp only [install, h, List.length_cons] <;> omega

theorem readJournalMeter_le (J : List (JournalEntry Public Request Publication Q A Ctx))
    (s : OracleState Q A) (limit : Nat)
    (h : s.patches.length + journalUnits .patchAttempt J ≤ limit) :
    (readJournalMeter J s).2 ≤ readsFrom (entries J) (fun _ => true) * (2 * limit) := by
  induction J generalizing s with
  | nil => exact Nat.zero_le _
  | cons e J ih =>
    rw [readCompare_patchAttempt_cons] at h
    cases e with
    | inl e =>
      cases e with
      | event e =>
        exact ih s (by simpa only [Nat.zero_add] using h)
      | read o q a =>
        have hl : s.patches.length ≤ limit := by simp only [Nat.zero_add] at h; omega
        have hhead : readComparisons s q ≤ 2 * limit :=
          Nat.mul_le_mul_left 2 ((lookupAddress_le q s.patches).trans hl)
        have htail := ih { s with reads := (q, o) :: s.reads }
          (by simpa only [Nat.zero_add] using h)
        simp only [readJournalMeter, entries_inl, readsFrom_cons_read, ite_true, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hhead htail
    | inr a =>
      cases a with
      | patchedRead => exact ih s (by simpa only [Nat.zero_add] using h)
      | patch owner q a outcome =>
        exact ih (install owner [(q, a)] s).1 (by
          have hs := readCompare_install_patches_le owner q a s
          change s.patches.length + (1 + journalUnits .patchAttempt J) ≤ limit at h
          omega)

theorem traceReadComparisons_hit_miss :
    let t : PTrace Unit Unit Unit Bool Unit Unit Unit :=
      .program 0 [(true, ())] (.program 1 [(false, ())]
        (.read .requester true fun _ => .read .requester false fun _ => .done ()))
    let s : OracleState Bool Unit := ⟨[], [(false, .requester)]⟩
    traceReadComparisons (fun _ => ()) t s = 4 := by rfl

#print axioms effectiveMetered_fst
#print axioms hitListMetered_fst
#print axioms readJournalMeter_state
#print axioms readJournalMeter_install
#print axioms readJournalMeter_runFrom
#print axioms readJournalMeter_le
#print axioms traceReadComparisons_hit_miss
end AspisE2E.F2Night
