import F2NightDirectCompare

/-! The direct asks are a subcount of logged caller reads. Bound each extra
search against a patch budget carried through the actual embedded traces. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRREnv (workOrigin)
open AspisRR.RealSimSplit AspisRR.RealWitnessGame
open AspisRR.RealCoupling (readsFrom_append readsFrom_cons_event readsFrom_cons_read)
open AspisE2E.F2Count
open AspisE2E.F2Reduction (Inter)

variable {Public Request Publication Q A Ctx : Type}

private theorem attempts_cons (e : JournalEntry Public Request Publication Q A Ctx)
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

variable [DecidableEq Q]

private theorem attempts_hitList (ps : List (Q × A × Nat)) (q : Q) :
    journalUnits .patchAttempt
      (hitList (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) ps .requester q) = 0 := by
  unfold hitList
  split <;> rfl

theorem patchJournalMeter_patches_le
    (J : List (JournalEntry Public Request Publication Q A Ctx)) (s : OracleState Q A) :
    (patchJournalMeter J s).1.patches.length ≤ s.patches.length + journalUnits .patchAttempt J := by
  induction J generalizing s with
  | nil => exact Nat.le_refl _
  | cons e J ih =>
    rw [attempts_cons]
    cases e with
    | inl e =>
      cases e <;> simpa only [patchJournalMeter, Nat.zero_add] using ih _
    | inr a =>
      cases a with
      | patchedRead => simpa only [patchJournalMeter, Nat.zero_add] using ih s
      | patch owner q a outcome =>
        have hstep : (install owner [(q, a)] s).1.patches.length ≤ s.patches.length + 1 := by
          cases h : classify s q <;> simp only [install, h, List.length_cons] <;> omega
        simp only [patchJournalMeter]
        exact (ih (install owner [(q, a)] s).1).trans
          (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hstep _)

def DirectBound (s : OracleState Q A)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) (asks extra : Nat) : Prop :=
  asks ≤ readsFrom (entries J) workOrigin ∧
    extra ≤ 3 * (s.patches.length + journalUnits .patchAttempt J) * asks

omit [DecidableEq Q] in
private theorem DirectBound.event (s : OracleState Q A)
    (J : List (JournalEntry Public Request Publication Q A Ctx))
    (e : Event Public Request Publication Ctx) (asks extra : Nat)
    (h : DirectBound s J asks extra) :
    DirectBound s (.inl (.event e) :: J) asks extra := by
  simpa only [DirectBound, attempts_cons, Nat.zero_add, entries_inl, readsFrom_cons_event] using h

private theorem DirectBound.trace {R : Type} (s : OracleState Q A) (H : Q → A)
    (t : PTrace Public Request Publication Q A Ctx R)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) (asks extra : Nat)
    (h : DirectBound (t.runFrom H s).final J asks extra) :
    DirectBound s ((t.runFrom H s).journal ++ J) asks extra := by
  unfold DirectBound at h ⊢
  rw [entries_append, readsFrom_append, journalUnits_append]
  have hp := patchJournalMeter_patches_le (t.runFrom H s).journal s
  rw [patchJournalMeter_runFrom] at hp
  refine ⟨h.1.trans (Nat.le_add_left _ _), h.2.trans ?_⟩
  rw [← Nat.add_assoc]
  exact Nat.mul_le_mul_right asks (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hp _))

private theorem DirectBound.ask (s : OracleState Q A)
    (J : List (JournalEntry Public Request Publication Q A Ctx)) (q : Q) (a : A)
    (asks extra : Nat)
    (h : DirectBound {s with reads := (q, .requester) :: s.reads} J asks extra) :
    DirectBound s (.inl (.read .requester q a) :: hitList s.patches .requester q ++ J)
      (1 + asks) (directReadExtra s q + extra) := by
  unfold DirectBound at h ⊢
  simp only [entries_inl, entries_append, entries_hitList, List.nil_append, List.cons_append, readsFrom_cons_read,
    workOrigin, ite_true, attempts_cons, journalUnits_append, attempts_hitList, Nat.zero_add]
  refine ⟨Nat.add_le_add_left h.1 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 3 ((lookupAddress_le q s.patches).trans (Nat.le_add_right _ _))) h.2

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (v : WView Q A Seed) (x0 : Public) (O : Ctx × Request → Option Public)
variable (F : Point → AspisE2E.WitnessHardnessN1.Key)

theorem compileJDirect_bound
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    let z := ((compileJDirect RP E v x0 p c st ss i j o s).eval O F).1
    DirectBound s z.1.journal z.2.1 z.2.2 := by
  induction p generalizing c st ss i j o s with
  | stop => exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | ask q next ih =>
    have he : (effectiveMetered s.patches v.oracle q).2 +
        (effectiveMetered s.patches v.oracle q).2 + (effectiveMetered s.patches v.oracle q).2 =
        directReadExtra s q := by
      simp only [effectiveMetered, directReadExtra]
      omega
    simp only [compileJDirect, tree_eval_push, effectiveMetered_fst, hitListMetered_fst, he]
    exact DirectBound.ask _ _ _ _ _ _ (ih _ _ _ _ _ _ _ _)
  | call r deliver next ih =>
    rw [compileJDirect]
    split
    · simp only [Inter.eval, tree_eval_push]
      exact DirectBound.event _ _ _ _ _ (DirectBound.event _ _ _ _ _
        (DirectBound.trace _ _ _ _ _ _ (DirectBound.event _ _ _ _ _ (ih _ _ _ _ _ _ _ _))))
    · simp only [tree_eval_push]
      exact DirectBound.event _ _ _ _ _ (DirectBound.event _ _ _ _ _
        (DirectBound.event _ _ _ _ _ (ih _ _ _ _ _ _ _ _)))
  | prove x w next ih =>
    simp only [compileJDirect, tree_eval_push]
    exact DirectBound.trace _ _ _ _ _ _ (DirectBound.event _ _ _ _ _ (ih _ _ _ _ _ _ _ _))
  | submit code next ih =>
    simp only [compileJDirect, tree_eval_push]
    exact DirectBound.trace _ _ _ _ _ _
      (DirectBound.trace _ _ _ _ _ _ (DirectBound.event _ _ _ _ _ (ih _ _ _ _ _ _ _ _)))
  | advance proposed next ih =>
    simp only [compileJDirect, tree_eval_push]
    exact DirectBound.event _ _ _ _ _ (ih _ _ _ _ _ _ _)
  | kdf q next ih =>
    exact ih (F q) _ _ _ _ _ _ _

#print axioms patchJournalMeter_patches_le
#print axioms compileJDirect_bound
end AspisE2E.F2Night
