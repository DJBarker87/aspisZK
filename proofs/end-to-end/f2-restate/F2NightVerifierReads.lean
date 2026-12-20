import F2NightJournalBranches
import AspisRREnvCore

/-! Count verifier reads on the same execution that records campaign work. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisWX AspisRREnv
open AspisRR.RealSimSplit AspisRR.RealKSBridge AspisRR.RealWitnessGame
open AspisRR.RealCoupling (progRun)
open AspisE2E.F2Count
open AspisE2E.F2Reduction (Inter)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)

theorem programReads_eq_length {Q A R : Type} (H : Q → A) (p : Program Q A R) :
    programReads H p = (progRun H p).2.length := by
  induction p with
  | done => rfl
  | ask q next ih => simp [programReads, progRun, ih, Nat.add_comm]

theorem verifyI_programReads_le (D : Decoder) (inp : Input)
    (H : Bytes → State) :
    programReads H (verifyI D inp) ≤ 1111 := by
  rw [programReads_eq_length]
  exact verifyI_reads_le_1111 D inp H

variable {Public Request Publication Q A Ctx : Type}

theorem journalUnits_verifySubmission (log : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits .verifySubmission log = eventCount (entries log) isSubmitted := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    have h := journalUnits_append .verifySubmission [e] es
    change journalUnits .verifySubmission (e :: es) = _ at h
    rw [h, ih]
    cases e with
    | inr a => cases a <;> simp [entries_inr, journalUnits, entryOps]
    | inl e =>
      cases e with
      | read => simp [entries_inl, journalUnits, entryOps]
      | event ev =>
        rw [entries_inl, eventCount_cons_event]
        cases ev <;> try rfl
        case checked i x allowed => cases allowed <;> rfl

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)
variable (D : Decoder) (toIn : Publication → Input)
variable (hver : ∀ pub, E.verify pub = verifyI D (toIn pub))
variable (v : WView Bytes State Seed) (x0 : Public) (O : Ctx × Request → Option Public)
variable (F : Point → AspisE2E.WitnessHardnessN1.Key)

include hver

theorem submit_units_verifyI (code : Program Bytes State Publication)
    (next : Bool → Explicit Public Witness Request Publication Bytes State Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Bytes State) :
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1)
      t.result.2.1 t.result.2.2)).runFrom v.oracle t.final
    let z := (compileJ RP E v x0 (next u.result.1) c u.result.2.1 u.result.2.2
      i (j+1) o u.final).eval O F
    journalUnits (.read (.verifier j))
        ((compileJ RP E v x0 (.submit code next) c st ss i j o s).eval O F).1.journal ≤
      1111 + journalUnits (.read (.verifier j)) z.1.journal := by
  dsimp only
  rw [submit_units]
  simp only [JournalOp.read.injEq, reduceCtorEq, ite_false, ite_true, Nat.zero_add, Nat.add_zero]
  apply Nat.add_le_add_right
  rw [hver]
  exact verifyI_programReads_le D _ _

theorem compileJ_verifierReads_le
    (p : Explicit Public Witness Request Publication Bytes State Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Bytes State) :
    let J := ((compileJ RP E v x0 p c st ss i j o s).eval O F).1.journal
    readsFrom (entries J) verOrigin ≤ 1111 * journalUnits .verifySubmission J := by
  simp only [journalUnits_verifySubmission]
  induction p generalizing c st ss i j o s with
  | stop => simp [compileJ, Inter.eval, entries_nil]
  | ask q next ih =>
    simp only [compileJ, tree_eval_push, entries_inl, entries_append, entries_hitList,
      List.nil_append, readsFrom_cons_read, eventCount_cons_read, verOrigin, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih _ _ _ _ _ _ _ _
  | call r deliver next ih =>
    rw [compileJ]
    split
    · simp only [Inter.eval, tree_eval_push, entries_inl, entries_append, readsFrom_cons_event,
        readsFrom_append, eventCount_cons_event, eventCount_append, isSubmitted, Bool.false_eq_true, ite_false, Nat.zero_add]
      have h := (simPhaseCall_counts RP i c r ((O (c, r)).getD x0) ss
        (v.simSamplerCoins i) (v.simCodeCoins i) v.oracle s)
      dsimp only at h
      rw [h.1, h.2.2.1, Nat.zero_add, Nat.zero_add]
      exact ih _ _ _ _ _ _ _ _
    · simp only [tree_eval_push, entries_inl, readsFrom_cons_event, eventCount_cons_event,
        isSubmitted, Bool.false_eq_true, ite_false, Nat.zero_add]
      exact ih _ _ _ _ _ _ _ _
  | prove x w next ih =>
    simp only [compileJ, tree_eval_push, entries_append, entries_inl, entries_runFrom_embed_external,
      readsFrom_append, readsFrom_map_read, readsFrom_cons_event, eventCount_append,
      eventCount_map_read, eventCount_cons_event, verOrigin, isSubmitted, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih _ _ _ _ _ _ _ _
  | submit code next ih =>
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1)
      t.result.2.1 t.result.2.2)).runFrom v.oracle t.final
    have hc := ih u.result.1 c u.result.2.1 u.result.2.2 i (j+1) o u.final
    have hv : (progRun (effective t.final.patches v.oracle) (E.verify t.result.1)).2.length ≤ 1111 := by
      rw [hver]
      exact verifyI_reads_le_1111 D _ _
    simp only [compileJ, tree_eval_push, entries_append, entries_inl, entries_runFrom_embed_external,
      readsFrom_append, readsFrom_map_read, readsFrom_cons_event, eventCount_append,
      eventCount_map_read, eventCount_cons_event, verOrigin, isSubmitted, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add hv hc
  | advance proposed next ih =>
    simp only [compileJ, tree_eval_push, entries_inl, readsFrom_cons_event, eventCount_cons_event,
      isSubmitted, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih _ _ _ _ _ _ _
  | kdf q next ih =>
    exact ih (F q) _ _ _ _ _ _ _

#print axioms programReads_eq_length
#print axioms verifyI_programReads_le
#print axioms journalUnits_verifySubmission
#print axioms submit_units_verifyI
#print axioms compileJ_verifierReads_le
end AspisE2E.F2Night
