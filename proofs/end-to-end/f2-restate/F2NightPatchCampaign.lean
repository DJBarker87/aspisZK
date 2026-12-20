import F2NightPatchAttempts
import F2NightJournalBranches

/-! Charge each programming attempt to the permitted call that emitted it.
Denied calls consume a call ordinal but cannot attempt a patch. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame
open AspisRR.RealSwap (CallsOK)
open AspisRR.BlitzGlue (CallStart)
open AspisRR.FixC.Swap (ProviderPatchCapBelow)
open AspisE2E.F2Count
open AspisE2E.F2Reduction (Inter)

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

private theorem units_cons (op : JournalOp) (e : JournalEntry Public Request Publication Q A Ctx)
    (es : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits op (e :: es) = (entryOps e).count op + journalUnits op es := by
  simp only [journalUnits, List.flatMap_cons, List.count_append]

variable [DecidableEq Q]

private theorem hit_units (op : JournalOp) (ps : List (Q × A × Nat)) (o : Origin) (q : Q) :
    journalUnits op (AspisRR.RealSimSplit.hitList (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) ps o q) = 0 := by
  unfold AspisRR.RealSimSplit.hitList
  split <;> rfl

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (v : WView Q A Seed) (x0 : Public) (O : Ctx × Request → Option Public)
variable (F : Point → AspisE2E.WitnessHardnessN1.Key)

theorem compileJ_patchAttempts_le (n cap : Nat) (hcap : ProviderPatchCapBelow RP n cap)
    (p : Explicit Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A)
    (hb : CallsOK (fun k => k < n) (forget F p) i) :
    let J := ((compileJ RP E v x0 p c st ss i j o s).eval O F).1.journal
    journalUnits .patchAttempt J ≤ cap * journalUnits .publicAnswer J ∧
    journalUnits .publicAnswer J ≤ n - i := by
  induction p generalizing c st ss i j o s with
  | stop => simp [compileJ, Inter.eval, journalUnits]
  | ask q next ih =>
    have hpatch : [JournalOp.read .requester].count .patchAttempt = 0 := rfl
    have hpublic : [JournalOp.read .requester].count .publicAnswer = 0 := rfl
    simp only [compileJ, tree_eval_push, units_cons, journalUnits_append, hit_units, entryOps,
      hpatch, hpublic, Nat.zero_add]
    exact ih _ _ _ _ _ _ _ _ (hb _)
  | call r deliver next ih =>
    dsimp only
    have hi : i < n := hb.1
    by_cases ha : RP.base.allowed c r
    · let x := (O (c, r)).getD x0
      let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
      let a : CallStart Public Request Q A Ctx SimStore Seed :=
        ⟨c, r, x, ss, v.simSamplerCoins i, v.simCodeCoins i, v.oracle, s⟩
      have hs : journalUnits .patchAttempt t.journal ≤ cap :=
        (simPhase_patchAttempts RP i a).le.trans (hcap i hi a)
      have hp : journalUnits .publicAnswer t.journal = 0 := by
        simp only [t, simulator_journalUnits, reduceCtorEq, ite_false, Nat.zero_add]
      have hz := ih (if deliver then some t.result.1 else none) c st t.result.2 (i+1) j o t.final (hb.2 _)
      rw [call_units_allowed RP E v x0 O F c st ss i j o s r deliver next ha .patchAttempt,
          call_units_allowed RP E v x0 O F c st ss i j o s r deliver next ha .publicAnswer]
      simp only [reduceCtorEq, ite_false, ite_true, Nat.zero_add, Nat.add_zero]
      let J := ((compileJ RP E v x0 (next (if deliver then some t.result.1 else none))
        c st t.result.2 (i+1) j o t.final).eval O F).1.journal
      change journalUnits .patchAttempt t.journal + journalUnits .patchAttempt J ≤
        cap * (1 + journalUnits .publicAnswer t.journal + journalUnits .publicAnswer J) ∧
        1 + journalUnits .publicAnswer t.journal + journalUnits .publicAnswer J ≤ n - i
      rw [hp, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      have hallowed : journalUnits .publicAnswer J ≤ n - (i+1) := hz.2
      exact ⟨Nat.add_le_add hs hz.1, by omega⟩
    · have hz := ih (if deliver then some none else none) c st ss (i+1) j o s (hb.2 _)
      rw [call_units_denied RP E v x0 O F c st ss i j o s r deliver next ha .patchAttempt,
          call_units_denied RP E v x0 O F c st ss i j o s r deliver next ha .publicAnswer]
      simp only [reduceCtorEq, ite_false, Nat.zero_add]
      exact ⟨hz.1, hz.2.trans (by omega)⟩
  | prove x w next ih =>
    simp only [compileJ, tree_eval_push, journalUnits_append, external_journalUnits, units_cons, entryOps,
      List.count_nil, reduceCtorEq, ite_false, Nat.zero_add]
    exact ih _ _ _ _ _ _ _ _ (hb _)
  | submit code next ih =>
    simp only [submit_units, reduceCtorEq, ite_false, Nat.zero_add]
    exact ih _ _ _ _ _ _ _ _ (hb _)
  | advance proposed next ih =>
    simp only [compileJ, tree_eval_push, units_cons, entryOps, List.count_nil, Nat.zero_add]
    exact ih _ _ _ _ _ _ _ hb
  | kdf q next ih =>
    exact ih (F q) _ _ _ _ _ _ _ hb

#print axioms compileJ_patchAttempts_le
end AspisE2E.F2Night
