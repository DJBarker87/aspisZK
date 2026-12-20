import F2NightJournalWork

/-! The allowed call's journal charges both visited simulator programs and
every attempted patch, including attempts refused by the programming rule. -/
set_option autoImplicit false
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit (runFrom_read_eq hitList)

variable {Public Request Publication Q A Ctx : Type} [DecidableEq Q]

private theorem singleton_units (op : JournalOp) (e : JournalEntry Public Request Publication Q A Ctx) :
    journalUnits op [e] = (entryOps e).count op := by
  simp [journalUnits]

private theorem cons_units (op : JournalOp) (e : JournalEntry Public Request Publication Q A Ctx)
    (es : List (JournalEntry Public Request Publication Q A Ctx)) :
    journalUnits op (e :: es) = (entryOps e).count op + journalUnits op es := by
  exact (journalUnits_append op [e] es).trans (congrArg (· + journalUnits op es) (singleton_units op e))

private theorem single_tag (op tag : JournalOp) :
    [tag].count op = if op = tag then 1 else 0 := by
  by_cases h : op = tag
  · subst op
    simp
  · simp [h, Ne.symm h]

theorem plift_journalUnits {R : Type} (origin : Origin) (code : Program Q A R)
    (H : Q → A) (s : OracleState Q A) (op : JournalOp) :
    journalUnits op ((plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) origin code).runFrom H s).journal =
      if op = .read origin then programReads (effective s.patches H) code else 0 := by
  induction code generalizing s with
  | done => simp [plift, lift, embed, PTrace.runFrom, journalUnits, programReads]
  | ask q k ih =>
    change journalUnits op
      ((PTrace.read origin q fun a => plift origin (k a)).runFrom H s).journal = _
    rw [runFrom_read_eq, cons_units, journalUnits_append]
    rw [ih]
    have hh : journalUnits op (hitList (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) s.patches origin q) = 0 := by
      unfold hitList
      split <;> rfl
    rw [hh]
    simp only [entryOps, single_tag, Nat.zero_add, programReads]
    split <;> simp

theorem install_journalUnits (owner : Nat) (ps : Patch Q A) (s : OracleState Q A)
    (op : JournalOp) :
    journalUnits op ((install owner ps s).2.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) =
      if op = .patchAttempt then ps.length else 0 := by
  induction ps generalizing s with
  | nil => simp [install, journalUnits]
  | cons p ps ih =>
    obtain ⟨q, a⟩ := p
    simp only [install, List.map_cons, cons_units, entryOps, single_tag, ih, List.length_cons]
    split <;> simp [Nat.add_comm]

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem simulator_journalUnits (i : Nat) (c : Ctx) (r : Request) (x : Public)
    (ss : SimStore) (sc cc : Seed) (H : Q → A) (s : OracleState Q A) (op : JournalOp) :
    let sampler := RP.simulateP.sampler i c r x ss sc
    let a := (plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .sampler) sampler).runFrom H s
    let code := RP.simulateP.code i c r x a.result.1 a.result.2 cc
    let b := (plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (.simulator i .code) code).runFrom H a.final
    journalUnits op ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal =
      (if op = .startSampler then 1 else 0) +
        (if op = .read (.simulator i .sampler) then programReads (effective s.patches H) sampler else 0) +
        (if op = .startCode then 1 else 0) +
        (if op = .read (.simulator i .code) then programReads (effective a.final.patches H) code else 0) +
        (if op = .patchAttempt then b.result.1.2.length else 0) := by
  simp only [simPhaseCall, runFrom_bind, PTrace.runFrom, cons_units, journalUnits_append,
    plift_journalUnits, entryOps, single_tag, List.append_nil, install_journalUnits]
  omega

#print axioms plift_journalUnits
#print axioms install_journalUnits
#print axioms simulator_journalUnits
end AspisE2E.F2Night
