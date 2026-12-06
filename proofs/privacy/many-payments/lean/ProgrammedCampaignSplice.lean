import ProgrammedTraceFold

/-! Exact revision-2 campaign factorization. No call program is evaluated.
The cut retains both stores, every counter and the actual continuation. -/
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

inductive Cut (Public Witness Request Publication Q A Ctx Store SimStore : Type) where
  | finished : (Bool × Store × SimStore) → Cut Public Witness Request Publication Q A Ctx Store SimStore
  | selected (context : Ctx) (request : Request) (deliver : Bool)
      (continuation : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
      (store : Store) (simStore : SimStore) (ordinal submission own : Nat) :
      Cut Public Witness Request Publication Q A Ctx Store SimStore

abbrev CutT := Cut Public Witness Request Publication Q A Ctx Store SimStore

def seek (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) :
    Campaign Public Witness Request Publication Q A Ctx →
    Ctx → Store → SimStore → Nat → Nat → Nat →
    PTrace Public Request Publication Q A Ctx
      (CutT (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication)
        (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
  | .stop b, _, st, ss, _, _, _ => .done (.finished (b, st, ss))
  | .ask q next, c, st, ss, i, j, o => .read .requester q (fun a =>
      seek mode k d (next a) c (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss) i j o)
  | .call r deliver next, c, st, ss, i, j, o =>
      if i = k then .done (.selected c r deliver next st ss i j o) else
      (pcheckedCall RP (mode i) d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (seek mode k d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)
  | .prove x w next, c, st, ss, i, j, o =>
      (embed (external RP.base (.ownProver o)
        (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
          then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).bind fun z =>
        .mark (.ownReply x z.1) (seek mode k d (next z.1) c z.2.1 z.2.2 i j (o+1))
  | .submit code next, c, st, ss, i, j, o =>
      (embed (external RP.base .requester code st ss)).bind fun z =>
        (embed (external RP.base (.verifier j) (E.verify z.1) z.2.1 z.2.2)).bind fun v =>
          .mark (.submitted j z.1 v.1) (seek mode k d (next v.1) c v.2.1 v.2.2 i (j+1) o)
  | .advance proposed next, c, st, ss, i, j, o =>
      .mark (.contextChanged (E.contextStep c proposed))
        (seek mode k d next (E.contextStep c proposed) st ss i j o)

def resume (mode : Nat → World) (d : Draw Secrets Q A Seed) :
    CutT (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) →
    PTrace Public Request Publication Q A Ctx (Bool × Store × SimStore)
  | .finished z => .done z
  | .selected c r deliver next st ss i j o =>
      (pcheckedCall RP (mode i) d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (pscheduled RP E mode d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)

theorem bind_assoc {R S T : Type}
    (p : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (g : S → PTrace Public Request Publication Q A Ctx T) :
    (p.bind f).bind g = p.bind (fun x => (f x).bind g) := by
  induction p with
  | done r => rfl
  | read o q next ih => simp only [PTrace.bind, ih]
  | mark e next ih => simp only [PTrace.bind, ih]
  | program i points next ih => simp only [PTrace.bind, ih]

/-- Pure splice identity for any schedule, including mixed prefixes. -/
theorem seek_resume (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o,
    (seek RP E mode k d C c st ss i j o).bind (resume RP E mode d) =
      pscheduled RP E mode d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [seek, PTrace.bind, pscheduled, ih]
  | call r deliver next ih =>
    intro c st ss i j o
    by_cases h : i = k
    · simp only [seek, if_pos h, PTrace.bind, resume, pscheduled]
    · simp only [seek, if_neg h, bind_assoc, PTrace.bind, ih, pscheduled]
  | prove x w next ih =>
    intros; simp only [seek, bind_assoc, PTrace.bind, ih, pscheduled]
  | submit code next ih =>
    intros; simp only [seek, bind_assoc, PTrace.bind, ih, pscheduled]
  | advance proposed next ih => intros; simp only [seek, PTrace.bind, ih, pscheduled]

/-- Modes below k determine the prefix. Ordinal k's mode is never inspected
before the cut, even if its request is disallowed or its reply is withheld. -/
theorem seek_congr (m1 m2 : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (hm : ∀ i, i < k → m1 i = m2 i)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, i ≤ k →
    seek RP E m1 k d C c st ss i j o = seek RP E m2 k d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [seek, ih, *]
  | call r deliver next ih =>
    intro c st ss i j o hi
    by_cases h : i = k
    · simp only [seek, if_pos h]
    · have hik : i < k := by omega
      simp only [seek, if_neg h, hm i hik]
      congr 1
      funext z
      congr 1
      exact ih _ _ _ _ _ _ _ (by omega)
  | prove x w next ih =>
    intro c st ss i j o hi
    simp only [seek]
    congr 1
    funext z
    congr 1
    exact ih _ _ _ _ _ _ _ hi
  | submit code next ih =>
    intro c st ss i j o hi
    simp only [seek]
    congr 1
    funext z
    congr 1
    funext v
    congr 1
    exact ih _ _ _ _ _ _ _ hi
  | advance proposed next ih =>
    intro c st ss i j o hi
    simp only [seek]
    congr 1
    exact ih _ _ _ _ _ _ hi

/-- The all-real prefix is exactly common to the two adjacent hybrids. -/
theorem prefix_cutoff (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    seek RP E (cutoff (k+1)) k d C c RP.base.initial RP.base.simInitial 0 0 0 =
      seek RP E (cutoff k) k d C c RP.base.initial RP.base.simInitial 0 0 0 := by
  apply seek_congr
  · intro i hi
    simp only [cutoff, if_pos hi, if_pos (show i < k+1 by omega)]
  · omega

variable [DecidableEq Q]

/-- Every journal entry and final oracle state survives the splice. -/
theorem execution_splice (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    pscheduledExecution RP E mode c C d =
      let f := (seek RP E mode k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty
      let z := (resume RP E mode d f.result).runFrom d.oracle f.final
      prepend f.journal z := by
  unfold pscheduledExecution
  rw [← seek_resume RP E mode k d C c RP.base.initial RP.base.simInitial 0 0 0,
    runFrom_bind]
  rfl

/-- Both hybrid receipts are executions of two continuations from the same
prefix receipt on the SAME original table; no conditioning or resampling. -/
theorem adjacent_splice (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    let f := (seek RP E (cutoff k) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty
    pscheduledExecution RP E (cutoff (k+1)) c C d =
        prepend f.journal ((resume RP E (cutoff (k+1)) d f.result).runFrom d.oracle f.final) ∧
      pscheduledExecution RP E (cutoff k) c C d =
        prepend f.journal ((resume RP E (cutoff k) d f.result).runFrom d.oracle f.final) := by
  dsimp only
  constructor
  · rw [execution_splice RP E (cutoff (k+1)) k d C c, prefix_cutoff]
  · exact execution_splice RP E (cutoff k) k d C c

end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.seek_resume
#print axioms ManySpend.CampaignSplice.seek_congr
#print axioms ManySpend.CampaignSplice.prefix_cutoff
#print axioms ManySpend.CampaignSplice.execution_splice
#print axioms ManySpend.CampaignSplice.adjacent_splice
