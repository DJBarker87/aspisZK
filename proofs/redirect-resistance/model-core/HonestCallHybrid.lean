import HonestCallExecutionLemmas
import Mathlib.Tactic.Linarith

/-! Model-level scheduled execution. First k calls are real; every later call
is simulated. Both persistent stores are carried without conversion: a call
updates only its own store, external reads update both. Dormant-store behavior
is covered by the contextual one-call obligation, never silently exchanged. -/
set_option autoImplicit false
namespace HonestCall
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

def scheduled (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed) : Campaign Public Witness Request Publication Q A Ctx →
    Ctx → Store → SimStore → Nat → Nat → Nat → Trace Public Request Publication Q A Ctx (Bool × Store × SimStore)
  | .stop b, _, st, ss, _, _, _ => .done (b, st, ss)
  | .ask q next, c, st, ss, i, j, o => .read .requester q (fun a =>
      scheduled E mode d (next a) c (P.observeRead q a st) (P.simObserveRead q a ss) i j o)
  | .call r deliver next, c, st, ss, i, j, o =>
      (checkedCall P (mode i) d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (scheduled E mode d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)
  | .prove x w next, c, st, ss, i, j, o =>
      (external P (.ownProver o) (if @decide (P.relation x w) (P.relationDecidable x w) then E.ownProve c x w (d.ownCoins o)
        else .done none) st ss).bind fun z => .mark (.ownReply x z.1)
          (scheduled E mode d (next z.1) c z.2.1 z.2.2 i j (o+1))
  | .submit code next, c, st, ss, i, j, o =>
      (external P .requester code st ss).bind fun z =>
        (external P (.verifier j) (E.verify z.1) z.2.1 z.2.2).bind fun v =>
          .mark (.submitted j z.1 v.1) (scheduled E mode d (next v.1) c v.2.1 v.2.2 i (j+1) o)
  | .advance proposed next, c, st, ss, i, j, o =>
      let c' := E.contextStep c proposed
      .mark (.contextChanged c') (scheduled E mode d next c' st ss i j o)


def cutoff (k : Nat) (i : Nat) : World := if i < k then .real else .simulated

def scheduledExecution (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  (scheduled P E mode d C c P.initial P.simInitial 0 0 0).run d.oracle

theorem scheduled_constant (E : Environment Public Witness Publication Q A Ctx Seed)
    (world : World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    scheduled P E (fun _ => world) d C c st ss i j o = game P E world d C c st ss i j o := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih => simp only [scheduled, game, ih]
  | call r deliver next ih => simp only [scheduled, game, ih]
  | prove x w next ih => simp only [scheduled, game, ih]
  | submit code next ih => simp only [scheduled, game, ih]
  | advance proposed next ih => simp only [scheduled, game, ih]

def requestCount (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Nat :=
  (log.filterMap fun | .event (.request _ _ _) => some () | _ => none).length

theorem requestCount_positions (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    requestCount log = (positions log (fun | .request _ _ _ => true | _ => false)).length := by
  have aux : ∀ (xs : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) (idx : Nat),
      (xs.zipIdx idx |>.filterMap (fun z => match z.1 with
        | .event (.request _ _ _) => some z.2 | _ => none)).length = requestCount xs := by
    intro xs
    induction xs with
    | nil => intro idx; rfl
    | cons e xs ih =>
      intro idx
      cases e with
      | read o q a => simpa [List.zipIdx_cons, requestCount] using ih (idx+1)
      | event e =>
        cases e <;> simp_all [List.zipIdx_cons, requestCount]
  rw [← aux log 0]
  unfold positions
  congr 2
  funext z
  rcases z with ⟨e, idx⟩
  cases e with
  | read o q a => rfl
  | event e => cases e <;> rfl

@[simp] theorem requestCount_nil : requestCount ([] : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) = 0 := rfl

@[simp] theorem requestCount_append (xs ys : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    requestCount (xs ++ ys) = requestCount xs + requestCount ys := by
  simp [requestCount, List.filterMap_append]

@[simp] theorem requestCount_read (o : Origin) (q : Q) (a : A)
    (xs : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    requestCount (.read o q a :: xs) = requestCount xs := rfl

@[simp] theorem requestCount_event (e : Event Public Request Publication Ctx)
    (xs : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    requestCount (.event e :: xs) =
      (match e with | .request _ _ _ => 1 | _ => 0) + requestCount xs := by
  cases e <;> simp [requestCount, Nat.add_comm]

@[simp] theorem requestCount_lift {R : Type} (H : Q → A) (origin : Origin) (code : Program Q A R) :
    requestCount ((lift origin code : Trace Public Request Publication Q A Ctx R).run H).2 = 0 := by
  induction code with
  | done r => rfl
  | ask q next ih => simpa [lift, Trace.run] using ih (H q)

@[simp] theorem requestCount_phase {S M : Type} (H : Q → A)
    (F : Phases Public Request Publication Q A Ctx S Seed M) (so co : Origin)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (st : S) (sc cc : Seed) :
    requestCount ((phaseCall F so co i c r x st sc cc).run H).2 = 0 := by
  simp [phaseCall, Trace.run, run_bind]

@[simp] theorem requestCount_checked (H : Q → A) (world : World) (d : Draw Secrets Q A Seed)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    requestCount ((checkedCall P world d i c r st ss).run H).2 = 1 := by
  cases world <;> simp [checkedCall, Trace.run, run_bind] <;> split <;> simp_all [Trace.run, run_bind]

@[simp] theorem requestCount_external {R : Type} (H : Q → A) (origin : Origin)
    (code : Program Q A R) (st : Store) (ss : SimStore) :
    requestCount ((external P origin code st ss).run H).2 = 0 := by
  induction code generalizing st ss with
  | done r => rfl
  | ask q next ih => simpa [external, Trace.run] using ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)

/-- No schedule endpoint assumption: the real execution's reached call budget
suffices. Up to its last reached call the scheduled run is literally the real run. -/
theorem scheduled_cutoff_real (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o k : Nat)
    (h : i + requestCount ((game P E .real d C c st ss i j o).run H).2 ≤ k) :
    (scheduled P E (cutoff k) d C c st ss i j o).run H =
      (game P E .real d C c st ss i j o).run H := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih =>
    simp only [game, Trace.run, requestCount_read] at h
    simp only [scheduled, game, Trace.run]
    rw [ih (H q) c (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss) i j o h]
  | call r deliver next ih =>
    simp only [game, run_bind, Trace.run, requestCount_append, requestCount_event,
      requestCount_checked] at h
    have hi : i < k := by omega
    simp only [scheduled, cutoff, if_pos hi, game, run_bind, Trace.run]
    rw [ih _ c _ _ (i+1) j o (by omega)]
  | prove x w next ih =>
    simp only [game, run_bind, Trace.run, requestCount_append, requestCount_event,
      requestCount_external] at h
    simp only [scheduled, game, run_bind, Trace.run]
    rw [ih _ c _ _ i j (o+1) (by omega)]
  | submit code next ih =>
    simp only [game, run_bind, Trace.run, requestCount_append, requestCount_event,
      requestCount_external] at h
    simp only [scheduled, game, run_bind, Trace.run]
    rw [ih _ c _ _ i (j+1) o (by omega)]
  | advance proposed next ih =>
    simp only [game, Trace.run, requestCount_event] at h
    simp only [scheduled, game, Trace.run]
    rw [ih _ st ss i j o (by omega)]

#print axioms scheduled_constant
#print axioms requestCount_positions
#print axioms requestCount_checked
#print axioms scheduled_cutoff_real
end HonestCall
