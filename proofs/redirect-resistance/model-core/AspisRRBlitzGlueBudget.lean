import AspisRRRealSwap

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealHidden AspisRR.RealSwap
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

section Count
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem quiet_requests {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    Quiet T → ∀ H s, requestCount (entries (T.runFrom H s).journal) = 0 := by
  induction T with
  | done r => intro _ H s; rfl
  | read o q next ih =>
    intro h H s
    simpa only [runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append, requestCount_read] using ih _ (h.2 _) H _
  | mark e next ih =>
    intro h H s
    have hn := ih h.2 H s
    cases e <;> simp_all [PTrace.runFrom, entries_inl, requestCount_event, visibleEntry, Quiet]
  | program i p next ih =>
    intro h H s
    simpa only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] using ih h H _

theorem external_requests {R : Type} (o : Origin) (code : Program Q A R) :
    ∀ st ss H s, requestCount (entries ((embed (external RP.base o code st ss)).runFrom H s).journal) = 0 := by
  induction code with
  | done r => intro st ss H s; rfl
  | ask q next ih =>
    intro st ss H s
    simpa only [external, embed, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append, requestCount_read] using ih _ _ _ H _

theorem checked_requests (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) :
    requestCount (entries ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal) = 1 := by
  have hz := quiet_requests (simPhaseCall RP i c r (RP.base.publicOf d.family c r) ss
    (d.simSamplerCoins i) (d.simCodeCoins i)) (quiet_simPhase RP _ _ _ _ _ _ _) H s
  simp only [pcheckedCall]
  split <;> simp [mark_journal, entries_inl, requestCount_event, runFrom_bind, entries_append, hz, PTrace.runFrom]

/-- CallsBelow bounds actual requests, including refused calls, for every draw and oracle. -/
theorem scheduled_requests (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (H : Q → A) (n : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o s, i ≤ n → CallsOK (fun k => k < n) C i →
      i + requestCount (entries ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) ≤ n := by
  induction C with
  | stop b => intro c st ss i j o s hi _; simpa [pscheduled, PTrace.runFrom, entries, requestCount] using hi
  | ask q next ih =>
    intro c st ss i j o s hi hc
    simpa only [pscheduled, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append, requestCount_read] using ih _ _ _ _ i j o _ hi (hc _)
  | call r deliver next ih =>
    intro c st ss i j o s _ hc
    have hlt : i < n := hc.1
    let a := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    have hn := ih (if deliver then some a.result.1 else none) c a.result.2.1 a.result.2.2
      (i+1) j o a.final (by omega) (hc.2 _)
    simpa only [pscheduled, runFrom_bind, mark_journal, entries_append, entries_inl,
      requestCount_append, requestCount_event, checked_requests, Nat.zero_add, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hn
  | prove x w next ih =>
    intro c st ss i j o s hi hc
    let a := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
      then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom H s
    have hn := ih a.result.1 c a.result.2.1 a.result.2.2 i j (o+1) a.final hi (hc _)
    simpa only [pscheduled, runFrom_bind, mark_journal, entries_append, entries_inl,
      requestCount_append, requestCount_event, external_requests, Nat.zero_add] using hn
  | submit code next ih =>
    intro c st ss i j o s hi hc
    let a := (embed (external RP.base .requester code st ss)).runFrom H s
    let b := (embed (external RP.base (.verifier j) (E.verify a.result.1) a.result.2.1 a.result.2.2)).runFrom H a.final
    have hn := ih b.result.1 c b.result.2.1 b.result.2.2 i (j+1) o b.final hi (hc _)
    simpa only [pscheduled, runFrom_bind, mark_journal, entries_append, entries_inl,
      requestCount_append, requestCount_event, external_requests, Nat.zero_add] using hn
  | advance proposed next ih =>
    intro c st ss i j o s hi hc
    simpa only [pscheduled, mark_journal, entries_inl, requestCount_event, Nat.zero_add]
      using ih _ st ss i j o s hi hc

theorem requests_of_callsBelow (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (n : Nat) (hC : CallsBelow n C)
    (d : Draw Secrets Q A Seed) : requestCount (entries (simJournal RP E ctx C d)) ≤ n := by
  simpa only [simJournal, pexecution, pscheduledExecution, Nat.zero_add] using scheduled_requests RP E d d.oracle n C ctx RP.base.initial
    RP.base.simInitial 0 0 0 OracleState.empty (Nat.zero_le _) hC

/-- The budget's submission counter is exactly subEvents. -/
theorem subEvents_positions (l : List (Entry Public Request Publication Q A Ctx)) :
    subEvents l = (positions l (fun | .submitted _ _ _ => true | _ => false)).length := by
  have aux : ∀ (xs : List (Entry Public Request Publication Q A Ctx)) (idx : Nat),
      (xs.zipIdx idx |>.filterMap (fun z => match z.1 with
        | .event (.submitted _ _ _) => some z.2 | _ => none)).length = subEvents xs := by
    intro xs
    induction xs with
    | nil => intro idx; rfl
    | cons e xs ih =>
      intro idx
      cases e with
      | read o q a => simpa [List.zipIdx_cons, subEvents] using ih (idx+1)
      | event e => cases e <;> simp_all [List.zipIdx_cons, subEvents, isSub, Nat.add_comm]
  rw [← aux l 0]
  unfold positions
  congr 2
  funext z
  rcases z with ⟨e, idx⟩
  cases e with
  | read o q a => rfl
  | event e => cases e <;> rfl

theorem budget_submissions (b : HonestCall.Budget) (l : List (Entry Public Request Publication Q A Ctx))
    (hb : Budgeted b l) : subEvents l ≤ b.submissions := by
  rw [subEvents_positions]; exact hb.2.1
end Count

end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.requests_of_callsBelow
#check @AspisRR.BlitzGlue.budget_submissions
#print axioms AspisRR.BlitzGlue.requests_of_callsBelow
#print axioms AspisRR.BlitzGlue.budget_submissions
end
