import AspisRRBlitzEventPointwise

/-! The diagnostic checked-true book is reconstructible from the fixed family
and visible request/context sequence, in every scheduled programmed execution. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AspisRR.BlitzEvent
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  (f : Secrets)

private def rebuild (c : Ctx) (L : List (Entry Public Request Publication Q A Ctx)) :=
  requestedStatements P f c (visible L)

private theorem rebuild_read (c : Ctx) (o : Origin) (q : Q) (a : A)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    rebuild P f c (.read o q a :: L) = rebuild P f c L := by
  cases o <;> rfl

private theorem rebuild_reply (c : Ctx) (i : Nat) (rep : HonestCall.Reply Publication) (dl : Bool)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    rebuild P f c (.event (.replyReturned i rep dl) :: L) = rebuild P f c L := by
  cases dl <;> rfl

private theorem rebuild_own (c : Ctx) (x : Public) (rep : HonestCall.Reply Publication)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    rebuild P f c (.event (.ownReply x rep) :: L) = rebuild P f c L := rfl

private theorem rebuild_submit (c : Ctx) (i : Nat) (pub : Publication) (b : Bool)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    rebuild P f c (.event (.submitted i pub b) :: L) = rebuild P f c L := rfl

private theorem rebuild_sampler (c : Ctx) (i : Nat)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    rebuild P f c (.event (.samplerStarts i) :: L) = rebuild P f c L := rfl

private theorem rebuild_code (c : Ctx) (i : Nat)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    rebuild P f c (.event (.codeStarts i) :: L) = rebuild P f c L := rfl

section Journal
variable [DecidableEq Q]

private theorem rebuild_plift {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ (s : OracleState Q A) (c : Ctx) (tail : List (Entry Public Request Publication Q A Ctx)),
    rebuild P f c (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).runFrom H s).journal ++ tail) = rebuild P f c tail := by
  induction p with
  | done r => intros; rfl
  | ask q next ih =>
    intro s c tail
    change rebuild P f c (entries ((PTrace.read o q
      (fun a => plift o (next a))).runFrom H s).journal ++ tail) = _
    rw [entries_runFrom_read, List.cons_append, rebuild_read]
    exact ih _ _ _ _

private theorem rebuild_external {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (c : Ctx)
      (tail : List (Entry Public Request Publication Q A Ctx)),
    rebuild P f c (entries ((embed (external P o p st ss)).runFrom H s).journal ++ tail) =
      rebuild P f c tail := by
  induction p with
  | done r => intros; rfl
  | ask q next ih =>
    intro st ss s c tail
    change rebuild P f c (entries ((PTrace.read o q (fun a =>
      embed (external P o (next a) (P.observeRead q a st) (P.simObserveRead q a ss)))).runFrom H s).journal ++ tail) = _
    rw [entries_runFrom_read, List.cons_append, rebuild_read]
    exact ih _ _ _ _ _ _

private theorem embed_lift_eq {R : Type} (o : Origin) (p : Program Q A R) :
    (embed (lift o p) : PTrace Public Request Publication Q A Ctx R) = plift o p := rfl

private theorem real_phase_summary (H : Q → A) (i : Nat) (c : Ctx) (r : Request)
    (x : Public) (st : Store) (sc cc : Seed) (s : OracleState Q A) :
    honestStatements (entries ((embed (phaseCall (P.honest f) (.sampler i) (.code i)
      i c r x st sc cc)).runFrom H s).journal) = [] ∧
    ∀ tail, rebuild P f c (entries ((embed (phaseCall (P.honest f) (.sampler i) (.code i)
      i c r x st sc cc)).runFrom H s).journal ++ tail) = rebuild P f c tail := by
  constructor
  · simp only [phaseCall, embed, embed_bind, runFrom_bind, PTrace.runFrom, entries_inl,
      entries_append, hs_append, hs_samplerStarts, hs_codeStarts, Provider.honest,
      embed_lift_eq, hs_plift, List.append_nil]
  · intro tail
    simp only [phaseCall, embed, embed_bind, runFrom_bind, PTrace.runFrom, entries_inl,
      entries_append, List.cons_append, List.append_assoc, Provider.honest, embed_lift_eq,
      rebuild_sampler, rebuild_code, rebuild_plift]

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

private theorem sim_phase_rebuild (H : Q → A) (i : Nat) (c : Ctx) (r : Request)
    (x : Public) (ss : SimStore) (sc cc : Seed) (s : OracleState Q A)
    (tail : List (Entry Public Request Publication Q A Ctx)) :
    rebuild RP.base f c (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal ++ tail) =
      rebuild RP.base f c tail := by
  simp only [simPhaseCall, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
    entries_map_inr, entries_nil, List.nil_append, List.cons_append, List.append_assoc,
    rebuild_sampler, rebuild_code, rebuild_plift]

private theorem checked_summary (H : Q → A) (world : World) (d : Draw Secrets Q A Seed)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) (s : OracleState Q A) :
    let L := entries ((pcheckedCall RP world d i c r st ss).runFrom H s).journal
    let book := if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r)
      then [RP.base.publicOf d.family c r] else []
    honestStatements L = book ∧
      ∀ tail, rebuild RP.base d.family c (L ++ tail) = book ++ rebuild RP.base d.family c tail := by
  cases world with
  | real =>
    cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
    | false =>
      simp [pcheckedCall, checkedCall, hal, embed, PTrace.runFrom, honestStatements,
        rebuild, visible, visibleEntry, requestedStatements, List.filterMap_cons]
    | true =>
      obtain ⟨hh, hb⟩ := real_phase_summary RP.base d.family H i c r
        (RP.base.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i) s
      simp only [pcheckedCall, checkedCall, hal, ite_true, embed, embed_bind,
        PTrace.runFrom, runFrom_bind, entries_inl, entries_append, hs_request, hs_checked_true,
        hs_append, List.append_nil]
      constructor
      · simp only [hh]
      · intro tail
        simp only [List.cons_append, List.append_assoc]
        change (if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
          RP.base.publicOf d.family c r :: rebuild RP.base d.family c (_ ++ tail)
          else rebuild RP.base d.family c (_ ++ tail)) = _
        rw [hal]
        exact congrArg (List.cons (RP.base.publicOf d.family c r)) (hb tail)
  | simulated =>
    cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
    | false =>
      simp [pcheckedCall, hal, PTrace.runFrom, honestStatements,
        rebuild, visible, visibleEntry, requestedStatements, List.filterMap_cons]
    | true =>
      simp only [pcheckedCall, hal, ite_true, PTrace.runFrom, runFrom_bind,
        entries_inl, entries_append, hs_request, hs_checked_true, hs_append, List.append_nil]
      constructor
      · simp only [hs_simPhaseCall]
      · intro tail
        simp only [List.cons_append, List.append_assoc]
        change (if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
          RP.base.publicOf d.family c r :: rebuild RP.base d.family c (_ ++ tail)
          else rebuild RP.base d.family c (_ ++ tail)) = _
        rw [hal]
        exact congrArg (List.cons (RP.base.publicOf d.family c r))
          (sim_phase_rebuild d.family RP H i c r (RP.base.publicOf d.family c r) ss
            (d.simSamplerCoins i) (d.simCodeCoins i) s tail)

/-- All schedules, draws, starts and oracles: no probabilistic or cryptographic
premise. Context changes are read from the visible log at their actual value. -/
theorem scheduled_reference_reconstruction
    (E : Environment Public Witness Publication Q A Ctx Seed) (mode : Nat → World)
    (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      honestStatements (entries ((pscheduled RP E mode d C c st ss i j o).runFrom H s).journal) =
      rebuild RP.base d.family c
        (entries ((pscheduled RP E mode d C c st ss i j o).runFrom H s).journal) := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intros
    rw [pscheduled, entries_runFrom_read, hs_read, rebuild_read]
    exact ih _ _ _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o s
    obtain ⟨hh, hb⟩ := checked_summary RP H (mode i) d i c r st ss s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      hs_append, hs_reply]
    rw [hh, hb, rebuild_reply, ih]
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      hs_append, hs_external, hs_ownReply, List.nil_append]
    rw [rebuild_external, rebuild_own, ih]
  | submit code next ih =>
    intro c st ss i j o s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      hs_append, hs_external, hs_submitted, List.nil_append, List.append_assoc]
    rw [rebuild_external, rebuild_external, rebuild_submit, ih]
  | advance proposed next ih =>
    intros
    simp only [pscheduled, PTrace.runFrom, entries_inl, hs_context]
    exact ih _ _ _ _ _ _ _

/-- ReferenceReconstruction is structural for the actual interpreters; it does
not remain an instance premise. It includes refused, bottom and withheld calls. -/
theorem reference_reconstruction
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ReferenceReconstruction RP E ctx C := by
  intro d
  constructor
  · have h := scheduled_reference_reconstruction RP E (fun _ => .real) d d.oracle C
      ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
    change honestStatements (entries (pexecution RP E .real ctx C d).journal) =
      rebuild RP.base d.family ctx (entries (pexecution RP E .real ctx C d).journal) at h
    rw [(pexecution_real RP E ctx C d).2.1] at h
    exact h
  · exact scheduled_reference_reconstruction RP E (fun _ => .simulated) d d.oracle C
      ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

/-- Family-dependent transport suffices without an extra reconstruction premise. -/
theorem reference_transport_of_family
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx) (eps : ℚ)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps) :
    ReferenceTransportFor RP E ctx law C eps :=
  family_visible_reference_transport RP E ctx law C eps hPrivacy (reference_reconstruction RP E ctx C)
end Journal

#check @scheduled_reference_reconstruction
#check @reference_reconstruction
#check @reference_transport_of_family
#print axioms scheduled_reference_reconstruction
#print axioms reference_reconstruction
#print axioms reference_transport_of_family
end AspisRR.BlitzEvent
