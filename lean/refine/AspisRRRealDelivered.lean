import AspisRRRealWitnessGame
import HonestCallProgrammedComposition

/-! Redirect resistance over DELIVERED honest replies (statement repair).

`AugmentedTransport` (AspisRRRealStatement.lean) tests `referenceView log`,
whose first component `honestStatements log` contains the statements of
WITHHELD and refused calls. Those depend on the hidden family and are not in
the visible log, and the privacy lane's many-call theorem is additive and is
about the visible log only. This file restates the redirect event as a
predicate on the visible log, with contact and freshness against the statements
of DELIVERED successful honest replies, and takes as transport premise the
arbitrary-test form of the privacy lane's `RManyCallPrivacy` (copied unchanged
in HonestCallProgrammedComposition.lean).

Contact with a never-delivered honest statement (withheld, refused, or bottom)
is NOT covered here. No existing file is edited. No premise is discharged for
any real provider. See RR-REAL-DELIVERED-RECORD.md. -/
set_option autoImplicit false
namespace AspisRR.RealDelivered
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

/-! ## 1. Events on the visible log -/
section Events
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

/-- (a) Statements of DELIVERED successful honest replies, read from the whole
visible log. A delivered bottom (`.reply none`) adds nothing. The statement is
the one the publication carries (`publicationStatement`), not `publicOf`. -/
def deliveredBook (vis : List (Seen Public Request Publication Q A Ctx)) : List Statement :=
  vis.filterMap fun
    | .reply (some pub) => V.parse (P.publicationStatement pub)
    | _ => none

/-- (b) The redirect event over delivered replies, a predicate on the visible
log: an accepted submission whose statement `s` is not in the delivered book,
not among the campaign's own successful prove replies before it, and shares a
nullifier with some delivered statement. -/
def RedirectDelivered (vis : List (Seen Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s,
    vis[k]? = some (.verdict pub true) ∧
    V.parse (P.publicationStatement pub) = some s ∧
    s ∉ deliveredBook P V vis ∧ s ∉ seenOwnBook P V (vis.take k) ∧
    ∃ u ∈ deliveredBook P V vis, shares V s u

/-- (d) event: accepted, delivered-fresh and own-fresh, and the table-only
extractor returns no valid witness. No nullifier-contact condition. The
freshness is LARGER than `freshAt`: `s` may equal a withheld/refused statement. -/
def FreshExtractionFailureDelivered
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ pos j pub s,
    log[pos]? = some (.event (.submitted j pub true)) ∧
    V.parse (P.publicationStatement pub) = some s ∧
    s ∉ deliveredBook P V (visible log) ∧ s ∉ ownBook P V (log.take pos) ∧
    ¬ ∃ w, extract (oracleTable (log.take (pos+1))) pub = some w ∧
      P.relation (P.publicationStatement pub) w

/-- (e) Win with the freshness clause REMOVED: any candidate whose statement
shares a nullifier with a handed-out statement and whose witness is valid. -/
def WitnessWinAny (handed : List Public) (cands : List (Public × Witness)) : Prop :=
  ∃ x w s, (x, w) ∈ cands ∧ V.parse x = some s ∧
    (∃ u ∈ handed.filterMap V.parse, shares V s u) ∧ P.relation x w

def WitnessGameAny (adv : WAdversary Ctx Request Public Witness Q A Seed) (d : Draw Secrets Q A Seed) : Prop :=
  WitnessWinAny P V (qeval (pubOracle P d.family) (adv (wview d))).2
    (qeval (pubOracle P d.family) (adv (wview d))).1

noncomputable def witnessAdvantageAny (law : Law (Draw Secrets Q A Seed))
    (adv : WAdversary Ctx Request Public Witness Q A Seed) : ℚ :=
  law.mass (WitnessGameAny P V adv)

/-- Log-level alignment: every delivered statement is an honest (checked,
allowed) statement of the same log. -/
def DeliveredAligned (log : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∀ u ∈ deliveredBook P V (visible log), u ∈ honestBook V log

/-! ## 2. (i) The split on every log -/

theorem delivered_split
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (hal : DeliveredAligned P V L) :
    RedirectDelivered P V (visible L) →
      FreshExtractionFailureDelivered P V extract L ∨
        WitnessWinAny P V (honestStatements L) (candidates P V extract L) := by
  rintro ⟨k, pub, s, hk, hs, hf1, hf2, u, hu, hsh⟩
  obtain ⟨pos, x, hx, hvx, htake⟩ := filterMap_getElem?_inv visibleEntry L k _ hk
  obtain ⟨j, rfl⟩ := visibleEntry_verdict x pub true hvx
  have hown : s ∉ ownBook P V (L.take pos) := by
    rw [ownBook_eq_seen P V (L.take pos)]
    show s ∉ seenOwnBook P V ((L.take pos).filterMap visibleEntry)
    rw [htake]
    exact hf2
  by_cases hx' : ∃ w, extract (oracleTable (L.take (pos+1))) pub = some w ∧
      P.relation (P.publicationStatement pub) w
  · obtain ⟨w, hw, hr⟩ := hx'
    refine Or.inr ⟨P.publicationStatement pub, w, s,
      (mem_candidates P V extract L _ _).mpr ⟨pos, j, pub, true, hx, ?_, hw, rfl⟩, hs,
      ⟨u, hal u hu, hsh⟩, hr⟩
    intro s' hs'
    rw [hs] at hs'
    cases hs'
    exact hown
  · exact Or.inl ⟨pos, j, pub, s, hx, hs, hf1, hown, hx'⟩

theorem mem_candidates_scrub (x0 : Public)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (x : Public) (w : Witness) :
    (x, w) ∈ candidates P V extract (L.map (scrub x0)) ↔ (x, w) ∈ candidates P V extract L := by
  rw [mem_candidates, mem_candidates]
  simp only [getElem?_scrub_submitted, take_map_comm, ownBook_scrub, oracleTable_scrub]

theorem winAny_scrub (x0 : Public) (handed : List Public)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) :
    WitnessWinAny P V handed (candidates P V extract (L.map (scrub x0))) ↔
      WitnessWinAny P V handed (candidates P V extract L) := by
  unfold WitnessWinAny
  simp only [mem_candidates_scrub]

end Events

/-! ## 3. Delivered statements of the simulated run -/
section Aligned

/-- `p` returns `v` for SOME answers to its queries. -/
def returns {Q A R : Type} : Program Q A R → R → Prop
  | .done r, v => r = v
  | .ask _ next, v => ∃ a, returns (next a) v

variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Statements carried by delivered successful honest replies, on the full log. -/
def replyStatements (log : List (Entry Public Request Publication Q A Ctx)) : List Public :=
  log.filterMap fun
    | .event (.replyReturned _ (some pub) true) => some (P.publicationStatement pub)
    | _ => none

theorem deliveredBook_visible (V : PublicParser Public Statement Nullifier)
    (log : List (Entry Public Request Publication Q A Ctx)) :
    deliveredBook P V (visible log) = (replyStatements P log).filterMap V.parse := by
  unfold deliveredBook replyStatements visible
  simp only [List.filterMap_filterMap]
  congr 1
  funext e
  rcases e with ⟨o, q, a⟩ | ev
  · cases o <;> rfl
  · cases ev with
    | replyReturned i r dl => cases r <;> cases dl <;> rfl
    | ownReply x r => rfl
    | request i r x => rfl
    | checked i x ok => rfl
    | samplerStarts i => rfl
    | codeStarts i => rfl
    | submitted j p w => rfl
    | contextChanged c => rfl

theorem rs_read (o : Origin) (q : Q) (a : A) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.read o q a :: l) = replyStatements P l := rfl
theorem rs_request (i : Nat) (r : Request) (x : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.request i r x) :: l) = replyStatements P l := rfl
theorem rs_checked (i : Nat) (x : Public) (b : Bool) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.checked i x b) :: l) = replyStatements P l := rfl
theorem rs_samplerStarts (i : Nat) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.samplerStarts i) :: l) = replyStatements P l := rfl
theorem rs_codeStarts (i : Nat) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.codeStarts i) :: l) = replyStatements P l := rfl
theorem rs_ownReply (x : Public) (rep : Reply Publication) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.ownReply x rep) :: l) = replyStatements P l := rfl
theorem rs_submitted (j : Nat) (pub : Publication) (v : Bool)
    (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.submitted j pub v) :: l) = replyStatements P l := rfl
theorem rs_context (c : Ctx) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.contextChanged c) :: l) = replyStatements P l := rfl
theorem rs_reply_none (i : Nat) (dl : Bool) (l : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (Entry.event (Event.replyReturned i none dl) :: l) = replyStatements P l := by
  cases dl <;> rfl
theorem rs_append (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    replyStatements P (l1 ++ l2) = replyStatements P l1 ++ replyStatements P l2 := by
  unfold replyStatements
  rw [List.filterMap_append]

theorem mem_rs_reply (i : Nat) (rep : Reply Publication) (dl : Bool) (y : Public)
    (l : List (Entry Public Request Publication Q A Ctx)) :
    y ∈ replyStatements P (Entry.event (Event.replyReturned i rep dl) :: l) →
      (∃ pub, rep = some pub ∧ y = P.publicationStatement pub) ∨ y ∈ replyStatements P l := by
  intro h
  cases rep with
  | none => rw [rs_reply_none] at h; exact Or.inr h
  | some pub =>
    cases dl with
    | false => exact Or.inr h
    | true =>
      change y ∈ P.publicationStatement pub :: replyStatements P l at h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl ⟨pub, rfl, h⟩
      · exact Or.inr h

section Journal
variable [DecidableEq Q]

theorem rs_plift {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ s : OracleState Q A,
      replyStatements P (entries ((plift (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal) = [] := by
  induction p with
  | done r => intro s; rfl
  | ask q next ih =>
    intro s
    have e : entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) o (.ask q next)).runFrom H s).journal =
        Entry.read o q (effective s.patches H q) ::
          entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
            (Ctx := Ctx) o (next (effective s.patches H q))).runFrom H
            { s with reads := (q, o) :: s.reads }).journal :=
      entries_runFrom_read H o q (fun a => plift o (next a)) s
    rw [e, rs_read]
    exact ih _ _

theorem rs_external {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
      replyStatements P (entries ((embed (external P o p st ss)).runFrom H s).journal) = [] := by
  induction p with
  | done r => intro st ss s; rfl
  | ask q next ih =>
    intro st ss s
    have e : entries ((embed (external P o (.ask q next) st ss)).runFrom H s).journal =
        Entry.read o q (effective s.patches H q) ::
          entries ((embed (external P o (next (effective s.patches H q))
            (P.observeRead q (effective s.patches H q) st)
            (P.simObserveRead q (effective s.patches H q) ss))).runFrom H
            { s with reads := (q, o) :: s.reads }).journal :=
      entries_runFrom_read H o q
        (fun a => embed (external P o (next a) (P.observeRead q a st) (P.simObserveRead q a ss))) s
    rw [e, rs_read]
    exact ih _ _ _ _

theorem plift_returns {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ s : OracleState Q A,
      returns p ((plift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) o p).runFrom H s).result := by
  induction p with
  | done r => intro s; rfl
  | ask q next ih =>
    intro s
    exact ⟨effective s.patches H q, ih _ _⟩

end Journal
end Aligned

section SimAligned
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Provider-level repair premise for (i): whenever the programming simulator
is run on an ALLOWED request with the statement `publicOf f c r`, any
successful reply it can return carries that statement. -/
def SimulatorAligned : Prop :=
  ∀ (f : Secrets) (i : Nat) (c : Ctx) (r : Request) (m : SimSample) (ss : SimStore) (seed : Seed)
    (pub : Publication) (patch : Patch Q A) (ss' : SimStore),
    RP.base.allowed c r →
    returns (RP.simulateP.code i c r (RP.base.publicOf f c r) m ss seed) ((some pub, patch), ss') →
      RP.base.publicationStatement pub = RP.base.publicOf f c r

theorem rs_simPhaseCall (H : Q → A) (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (sc cc : Seed) (s : OracleState Q A) :
    replyStatements RP.base (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) = [] := by
  unfold simPhaseCall
  simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, entries_map_inr,
    rs_append, rs_samplerStarts, rs_codeStarts, rs_plift, List.append_nil]

theorem simPhaseCall_result (H : Q → A) (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (sc cc : Seed) (s : OracleState Q A) :
    ((simPhaseCall RP i c r x ss sc cc).runFrom H s).result.1 =
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.simulator i .code)
        (RP.simulateP.code i c r x
          ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).result.1
          ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).result.2 cc)).runFrom H
        ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).final).result.1.1 := by
  unfold simPhaseCall
  simp only [PTrace.runFrom, runFrom_bind]

theorem simPhaseCall_aligned (hA : SimulatorAligned RP) (H : Q → A) (f : Secrets) (i : Nat) (c : Ctx)
    (r : Request) (ss : SimStore) (sc cc : Seed) (s : OracleState Q A) (hal : RP.base.allowed c r)
    (pub : Publication)
    (h : ((simPhaseCall RP i c r (RP.base.publicOf f c r) ss sc cc).runFrom H s).result.1 = some pub) :
    RP.base.publicationStatement pub = RP.base.publicOf f c r := by
  rw [simPhaseCall_result] at h
  generalize ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .sampler) (RP.simulateP.sampler i c r (RP.base.publicOf f c r) ss sc)).runFrom H s) = a at h
  have hr := plift_returns (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) H
    (.simulator i .code) (RP.simulateP.code i c r (RP.base.publicOf f c r) a.result.1 a.result.2 cc) a.final
  generalize ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .code) (RP.simulateP.code i c r (RP.base.publicOf f c r) a.result.1 a.result.2 cc)).runFrom
      H a.final).result = w at h hr
  obtain ⟨⟨rep, patch⟩, ss'⟩ := w
  dsimp only at h
  subst h
  exact hA f i c r a.result.1 a.result.2 cc pub patch ss' hal hr

/-- Every delivered successful reply of the all-simulated programmed run
carries an honest statement of the same run (under `SimulatorAligned`). -/
theorem sim_replies_aligned (hA : SimulatorAligned RP) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      ∀ y ∈ replyStatements RP.base
          (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom H s).journal),
        y ∈ honestStatements
          (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom H s).journal) := by
  induction C with
  | stop b => intro c st ss i j o s y hy; simp [pscheduled, PTrace.runFrom, replyStatements] at hy
  | ask q next ih =>
    intro c st ss i j o s y hy
    simp only [pscheduled, entries_runFrom_read, rs_read, hs_read] at hy ⊢
    exact ih _ _ _ _ _ _ _ _ y hy
  | call r deliver next ih =>
    intro c st ss i j o s y hy
    cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
    | false =>
      have hF : ¬ (@decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) := by
        rw [hal]; exact Bool.false_ne_true
      simp only [pscheduled, pcheckedCall, if_neg hF, PTrace.bind, PTrace.runFrom, entries_inl,
        rs_request, rs_checked, rs_reply_none, hs_request, hs_checked_false, hs_reply] at hy ⊢
      exact ih _ _ _ _ _ _ _ _ y hy
    | true =>
      have hal' : RP.base.allowed c r := @of_decide_eq_true _ (RP.base.allowedDecidable c r) hal
      simp only [pscheduled, pcheckedCall, if_pos hal, PTrace.bind, PTrace.runFrom, runFrom_bind,
        entries_inl, entries_append, rs_request, rs_checked, rs_append, rs_simPhaseCall,
        hs_request, hs_checked_true, hs_append, hs_simPhaseCall, hs_reply, List.nil_append] at hy ⊢
      rcases mem_rs_reply RP.base _ _ _ y _ hy with ⟨pub, hp, rfl⟩ | hy
      · exact List.mem_cons.mpr (Or.inl (simPhaseCall_aligned RP hA H d.family i c r ss _ _ s hal' pub hp))
      · exact List.mem_cons_of_mem _ (ih _ _ _ _ _ _ _ _ y hy)
  | prove x w next ih =>
    intro c st ss i j o s y hy
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_inl, entries_append,
      rs_append, rs_external, rs_ownReply, hs_append, hs_external, hs_ownReply, List.nil_append] at hy ⊢
    exact ih _ _ _ _ _ _ _ _ y hy
  | submit code next ih =>
    intro c st ss i j o s y hy
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_inl, entries_append,
      rs_append, rs_external, rs_submitted, hs_append, hs_external, hs_submitted, List.nil_append] at hy ⊢
    exact ih _ _ _ _ _ _ _ _ y hy
  | advance proposed next ih =>
    intro c st ss i j o s y hy
    simp only [pscheduled, PTrace.runFrom, entries_inl, rs_context, hs_context] at hy ⊢
    exact ih _ _ _ _ _ _ _ y hy

variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx)

theorem simLog_deliveredAligned (hA : SimulatorAligned RP) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) : DeliveredAligned RP.base V (simLog RP E ctx C d) := by
  intro u hu
  rw [deliveredBook_visible] at hu
  obtain ⟨y, hy, hpy⟩ := List.mem_filterMap.mp hu
  exact List.mem_filterMap.mpr ⟨y, sim_replies_aligned RP E hA d d.oracle C ctx RP.base.initial
    RP.base.simInitial 0 0 0 OracleState.empty y hy, hpy⟩

end SimAligned

/-! ## 4. The reduction to the freshness-free witness game -/
section Reduction
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx)

theorem winAny_reduction (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    WitnessWinAny RP.base V (honestStatements (simLog RP E ctx C d))
        (candidates RP.base V extract (simLog RP E ctx C d)) ↔
      WitnessGameAny RP.base V (witnessAdversary RP E V ctx x0 C extract) d := by
  obtain ⟨h3, h4⟩ := simLog_factor RP E ctx d x0 C
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversary RP E V ctx x0 C extract (wview d)) =
      (candidates RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
       (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  unfold WitnessGameAny
  rw [hq]
  dsimp only
  rw [h4, ← winAny_scrub RP.base V x0 _ extract
    (entries (qeval (pubOracle RP.base d.family)
      (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
    h3, winAny_scrub]

/-! ## 5. Premises and the composition -/
variable (law : Law (Draw Secrets Q A Seed))

/-- (c) PREMISE AWAITING THE PRIVACY LANE. The arbitrary-test strengthening of
`RManyCallPrivacy` (HonestCallProgrammedComposition.lean): same campaign-budget
hypotheses, same real `execution` and programmed simulated `pexecution`, same
`eps.bound b`, but for EVERY test on the observation (final bit, visible log).
Real side `observation`, simulated side `pobservation`: both have type
`Bool × List Seen`. Additive; no pole factor. -/
noncomputable def VisibleTransportPendingPrivacy (b : Budget) (eps : PrivacyTerms) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
      distributionDistance (law.mass (fun d => test (observation (execution RP.base E .real ctx C d))))
        (law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d)))) ≤ eps.bound b

/-- Sanity: the premise is a strengthening of the privacy lane's statement. -/
theorem rManyCall_of_visibleTransport (b : Budget) (eps : PrivacyTerms)
    (h : VisibleTransportPendingPrivacy RP E ctx law b eps) : RManyCallPrivacy RP E ctx law b eps := by
  intro C hr hs
  exact h C hr hs (fun z => z.1 = true)

/-- (d) Soundness-lane premise on the programmed simulated run. -/
noncomputable def SimulatedExtractionBoundDelivered (b : Budget) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    law.mass (fun d => FreshExtractionFailureDelivered RP.base V extract (simLog RP E ctx C d)) ≤
      residualCharge b (extraReads b)

/-- The smallest repair premise for (i): delivered statements of the simulated
run are honest statements of that run, on budgeted campaigns and support draws. -/
def SimDeliveredAligned (b : Budget) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    ∀ d, d ∈ law.weights.map Prod.fst → DeliveredAligned RP.base V (simLog RP E ctx C d)

theorem simDeliveredAligned_of_simulator (b : Budget) (hA : SimulatorAligned RP) :
    SimDeliveredAligned RP E V ctx law b :=
  fun C _ _ d _ => simLog_deliveredAligned RP E V ctx hA C d

noncomputable def RRDeliveredTarget (b : Budget) (eps : PrivacyTerms) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      residualCharge b (extraReads b) + eps.bound b +
        witnessAdvantageAny RP.base V law (witnessAdversary RP E V ctx x0 C extract)

theorem mass_mono_support {T : Type} (L : Law T) (e f : T → Prop)
    (h : ∀ t, t ∈ L.weights.map Prod.fst → e t → f t) : L.mass e ≤ L.mass f :=
  calc L.mass e = L.mass (fun t => e t ∧ t ∈ L.weights.map Prod.fst) :=
        mass_congr_support L _ _ (fun t ht => ⟨fun he => ⟨he, ht⟩, fun he => he.1⟩)
    _ ≤ L.mass f := mass_mono L _ _ (fun t he => h t he.2 he.1)

/-- (ii) The composition: additive, no pole factor. -/
theorem rr_delivered_composition (b : Budget) (eps : PrivacyTerms) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hX : SimulatedExtractionBoundDelivered RP E V ctx law b extraReads extract)
    (hA : SimDeliveredAligned RP E V ctx law b) :
    RRDeliveredTarget RP E V ctx law b eps extraReads extract x0 := by
  unfold RRDeliveredTarget
  intro C hr hs
  unfold VisibleTransportPendingPrivacy at hT
  unfold SimulatedExtractionBoundDelivered at hX
  have h1 := hT C hr hs (fun z => RedirectDelivered RP.base V z.2)
  have hd : law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) -
      law.mass (fun d => RedirectDelivered RP.base V (visible (simLog RP E ctx C d))) ≤ eps.bound b :=
    le_trans (le_max_left _ _) h1
  have hsplit : law.mass (fun d => RedirectDelivered RP.base V (visible (simLog RP E ctx C d))) ≤
      law.mass (fun d => FreshExtractionFailureDelivered RP.base V extract (simLog RP E ctx C d)) +
      law.mass (WitnessGameAny RP.base V (witnessAdversary RP E V ctx x0 C extract)) := by
    refine le_trans (mass_mono_support law _
      (fun d => FreshExtractionFailureDelivered RP.base V extract (simLog RP E ctx C d) ∨
        WitnessGameAny RP.base V (witnessAdversary RP E V ctx x0 C extract) d) ?_)
      (mass_or_le law _ _)
    intro d hd hR
    rcases delivered_split RP.base V extract (simLog RP E ctx C d) (hA C hr hs d hd) hR with h | h
    · exact Or.inl h
    · exact Or.inr ((winAny_reduction RP E V ctx d x0 C extract).mp h)
  have hx := hX C hr hs
  unfold witnessAdvantageAny
  linarith

/-- (ii') The same with the provider-level `SimulatorAligned`. -/
theorem rr_delivered_composition_aligned (b : Budget) (eps : PrivacyTerms) (extraReads : Budget → Nat)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hX : SimulatedExtractionBoundDelivered RP E V ctx law b extraReads extract)
    (hA : SimulatorAligned RP) :
    RRDeliveredTarget RP E V ctx law b eps extraReads extract x0 :=
  rr_delivered_composition RP E V ctx law b eps extraReads extract x0 hT hX
    (simDeliveredAligned_of_simulator RP E V ctx law b hA)

/-! ## 6. The transport premise from the privacy lane's own open obligations -/

theorem phybrid_high_obs (b : Budget) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hb : CampaignBudget RP.base E ctx law b .real C) (d : Draw Secrets Q A Seed)
    (hd : d ∈ law.weights.map Prod.fst) :
    pobservation (pscheduledExecution RP E (cutoff b.calls) ctx C d) =
      observation (execution RP.base E .real ctx C d) := by
  have hreal := pexecution_real RP E ctx C d
  have hcount : 0 + requestCount (entries (pexecution RP E .real ctx C d).journal) ≤ b.calls := by
    rw [hreal.2.1, Nat.zero_add, requestCount_positions]
    exact (hb d hd).2.2
  have he := pscheduled_cutoff_real RP E d d.oracle b.calls C ctx RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty rfl hcount
  unfold pobservation observation pscheduledExecution
  rw [he]
  exact congrArg₂ Prod.mk (congrArg Prod.fst hreal.1) (congrArg visible hreal.2.1)

/-- The privacy lane's telescope, for an ARBITRARY test on (bit, visible log). -/
theorem visibleTransport_reached {K : Type} (keyOf : Draw Secrets Q A Seed → Nat → K)
    (loss : Request → Nat → ℚ) (one : ROneCallObligationReal RP E ctx law keyOf loss)
    (shared cross prog keys : Budget → ℚ) (reuse : PReuseBound RP E ctx law keyOf shared cross prog keys)
    (b : Budget) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hr : CampaignBudget RP.base E ctx law b .real C) (hs : PCampaignBudget RP E ctx law b .simulated C)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    distributionDistance (law.mass (fun d => test (observation (execution RP.base E .real ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d)))) ≤
    sumCalls (plocalCharge RP E ctx law loss C) b.calls + shared b + cross b + prog b + keys b := by
  let p := fun i => law.mass (fun d => test (pobservation (pscheduledExecution RP E (cutoff i) ctx C d)))
  have step : ∀ i, i < b.calls → distributionDistance (p i) (p (i+1)) ≤
      plocalCharge RP E ctx law loss C i + psharedCharge RP E ctx law C i + pcrossCharge RP E ctx law C i +
        pprogCharge RP E ctx law C i + pkeyCharge RP E ctx law keyOf C i := by
    intro i _
    have h := one C i test
    dsimp only at h
    simpa only [distributionDistance, max_comm, p, plocalCharge, psharedCharge,
      pcrossCharge, pprogCharge, pkeyCharge] using h
  have chain := distance_chain p (fun i => plocalCharge RP E ctx law loss C i +
    psharedCharge RP E ctx law C i + pcrossCharge RP E ctx law C i + pprogCharge RP E ctx law C i +
    pkeyCharge RP E ctx law keyOf C i) b.calls step
  have sums : ∀ n, sumCalls (fun i => plocalCharge RP E ctx law loss C i + psharedCharge RP E ctx law C i +
      pcrossCharge RP E ctx law C i + pprogCharge RP E ctx law C i + pkeyCharge RP E ctx law keyOf C i) n =
      sumCalls (plocalCharge RP E ctx law loss C) n + sumCalls (psharedCharge RP E ctx law C) n +
      sumCalls (pcrossCharge RP E ctx law C) n + sumCalls (pprogCharge RP E ctx law C) n +
      sumCalls (pkeyCharge RP E ctx law keyOf C) n := by
    intro n
    induction n with
    | zero => simp [sumCalls]
    | succ n ih => simp only [sumCalls, ih]; linarith
  rw [sums] at chain
  have high : p b.calls = law.mass (fun d => test (observation (execution RP.base E .real ctx C d))) := by
    apply mass_congr_support
    intro d hd
    rw [phybrid_high_obs RP E ctx law b C hr d hd]
  have low : p 0 = law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d))) := by
    simp only [p, pexecution, hybrid_low_endpoint]
  rw [high, low] at chain
  have bounds := reuse b C hr hs
  unfold distributionDistance at chain ⊢
  rw [max_comm] at chain
  linarith [bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2]

/-- `VisibleTransportPendingPrivacy` follows from the privacy lane's OWN open
premises (one-call obligation, reached-charge bound, reuse bound), with their
`pcomposedTerms`. No new privacy obligation is introduced by the test form. -/
theorem visibleTransport_of_oneCall {K : Type} (keyOf : Draw Secrets Q A Seed → Nat → K)
    (loss : Request → Nat → ℚ) (one : ROneCallObligation RP E ctx law keyOf loss)
    (base shared cross prog keys : Budget → ℚ)
    (charges : PReachedChargeBound RP E ctx law loss base)
    (reuse : PReuseBound RP E ctx law keyOf shared cross prog keys) (b : Budget) :
    VisibleTransportPendingPrivacy RP E ctx law b (pcomposedTerms base shared cross prog keys) := by
  intro C hr hs test
  have h := visibleTransport_reached RP E ctx law keyOf loss (rOneCall_real RP E ctx law keyOf loss one)
    shared cross prog keys reuse b C hr hs test
  have hc := charges b C hr hs
  simp only [PrivacyTerms.bound, pcomposedTerms]
  linarith

end Reduction

/-! ## 7. (iii) Relation to `Redirect`, and counterexamples -/
section Relation
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

/-- When the two books have the same members, the events coincide. -/
theorem redirect_iff_delivered (L : List (Entry Public Request Publication Q A Ctx))
    (hbooks : ∀ u, u ∈ deliveredBook P V (visible L) ↔ u ∈ honestBook V L) :
    Redirect P V L ↔ RedirectDelivered P V (visible L) := by
  rw [redirect_event_public_projection P V L]
  constructor
  · rintro ⟨k, pub, s, hk, hs, hf1, hf2, u, hu, hsh⟩
    exact ⟨k, pub, s, hk, hs, fun h => hf1 ((hbooks s).mp h), hf2, u, (hbooks u).mpr hu, hsh⟩
  · rintro ⟨k, pub, s, hk, hs, hf1, hf2, u, hu, hsh⟩
    exact ⟨k, pub, s, hk, hs, fun h => hf1 ((hbooks s).mpr h), hf2, u, (hbooks u).mp hu, hsh⟩

/-- Log for direction Redirect ⇏ RedirectDelivered: one call, its successful
reply WITHHELD, then an accepted submission contacting it. -/
def logWithheld (r : Request) (x : Public) (p0 pub : Publication) :
    List (Entry Public Request Publication Q A Ctx) :=
  [.event (.request 0 r x), .event (.checked 0 x true), .event (.replyReturned 0 (some p0) false),
   .event (.submitted 0 pub true)]

theorem redirect_not_delivered (r : Request) (x : Public) (p0 pub : Publication) (u s : Statement)
    (hx : V.parse x = some u) (hs : V.parse (P.publicationStatement pub) = some s)
    (hne : s ≠ u) (hsh : shares V s u) :
    Redirect P V (logWithheld (Q := Q) (A := A) (Ctx := Ctx) r x p0 pub) ∧
      ¬ RedirectDelivered P V (visible (logWithheld (Q := Q) (A := A) (Ctx := Ctx) r x p0 pub)) := by
  have hb : honestBook V (logWithheld (Q := Q) (A := A) (Ctx := Ctx) r x p0 pub) = [u] := by
    show [x].filterMap V.parse = [u]
    simp [hx]
  have hvis : visible (logWithheld (Q := Q) (A := A) (Ctx := Ctx) r x p0 pub) =
      [.called r, .verdict pub true] := rfl
  constructor
  · refine ⟨3, 0, pub, s, rfl, hs, ⟨?_, ?_⟩, u, ?_, hsh⟩
    · rw [hb]; simpa using hne
    · show s ∉ ([] : List Statement)
      simp
    · rw [hb]; simp
  · rw [hvis]
    rintro ⟨k, pub', s', hk, hs', hf1, hf2, u', hu', hsh'⟩
    exact absurd hu' (by show u' ∉ ([] : List Statement); simp)

/-- Log for direction RedirectDelivered ⇏ Redirect: two honest payments of the
same note; the first reply is delivered, the second WITHHELD; the campaign
submits the withheld statement itself. -/
def logSameNote (r : Request) (x1 x2 : Public) (p1 p2 pub : Publication) :
    List (Entry Public Request Publication Q A Ctx) :=
  [.event (.request 0 r x1), .event (.checked 0 x1 true), .event (.replyReturned 0 (some p1) true),
   .event (.request 1 r x2), .event (.checked 1 x2 true), .event (.replyReturned 1 (some p2) false),
   .event (.submitted 0 pub true)]

theorem delivered_not_redirect (r : Request) (x1 x2 : Public) (p1 p2 pub : Publication) (u1 u2 : Statement)
    (h1 : V.parse x1 = some u1) (hp1 : P.publicationStatement p1 = x1) (h2 : V.parse x2 = some u2)
    (hs : V.parse (P.publicationStatement pub) = some u2) (hne : u2 ≠ u1) (hsh : shares V u2 u1) :
    RedirectDelivered P V (visible (logSameNote (Q := Q) (A := A) (Ctx := Ctx) r x1 x2 p1 p2 pub)) ∧
      ¬ Redirect P V (logSameNote (Q := Q) (A := A) (Ctx := Ctx) r x1 x2 p1 p2 pub) := by
  have hvis : visible (logSameNote (Q := Q) (A := A) (Ctx := Ctx) r x1 x2 p1 p2 pub) =
      [.called r, .reply (some p1), .called r, .verdict pub true] := rfl
  have hdb : deliveredBook P V [Seen.called (Public := Public) (Publication := Publication) (Q := Q) (A := A)
      (Ctx := Ctx) r, .reply (some p1), .called r, .verdict pub true] = [u1] := by
    show [P.publicationStatement p1].filterMap V.parse = [u1]
    simp [hp1, h1]
  have hb : honestBook V (logSameNote (Q := Q) (A := A) (Ctx := Ctx) r x1 x2 p1 p2 pub) = [u1, u2] := by
    show [x1, x2].filterMap V.parse = [u1, u2]
    simp [h1, h2]
  constructor
  · rw [hvis]
    refine ⟨3, pub, u2, rfl, hs, ?_, ?_, u1, ?_, hsh⟩
    · rw [hdb]; simpa using hne
    · show u2 ∉ ([] : List Statement)
      simp
    · rw [hdb]; simp
  · rintro ⟨pos, j, pub', s', hpos, hs', ⟨hf1, _⟩, _⟩
    have hpub : pub' = pub := by
      rcases pos with _ | _ | _ | _ | _ | _ | _ | pos <;> simp [logSameNote] at hpos
      obtain ⟨_, h⟩ := hpos
      exact h.symm
    subst hpub
    rw [hs] at hs'
    cases hs'
    rw [hb] at hf1
    exact hf1 (by simp)

/-- Log for the failure of (i) WITHOUT alignment: a delivered reply whose
publication carries a statement that is not the honest statement. This is the
shape of the simulated log of `call r true (fun _ => submit (.done pub) ...)`
for a simulator whose code makes no reads and returns `some pd`. -/
def logMisaligned (r : Request) (x : Public) (pd pub : Publication) :
    List (Entry Public Request Publication Q A Ctx) :=
  [.event (.request 0 r x), .event (.checked 0 x true), .event (.samplerStarts 0),
   .event (.codeStarts 0), .event (.replyReturned 0 (some pd) true), .event (.submitted 0 pub true)]

theorem split_fails_misaligned
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (r : Request) (x : Public) (pd pub : Publication) (ux ud s : Statement) (w : Witness)
    (hx : V.parse x = some ux) (hd : V.parse (P.publicationStatement pd) = some ud)
    (hs : V.parse (P.publicationStatement pub) = some s) (hne : s ≠ ud) (hsh : shares V s ud)
    (hnsh : ¬ shares V s ux) (hext : extract [] pub = some w) (hrel : P.relation (P.publicationStatement pub) w) :
    RedirectDelivered P V (visible (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub)) ∧
      ¬ FreshExtractionFailureDelivered P V extract (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub) ∧
      ¬ WitnessWinAny P V (honestStatements (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub))
        (candidates P V extract (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub)) := by
  have hvis : visible (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub) =
      [.called r, .reply (some pd), .verdict pub true] := rfl
  have hdb : deliveredBook P V [Seen.called (Public := Public) (Publication := Publication) (Q := Q) (A := A)
      (Ctx := Ctx) r, .reply (some pd), .verdict pub true] = [ud] := by
    show [P.publicationStatement pd].filterMap V.parse = [ud]
    simp [hd]
  have hhs : honestStatements (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub) = [x] := rfl
  have hsub : ∀ pos j pub' ok,
      (logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub)[pos]? =
        some (Entry.event (Event.submitted j pub' ok)) → pos = 5 ∧ pub' = pub := by
    intro pos j pub' ok hpos
    rcases pos with _ | _ | _ | _ | _ | _ | pos <;> simp [logMisaligned] at hpos
    refine ⟨rfl, ?_⟩
    obtain ⟨_, h, _⟩ := hpos
    exact h.symm
  have htab : oracleTable ((logMisaligned (Q := Q) (A := A) (Ctx := Ctx) r x pd pub).take (5+1)) = [] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hvis]
    refine ⟨2, pub, s, rfl, hs, ?_, ?_, ud, ?_, hsh⟩
    · rw [hdb]; simpa using hne
    · show s ∉ ([] : List Statement)
      simp
    · rw [hdb]; simp
  · rintro ⟨pos, j, pub', s', hpos, _, _, _, hno⟩
    obtain ⟨rfl, rfl⟩ := hsub pos j pub' true hpos
    exact hno ⟨w, by rw [htab]; exact hext, hrel⟩
  · rintro ⟨x', w', s', hmem, hs', ⟨u', hu', hsh'⟩, _⟩
    obtain ⟨pos, j, pub', ok, hpos, _, _, rfl⟩ := (mem_candidates P V extract _ x' w').mp hmem
    obtain ⟨rfl, rfl⟩ := hsub pos j pub' ok hpos
    rw [hs] at hs'
    cases hs'
    rw [hhs] at hu'
    simp [hx] at hu'
    subst hu'
    exact hnsh hsh'

end Relation

#check @delivered_split
#check @winAny_reduction
#check @sim_replies_aligned
#check @simLog_deliveredAligned
#check @rManyCall_of_visibleTransport
#check @rr_delivered_composition
#check @rr_delivered_composition_aligned
#check @visibleTransport_reached
#check @visibleTransport_of_oneCall
#check @redirect_iff_delivered
#check @redirect_not_delivered
#check @delivered_not_redirect
#check @split_fails_misaligned
#print axioms delivered_split
#print axioms winAny_reduction
#print axioms sim_replies_aligned
#print axioms simLog_deliveredAligned
#print axioms rManyCall_of_visibleTransport
#print axioms rr_delivered_composition
#print axioms rr_delivered_composition_aligned
#print axioms visibleTransport_reached
#print axioms visibleTransport_of_oneCall
#print axioms redirect_iff_delivered
#print axioms redirect_not_delivered
#print axioms delivered_not_redirect
#print axioms split_fails_misaligned
end AspisRR.RealDelivered
