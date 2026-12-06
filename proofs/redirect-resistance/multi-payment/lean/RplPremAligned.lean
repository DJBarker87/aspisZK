import RplPremStructural

/-! Local namespace port of campaign alignment at soundness pin 2d69ef36574.
Definition texts and generic journal proofs come from RealStatement,
RealWitnessGame, RealDelivered, RealAssemble. No publication carrier is changed.
SimulatorAligned and returns are reused from the existing identical copy. -/
set_option autoImplicit false
namespace ManySpend.RplPrem.Alignment
open HonestCall HonestCall.Rev2 AspisRR.RealDelivered
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}
structure PublicParser (Public Statement Nullifier : Type) where
  parse : Public → Option Statement
  nullifiers : Statement → List Nullifier
abbrev RunLog := Log (Public := Public) (Request := Request) (Publication := Publication)
  (Q := Q) (A := A) (Ctx := Ctx)
section Definitions
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)
def honestBook (log : RunLog (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : List Statement :=
  (honestStatements log).filterMap V.parse

def deliveredBook (vis : List (Seen Public Request Publication Q A Ctx)) : List Statement :=
  vis.filterMap fun
    | .reply (some pub) => V.parse (P.publicationStatement pub)
    | _ => none

def DeliveredAligned (log : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∀ u ∈ deliveredBook P V (visible log), u ∈ honestBook V log

end Definitions
section SimLog
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
def simLog (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  entries (pexecution RP E .simulated ctx C d).journal

end SimLog
section Helpers
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
theorem hs_read (o : Origin) (q : Q) (a : A) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.read o q a :: l) = honestStatements l := rfl
theorem hs_request (i : Nat) (r : Request) (x : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.request i r x) :: l) = honestStatements l := rfl
theorem hs_checked_true (i : Nat) (x : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.checked i x true) :: l) = x :: honestStatements l := rfl
theorem hs_checked_false (i : Nat) (x : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.checked i x false) :: l) = honestStatements l := rfl
theorem hs_samplerStarts (i : Nat) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.samplerStarts i) :: l) = honestStatements l := rfl
theorem hs_codeStarts (i : Nat) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.codeStarts i) :: l) = honestStatements l := rfl
theorem hs_reply (i : Nat) (rep : Reply Publication) (dl : Bool)
    (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.replyReturned i rep dl) :: l) = honestStatements l := rfl
theorem hs_ownReply (x : Public) (rep : Reply Publication) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.ownReply x rep) :: l) = honestStatements l := rfl
theorem hs_submitted (j : Nat) (pub : Publication) (v : Bool)
    (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.submitted j pub v) :: l) = honestStatements l := rfl
theorem hs_context (c : Ctx) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (Entry.event (Event.contextChanged c) :: l) = honestStatements l := rfl
theorem hs_append (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (l1 ++ l2) = honestStatements l1 ++ honestStatements l2 := by
  unfold honestStatements
  rw [List.filterMap_append]

section Journal
variable [DecidableEq Q]
theorem entries_runFrom_read {R : Type} (H : Q → A) (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    entries ((PTrace.read o q next).runFrom H s).journal =
      Entry.read o q (effective s.patches H q) ::
        entries ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal := by
  simp only [PTrace.runFrom]
  split <;> simp

theorem hs_plift {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ s : OracleState Q A,
      honestStatements (entries ((plift (Public := Public) (Request := Request)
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
    rw [e, hs_read]
    exact ih _ _

theorem hs_external {R : Type} (H : Q → A) (o : Origin) (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
      honestStatements (entries ((embed (external P o p st ss)).runFrom H s).journal) = [] := by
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
    rw [e, hs_read]
    exact ih _ _ _ _

end Journal
end Helpers
section Aligned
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
theorem hs_simPhaseCall (H : Q → A) (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (sc cc : Seed) (s : OracleState Q A) :
    honestStatements (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) = [] := by
  unfold simPhaseCall
  simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, entries_map_inr,
    hs_append, hs_samplerStarts, hs_codeStarts, hs_plift, List.append_nil]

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
section Campaign
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx)
variable (law : Law (Draw Secrets Q A Seed))
def SimDeliveredAlignedFor (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  ∀ d, d ∈ law.weights.map Prod.fst → DeliveredAligned RP.base V (simLog RP E ctx C d)
end Campaign
end ManySpend.RplPrem.Alignment
#print axioms ManySpend.RplPrem.Alignment.simLog_deliveredAligned

noncomputable section
open Classical
namespace ManySpend.RplPrem
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl


theorem hAligned (exposed : Wire → List Bytes)
    {Statement Nullifier : Type} (V : Alignment.PublicParser AspisRR.Public Statement Nullifier)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (law : Law (Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit) :
    Alignment.SimDeliveredAlignedFor (RP exposed) env V () law C := by
  intro d _
  exact Alignment.simLog_deliveredAligned (RP exposed) env V ()
    (ManySpend.Rpl.aspis_simulatorAligned pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed) C d
end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.hAligned
