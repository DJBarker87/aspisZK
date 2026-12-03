import AspisRRRealComposition

/-! Witness game for the real-payment redirect statement.

The premise `SimulatedWitnessBound` of AspisRRRealStatement.lean bounds the
witness-exposure mass of EVERY budgeted campaign by one number `eps.witness b`.
A campaign is bounded in reads, submissions and calls, not in computation, so
for fixed derivations outside the modelled oracle that premise is false at any
small loss. This file replaces it by a CAMPAIGN-DEPENDENT defined quantity:
the success mass of an explicit adversary `witnessAdversary C extract` in the
game `WitnessGame` below, which is about the public statements alone (no proof
verification, no prover). See RR-REAL-WITNESS-GAME-RECORD.md.

Structural finding (TASK 2). The simulated log is NOT determined by the
statements of ALLOWED requests: `pcheckedCall` computes
`x := RP.base.publicOf d.family c r` before the `allowed` test and records it
in `.request i r x` and, for a refused request, in `.checked i x false`
(`simLog_records_refused_statement`). Neither field is visible to the campaign
(`visibleEntry` keeps `.called r` only) and no event used here reads them. The
proved replacement is equality after `scrub`, which overwrites exactly those two
fields by a fixed placeholder (`simLog_scrub_determined`).

No existing file is edited. No premise is discharged for any real provider. -/
set_option autoImplicit false
namespace AspisRR.RealWitnessGame
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

/-! ## 1. The game -/

/-- What the witness adversary receives from the draw: the oracle and the coins
the SIMULATED run consumes. Not the family, not the real prover's coins. -/
structure WView (Q A Seed : Type) where
  oracle : Q → A
  simSamplerCoins : Nat → Seed
  simCodeCoins : Nat → Seed
  ownCoins : Nat → Seed

def wview (d : Draw Secrets Q A Seed) : WView Q A Seed :=
  ⟨d.oracle, d.simSamplerCoins, d.simCodeCoins, d.ownCoins⟩

@[simp] theorem wview_oracle (d : Draw Secrets Q A Seed) : (wview d).oracle = d.oracle := rfl
@[simp] theorem wview_simSamplerCoins (d : Draw Secrets Q A Seed) :
    (wview d).simSamplerCoins = d.simSamplerCoins := rfl
@[simp] theorem wview_simCodeCoins (d : Draw Secrets Q A Seed) :
    (wview d).simCodeCoins = d.simCodeCoins := rfl
@[simp] theorem wview_ownCoins (d : Draw Secrets Q A Seed) : (wview d).ownCoins = d.ownCoins := rfl

/-- An adversary is an adaptive query tree: each node names a context and a
request; the answer is the public statement if the request is allowed, else
none. The leaf is a list of candidate (statement, witness) pairs. -/
abbrev WAdversary (Ctx Request Public Witness Q A Seed : Type) :=
  WView Q A Seed → Program (Ctx × Request) (Option Public) (List (Public × Witness))

section Game
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier)

/-- The public-statement oracle: `publicOf family c r` on allowed requests only. -/
def pubOracle (f : Secrets) (c : Ctx) (r : Request) : Option Public :=
  if @decide (P.allowed c r) (P.allowedDecidable c r) then some (P.publicOf f c r) else none

/-- Runs a query tree against an answer function; returns the leaf and the list
of statements actually handed out (the `some` answers), in order. -/
def qeval {R : Type} (O : Ctx → Request → Option Public) :
    Program (Ctx × Request) (Option Public) R → R × List Public
  | .done r => (r, [])
  | .ask q next =>
    let a := O q.1 q.2
    let z := qeval O (next a)
    (z.1, a.toList ++ z.2)

theorem qeval_bind_done {R S : Type} (O : Ctx → Request → Option Public)
    (p : Program (Ctx × Request) (Option Public) R) (g : R → S) :
    qeval O (p.bind fun z => .done (g z)) = (g (qeval O p).1, (qeval O p).2) := by
  induction p with
  | done r => rfl
  | ask q next ih => simp only [Program.bind, qeval, ih]

/-- Win: some candidate's statement parses to a statement that was NOT handed
out, shares a nullifier with one that WAS handed out, and the witness satisfies
the provider relation. -/
def WitnessWin (handed : List Public) (cands : List (Public × Witness)) : Prop :=
  ∃ x w s, (x, w) ∈ cands ∧ V.parse x = some s ∧ s ∉ handed.filterMap V.parse ∧
    (∃ u ∈ handed.filterMap V.parse, shares V s u) ∧ P.relation x w

/-- The game: the family is drawn by the same law; the adversary sees only
`wview d` and the answers of `pubOracle d.family` to its own queries. -/
def WitnessGame (adv : WAdversary Ctx Request Public Witness Q A Seed) (d : Draw Secrets Q A Seed) : Prop :=
  WitnessWin P V (qeval (pubOracle P d.family) (adv (wview d))).2
    (qeval (pubOracle P d.family) (adv (wview d))).1

noncomputable def witnessAdvantage (law : Law (Draw Secrets Q A Seed))
    (adv : WAdversary Ctx Request Public Witness Q A Seed) : ℚ :=
  law.mass (WitnessGame P V adv)

/-! ## 2. Scrubbing the two diagnostic statement fields -/

/-- Overwrite the statement recorded at a request and at a REFUSED check. -/
def scrub (x0 : Public) : Entry Public Request Publication Q A Ctx → Entry Public Request Publication Q A Ctx
  | .event (.request i r _) => .event (.request i r x0)
  | .event (.checked i _ false) => .event (.checked i x0 false)
  | e => e

theorem filterMap_map_inv {α β : Type} (g : α → α) (f : α → Option β) (h : ∀ e, f (g e) = f e)
    (l : List α) : (l.map g).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, h, ih]

theorem take_map_comm {α β : Type} (f : α → β) (l : List α) (n : Nat) :
    (l.map f).take n = (l.take n).map f := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n => rw [List.map_cons, List.take_succ_cons, List.take_succ_cons, List.map_cons, ih]

theorem hs_scrub (x0 : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (l.map (scrub x0)) = honestStatements l := by
  unfold honestStatements
  apply filterMap_map_inv
  intro e
  rcases e with ⟨o, q, a⟩ | ev
  · rfl
  · cases ev <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem ownBook_scrub (x0 : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    ownBook P V (l.map (scrub x0)) = ownBook P V l := by
  unfold ownBook
  apply filterMap_map_inv
  intro e
  rcases e with ⟨o, q, a⟩ | ev
  · rfl
  · cases ev <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem oracleTable_scrub (x0 : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    oracleTable (l.map (scrub x0)) = oracleTable l := by
  unfold oracleTable
  apply filterMap_map_inv
  intro e
  rcases e with ⟨o, q, a⟩ | ev
  · rfl
  · cases ev <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem visible_scrub (x0 : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    visible (l.map (scrub x0)) = visible l := by
  unfold visible
  apply filterMap_map_inv
  intro e
  rcases e with ⟨o, q, a⟩ | ev
  · rfl
  · cases ev <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem referenceView_scrub (x0 : Public) (l : List (Entry Public Request Publication Q A Ctx)) :
    referenceView (l.map (scrub x0)) = referenceView l := by
  unfold referenceView
  rw [hs_scrub, visible_scrub]

theorem scrub_eq_submitted (x0 : Public) (e : Entry Public Request Publication Q A Ctx) (j : Nat)
    (pub : Publication) (ok : Bool) :
    scrub x0 e = Entry.event (Event.submitted j pub ok) ↔ e = Entry.event (Event.submitted j pub ok) := by
  rcases e with ⟨o, q, a⟩ | ev
  · exact Iff.rfl
  · cases ev with
    | request i r x => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | checked i x b => cases b <;> exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | samplerStarts i => exact Iff.rfl
    | codeStarts i => exact Iff.rfl
    | replyReturned i rep dl => exact Iff.rfl
    | ownReply x rep => exact Iff.rfl
    | submitted j' p v => exact Iff.rfl
    | contextChanged c => exact Iff.rfl

theorem getElem?_scrub_submitted (x0 : Public) (L : List (Entry Public Request Publication Q A Ctx))
    (pos j : Nat) (pub : Publication) (ok : Bool) :
    (L.map (scrub x0))[pos]? = some (Entry.event (Event.submitted j pub ok)) ↔
      L[pos]? = some (Entry.event (Event.submitted j pub ok)) := by
  rw [List.getElem?_map]
  rcases L[pos]? with _ | e
  · simp
  · change some (scrub x0 e) = some (Entry.event (Event.submitted j pub ok)) ↔
      some e = some (Entry.event (Event.submitted j pub ok))
    rw [Option.some.injEq, Option.some.injEq]
    exact scrub_eq_submitted x0 e j pub ok

theorem exposure_scrub (x0 : Public)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) :
    WitnessExposure P V extract (L.map (scrub x0)) ↔ WitnessExposure P V extract L := by
  unfold WitnessExposure freshAt honestBook
  simp only [hs_scrub, take_map_comm, ownBook_scrub, oracleTable_scrub, getElem?_scrub_submitted]

/-! ## 3. Candidates and the exact event correspondence -/

open Classical in
/-- Every submission with an own-fresh statement and a successful table-only
extraction yields one candidate. The honest-book freshness and the nullifier
contact are checked by the GAME, not here. -/
noncomputable def candidates
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) : List (Public × Witness) :=
  (List.range log.length).filterMap fun pos =>
    match (log[pos]? : Option (Entry Public Request Publication Q A Ctx)) with
    | some (Entry.event (Event.submitted _ pub _)) =>
      if ∀ s, V.parse (P.publicationStatement pub) = some s → s ∉ ownBook P V (log.take pos) then
        (extract (oracleTable (log.take (pos+1))) pub).map fun w => (P.publicationStatement pub, w)
      else none
    | _ => none

theorem mem_candidates
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (log : List (Entry Public Request Publication Q A Ctx)) (x : Public) (w : Witness) :
    (x, w) ∈ candidates P V extract log ↔
      ∃ pos j pub ok, log[pos]? = some (Entry.event (Event.submitted j pub ok)) ∧
        (∀ s, V.parse (P.publicationStatement pub) = some s → s ∉ ownBook P V (log.take pos)) ∧
        extract (oracleTable (log.take (pos+1))) pub = some w ∧ x = P.publicationStatement pub := by
  unfold candidates
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨pos, -, h⟩
    split at h
    next j pub ok hL =>
      split at h
      next hfresh =>
        cases hx : extract (oracleTable (log.take (pos+1))) pub with
        | none => rw [hx] at h; cases h
        | some w' =>
          rw [hx] at h
          change some (P.publicationStatement pub, w') = some (x, w) at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨pos, j, pub, ok, hL, hfresh, hx, rfl⟩
      next => cases h
    next => cases h
  · rintro ⟨pos, j, pub, ok, hL, hfresh, hx, rfl⟩
    refine ⟨pos, (getElem?_eq_some_iff.mp hL).1, ?_⟩
    simp only [hL]
    rw [if_pos hfresh, hx]
    rfl

/-- On EVERY log: witness exposure iff the game's win condition on (honest
statements of the log, candidates of the log). -/
theorem exposure_iff_win
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) :
    WitnessExposure P V extract L ↔ WitnessWin P V (honestStatements L) (candidates P V extract L) := by
  constructor
  · rintro ⟨pos, j, pub, ok, s, w, hpos, hs, ⟨hf1, hf2⟩, hsh, hx, hrel⟩
    refine ⟨P.publicationStatement pub, w, s,
      (mem_candidates P V extract L _ _).mpr ⟨pos, j, pub, ok, hpos, ?_, hx, rfl⟩, hs, hf1, hsh, hrel⟩
    intro s' hs'
    rw [hs] at hs'
    cases hs'
    exact hf2
  · rintro ⟨x, w, s, hmem, hs, hf1, hsh, hrel⟩
    obtain ⟨pos, j, pub, ok, hpos, hfresh, hx, rfl⟩ := (mem_candidates P V extract L x w).mp hmem
    exact ⟨pos, j, pub, ok, s, w, hpos, hs, ⟨hf1, hfresh s hs⟩, hsh, hx, hrel⟩

/-! ## 4. Statement-free journal lemmas -/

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

@[simp] theorem scrub_request (x0 : Public) (i : Nat) (r : Request) (x : Public) :
    scrub (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) x0 (Entry.event (Event.request i r x)) =
      Entry.event (Event.request i r x0) := rfl
@[simp] theorem scrub_checked_false (x0 : Public) (i : Nat) (x : Public) :
    scrub (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) x0
      (Entry.event (Event.checked i x false)) = Entry.event (Event.checked i x0 false) := rfl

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
end Game

/-! ## 5. The reduction: the campaign against SIMULATED calls, as a query tree -/
section Reduction
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem hs_simPhaseCall (H : Q → A) (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (sc cc : Seed) (s : OracleState Q A) :
    honestStatements (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) = [] := by
  unfold simPhaseCall
  simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, entries_map_inr,
    hs_append, hs_samplerStarts, hs_codeStarts, hs_plift, List.append_nil]

/-- The fused interpreter of the all-simulated programmed game. It needs a
statement only at an ALLOWED call, and obtains it by a query. A refused call
records the placeholder `x0`. Real-prover coins, `witnessFor` and the family
are never read: the only draw input is `v`. -/
def qrun (v : WView Q A Seed) (x0 : Public) :
    Campaign Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
      OracleState Q A →
      Program (Ctx × Request) (Option Public) (PRun Public Request Publication Q A Ctx (Bool × Store × SimStore))
  | .stop b, _, st, ss, _, _, _, s => .done ⟨(b, st, ss), [], s⟩
  | .ask q next, c, st, ss, i, j, o, s =>
    (qrun v x0 (next (effective s.patches v.oracle q)) c
      (RP.base.observeRead q (effective s.patches v.oracle q) st)
      (RP.base.simObserveRead q (effective s.patches v.oracle q) ss) i j o
      { s with reads := (q, .requester) :: s.reads }).bind fun z =>
      .done ⟨z.result, .inl (.read .requester q (effective s.patches v.oracle q)) :: z.journal, z.final⟩
  | .call r deliver next, c, st, ss, i, j, o, s =>
    if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
      .ask (c, r) fun ans =>
        let x := ans.getD x0
        let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
        (qrun v x0 (next (if deliver then some t.result.1 else none)) c st t.result.2 (i+1) j o t.final).bind
          fun z => .done ⟨z.result, .inl (.event (.request i r x)) :: .inl (.event (.checked i x true)) ::
            (t.journal ++ (.inl (.event (.replyReturned i t.result.1 deliver)) :: z.journal)), z.final⟩
    else
      (qrun v x0 (next (if deliver then some none else none)) c st ss (i+1) j o s).bind fun z =>
        .done ⟨z.result, .inl (.event (.request i r x0)) :: .inl (.event (.checked i x0 false)) ::
          .inl (.event (.replyReturned i none deliver)) :: z.journal, z.final⟩
  | .prove x w next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (v.ownCoins o) else .done none) st ss)).runFrom v.oracle s
    (qrun v x0 (next t.result.1) c t.result.2.1 t.result.2.2 i j (o+1) t.final).bind fun z =>
      .done ⟨z.result, t.journal ++ (.inl (.event (.ownReply x t.result.1)) :: z.journal), z.final⟩
  | .submit code next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      v.oracle t.final
    (qrun v x0 (next u.result.1) c u.result.2.1 u.result.2.2 i (j+1) o u.final).bind fun z =>
      .done ⟨z.result, t.journal ++ (u.journal ++
        (.inl (.event (.submitted j t.result.1 u.result.1)) :: z.journal)), z.final⟩
  | .advance proposed next, c, st, ss, i, j, o, s =>
    (qrun v x0 next (E.contextStep c proposed) st ss i j o s).bind fun z =>
      .done ⟨z.result, .inl (.event (.contextChanged (E.contextStep c proposed))) :: z.journal, z.final⟩

/-- Correctness of the fused interpreter against the programmed simulated game,
answered by the TRUE public-statement oracle: same log up to `scrub`, and the
handed-out statements are exactly the honest statements of the simulated log. -/
theorem qrun_sim (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      (entries (qeval (pubOracle RP.base d.family) (qrun RP E (wview d) x0 C c st ss i j o s)).1.journal).map
          (scrub x0) =
        (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom d.oracle s).journal).map
          (scrub x0) ∧
      (qeval (pubOracle RP.base d.family) (qrun RP E (wview d) x0 C c st ss i j o s)).2 =
        honestStatements (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom
          d.oracle s).journal) := by
  induction C with
  | stop b => intro c st ss i j o s; exact ⟨rfl, rfl⟩
  | ask q next ih =>
    intro c st ss i j o s
    simp only [qrun, pscheduled, qeval_bind_done, wview_oracle, entries_runFrom_read, entries_inl,
      List.map_cons, hs_read, ih, and_self]
  | call r deliver next ih =>
    intro c st ss i j o s
    cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
    | false =>
      have hF : ¬ (@decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) := by
        rw [hal]; exact Bool.false_ne_true
      simp only [qrun, pscheduled, pcheckedCall, if_neg hF, qeval_bind_done, PTrace.bind,
        PTrace.runFrom, entries_inl, List.map_cons, scrub_request, scrub_checked_false,
        hs_request, hs_checked_false, hs_reply, ih, and_self]
    | true =>
      have hO : pubOracle RP.base d.family c r = some (RP.base.publicOf d.family c r) := by
        unfold pubOracle; rw [hal]; rfl
      simp only [qrun, pscheduled, pcheckedCall, if_pos hal, qeval, hO, Option.getD_some,
        wview_oracle, wview_simSamplerCoins, wview_simCodeCoins, qeval_bind_done, PTrace.bind,
        PTrace.runFrom, runFrom_bind, entries_inl, entries_append, List.map_cons,
        List.map_append, List.append_nil, hs_request, hs_checked_true, hs_append, hs_simPhaseCall, hs_reply,
        List.nil_append, Option.toList_some, List.singleton_append, ih, and_self]
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [qrun, pscheduled, qeval_bind_done, wview_oracle, wview_ownCoins, runFrom_bind,
      PTrace.runFrom, entries_inl, entries_append, List.map_cons, List.map_append, hs_append,
      hs_external, hs_ownReply, List.nil_append, ih, and_self]
  | submit code next ih =>
    intro c st ss i j o s
    simp only [qrun, pscheduled, qeval_bind_done, wview_oracle, runFrom_bind,
      PTrace.runFrom, entries_inl, entries_append, List.map_cons, List.map_append, hs_append,
      hs_external, hs_submitted, List.nil_append, ih, and_self]
  | advance proposed next ih =>
    intro c st ss i j o s
    simp only [qrun, pscheduled, qeval_bind_done, PTrace.runFrom, entries_inl, List.map_cons,
      hs_context, ih, and_self]

variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx)

/-- The explicit reduction (b): the campaign run against the SIMULATED honest
calls, which need only the statements, then the extractor on every submission. -/
noncomputable def witnessAdversary (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    WAdversary Ctx Request Public Witness Q A Seed := fun v =>
  (qrun RP E v x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).bind fun z =>
    .done (candidates RP.base V extract (entries z.journal))

theorem simLog_factor (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    (entries (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal).map
        (scrub x0) = (simLog RP E ctx C d).map (scrub x0) ∧
      (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2 =
        honestStatements (simLog RP E ctx C d) :=
  qrun_sim RP E d x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

/-! ### TASK 2: what the simulated log depends on -/

/-- COUNTEREXAMPLE to the unscrubbed form: the first entry of the simulated log
of any call records `publicOf d.family ctx r`, allowed or not. -/
theorem simLog_call_head (d : Draw Secrets Q A Seed) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx) :
    (simLog RP E ctx (.call r deliver next) d).head? =
      some (Entry.event (Event.request 0 r (RP.base.publicOf d.family ctx r))) := rfl

/-- Two draws whose families differ ONLY at a refused request give different
simulated logs. With `¬ allowed ctx r`, they may agree on every allowed pair and
on all of `wview`, so "same allowed statements ⇒ same simulated log" is false
whenever such families exist. -/
theorem simLog_records_refused_statement (d1 d2 : Draw Secrets Q A Seed) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (_hrefused : ¬ RP.base.allowed ctx r)
    (hdiff : RP.base.publicOf d1.family ctx r ≠ RP.base.publicOf d2.family ctx r) :
    simLog RP E ctx (.call r deliver next) d1 ≠ simLog RP E ctx (.call r deliver next) d2 := by
  intro h
  have h' := congrArg List.head? h
  rw [simLog_call_head, simLog_call_head] at h'
  exact hdiff (by simpa using h')

omit [DecidableEq Q] in
theorem pubOracle_congr (f1 f2 : Secrets)
    (hpub : ∀ c r, RP.base.allowed c r → RP.base.publicOf f1 c r = RP.base.publicOf f2 c r) :
    pubOracle RP.base f1 = pubOracle RP.base f2 := by
  funext c r
  unfold pubOracle
  cases h : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
  | false => rfl
  | true => rw [hpub c r (@of_decide_eq_true _ (RP.base.allowedDecidable c r) h)]

/-- The proved structural lemma (scrubbed form): draws that agree on the oracle
and the simulated/own coins, and whose families give the same statement on
every ALLOWED request, give the same simulated log after `scrub`, the same
honest statements and the same reference view. -/
theorem simLog_scrub_determined (d1 d2 : Draw Secrets Q A Seed) (hv : wview d1 = wview d2)
    (hpub : ∀ c r, RP.base.allowed c r → RP.base.publicOf d1.family c r = RP.base.publicOf d2.family c r)
    (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx) :
    (simLog RP E ctx C d1).map (scrub x0) = (simLog RP E ctx C d2).map (scrub x0) ∧
      honestStatements (simLog RP E ctx C d1) = honestStatements (simLog RP E ctx C d2) ∧
      referenceView (simLog RP E ctx C d1) = referenceView (simLog RP E ctx C d2) := by
  obtain ⟨a1, b1⟩ := simLog_factor RP E ctx d1 x0 C
  obtain ⟨a2, b2⟩ := simLog_factor RP E ctx d2 x0 C
  rw [pubOracle_congr RP d1.family d2.family hpub, hv] at a1 b1
  have h1 : (simLog RP E ctx C d1).map (scrub x0) = (simLog RP E ctx C d2).map (scrub x0) :=
    a1.symm.trans a2
  refine ⟨h1, b1.symm.trans b2, ?_⟩
  rw [← referenceView_scrub x0 (simLog RP E ctx C d1), h1, referenceView_scrub]

/-! ### The event correspondence and the mass identity -/

theorem exposure_reduction (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    WitnessExposure RP.base V extract (simLog RP E ctx C d) ↔
      WitnessGame RP.base V (witnessAdversary RP E V ctx x0 C extract) d := by
  obtain ⟨h3, h4⟩ := simLog_factor RP E ctx d x0 C
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversary RP E V ctx x0 C extract (wview d)) =
      (candidates RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
       (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  have hhs : honestStatements (entries (qeval (pubOracle RP.base d.family)
        (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal) =
      honestStatements (simLog RP E ctx C d) := by
    rw [← hs_scrub x0, h3, hs_scrub]
  unfold WitnessGame
  rw [hq]
  dsimp only
  rw [h4, ← hhs, ← exposure_iff_win, ← exposure_scrub RP.base V x0 extract
    (entries (qeval (pubOracle RP.base d.family)
      (qrun RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
    h3, exposure_scrub]

variable (law : Law (Draw Secrets Q A Seed))

/-- TASK 2, the mass statement: EQUALITY, not only an inequality. -/
theorem witness_exposure_mass_eq (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A)) :
    law.mass (fun d => WitnessExposure RP.base V extract (simLog RP E ctx C d)) =
      witnessAdvantage RP.base V law (witnessAdversary RP E V ctx x0 C extract) := by
  unfold witnessAdvantage
  exact mass_congr law _ _ (fun d => exposure_reduction RP E V ctx d x0 C extract)

/-! ## 6. The new target and its proof from two premises -/

/-- (c) The repaired target: the witness term is the defined, CAMPAIGN-DEPENDENT
advantage of the explicit reduction; `eps.witness` does not occur. -/
noncomputable def RRRealWitnessTarget (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C →
    law.mass (fun d => Redirect RP.base V (realLog RP E ctx C d)) ≤
      eps.pole b * (residualCharge b (eps.extraReads b) + eps.simulation b + eps.programming b +
        witnessAdvantage RP.base V law (witnessAdversary RP E V ctx x0 C extract))

theorem rr_real_witness_composition (b : Budget) (eps : Losses)
    (extract : Extractor (Witness := Witness) (Publication := Publication) (Q := Q) (A := A))
    (x0 : Public)
    (hT : AugmentedTransport RP E ctx law b eps)
    (hX : SimulatedExtractionBound V RP E ctx law b eps extract) :
    RRRealWitnessTarget RP E V ctx law b eps extract x0 := by
  unfold RRRealWitnessTarget
  intro C hC
  unfold AugmentedTransport at hT
  unfold SimulatedExtractionBound at hX
  have hpole : 0 ≤ eps.pole b := pole_nonneg eps b
  have h1 := hT C hC (redirectView RP.base V)
  have hreal : law.mass (fun d => Redirect RP.base V (realLog RP E ctx C d)) =
      law.mass (fun d => redirectView RP.base V (referenceView (realLog RP E ctx C d))) :=
    mass_congr law _ _ (fun d => redirect_event_public_projection RP.base V _)
  have hsim : law.mass (fun d => Redirect RP.base V (simLog RP E ctx C d)) =
      law.mass (fun d => redirectView RP.base V (referenceView (simLog RP E ctx C d))) :=
    mass_congr law _ _ (fun d => redirect_event_public_projection RP.base V _)
  have hsplit := redirect_mass_split RP.base V extract law (simLog RP E ctx C)
  have hx := hX C hC
  have hw := witness_exposure_mass_eq RP E V ctx law x0 C extract
  have hsimT : law.mass (fun d => redirectView RP.base V (referenceView (simLog RP E ctx C d))) ≤
      residualCharge b (eps.extraReads b) +
        witnessAdvantage RP.base V law (witnessAdversary RP E V ctx x0 C extract) := by
    rw [← hsim, ← hw]; linarith
  rw [hreal]
  calc law.mass (fun d => redirectView RP.base V (referenceView (realLog RP E ctx C d)))
      ≤ eps.pole b * (law.mass (fun d => redirectView RP.base V (referenceView (simLog RP E ctx C d))) +
          eps.simulation b + eps.programming b) := h1
    _ ≤ eps.pole b * (residualCharge b (eps.extraReads b) +
          witnessAdvantage RP.base V law (witnessAdversary RP E V ctx x0 C extract) +
          eps.simulation b + eps.programming b) := by
        apply mul_le_mul_of_nonneg_left _ hpole
        linarith
    _ = eps.pole b * (residualCharge b (eps.extraReads b) + eps.simulation b + eps.programming b +
          witnessAdvantage RP.base V law (witnessAdversary RP E V ctx x0 C extract)) := by ring

end Reduction

#check @qrun_sim
#check @simLog_records_refused_statement
#check @simLog_scrub_determined
#check @exposure_iff_win
#check @exposure_reduction
#check @witness_exposure_mass_eq
#check @rr_real_witness_composition
#print axioms qrun_sim
#print axioms simLog_records_refused_statement
#print axioms simLog_scrub_determined
#print axioms exposure_iff_win
#print axioms exposure_reduction
#print axioms witness_exposure_mass_eq
#print axioms rr_real_witness_composition
end AspisRR.RealWitnessGame
