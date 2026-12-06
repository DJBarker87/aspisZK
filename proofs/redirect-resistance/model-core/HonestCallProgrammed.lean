import HonestCallComposition

/-! INTERFACE REVISION 2 (draft): a programmable simulated world.
Definitions, structural interpreter equations and the real-world identity only.
No probability bound and no security result.

* A simulator call returns, with its reply, the list of oracle points it
  programs. The interpreter keeps ONE programmed oracle for the whole
  execution: every later read, whatever its origin (requester, own prover,
  verifier of a submission, later calls' sampler/code, simulator phases),
  is answered from the accumulated installed patches before Draw.oracle.
* A patch for a point that was ALREADY READ by anyone, or that was ALREADY
  PATCHED, is never installed: the earlier answer stands and a dropped-patch
  record names the blocking reader or owner. These are the two named bad events.
* The real world is the original `game` embedded unchanged: `pscheduled_real`
  is a syntactic identity of traces and `pexecution_real` gives the original
  result and the original chronological log (origins, positions) with no
  auxiliary record.
The original interface files are not modified. -/
set_option autoImplicit false
namespace HonestCall.Rev2
open HonestCall

/-- Points a simulator call programs, as (address, answer), in its own order. -/
abbrev Patch (Q A : Type) := List (Q × A)

/-- Outcome of ONE attempted programmed point. Never a silent overwrite. -/
inductive PatchOutcome where
  | installed
  /-- The point was read earlier in this execution by `reader` (any origin). -/
  | readBefore (reader : Origin)
  /-- The point already carries an installed patch of call ordinal `owner`. -/
  | patchedBefore (owner : Nat)
  deriving DecidableEq

/-- Auxiliary journal records. They are semantic data of the execution, NOT
observations of the other party (Seen is computed from `entries` only). -/
inductive Aux (Q A : Type) where
  | patch (owner : Nat) (query : Q) (answer : A) (outcome : PatchOutcome)
  /-- A read answered from an installed patch of call ordinal `owner`. -/
  | patchedRead (origin : Origin) (query : Q) (owner : Nat)

inductive PTrace (Public Request Publication Q A Ctx R : Type) where
  | done : R → PTrace Public Request Publication Q A Ctx R
  | read : Origin → Q → (A → PTrace Public Request Publication Q A Ctx R) →
      PTrace Public Request Publication Q A Ctx R
  | mark : Event Public Request Publication Ctx → PTrace Public Request Publication Q A Ctx R →
      PTrace Public Request Publication Q A Ctx R
  /-- `program owner points next`: the programming step of call ordinal `owner`. -/
  | program : Nat → Patch Q A → PTrace Public Request Publication Q A Ctx R →
      PTrace Public Request Publication Q A Ctx R

variable {Public Request Publication Q A Ctx : Type}

def PTrace.bind {R S : Type} : PTrace Public Request Publication Q A Ctx R →
    (R → PTrace Public Request Publication Q A Ctx S) → PTrace Public Request Publication Q A Ctx S
  | .done r, f => f r
  | .read o q next, f => .read o q (fun a => (next a).bind f)
  | .mark e next, f => .mark e (next.bind f)
  | .program i p next, f => .program i p (next.bind f)

/-- The original trace, with no programming node. -/
def embed {R : Type} : Trace Public Request Publication Q A Ctx R → PTrace Public Request Publication Q A Ctx R
  | .done r => .done r
  | .read o q next => .read o q (fun a => embed (next a))
  | .mark e next => .mark e (embed next)

/-- Installed patches (address, answer, owner ordinal) and every read so far
(address, origin), most recent first. -/
structure OracleState (Q A : Type) where
  patches : List (Q × A × Nat)
  reads : List (Q × Origin)

def OracleState.empty : OracleState Q A := ⟨[], []⟩

section Lookup
variable [DecidableEq Q]

def findPatch : List (Q × A × Nat) → Q → Option (A × Nat)
  | [], _ => none
  | p :: rest, q => if p.1 = q then some p.2 else findPatch rest q

def findReader : List (Q × Origin) → Q → Option Origin
  | [], _ => none
  | p :: rest, q => if p.1 = q then some p.2 else findReader rest q

/-- The one programmed oracle: installed patch first, then Draw.oracle. -/
def effective (ps : List (Q × A × Nat)) (H : Q → A) (q : Q) : A :=
  match findPatch ps q with
  | some p => p.1
  | none => H q

def classify (s : OracleState Q A) (q : Q) : PatchOutcome :=
  match findReader s.reads q with
  | some o => .readBefore o
  | none => match findPatch s.patches q with
    | some p => .patchedBefore p.2
    | none => .installed

/-- Points are processed in order; a duplicate inside one patch list is a
patch-against-patch collision with its own owner. -/
def install (owner : Nat) : Patch Q A → OracleState Q A → OracleState Q A × List (Aux Q A)
  | [], s => (s, [])
  | (q, a) :: rest, s =>
    let outcome := classify s q
    let s' : OracleState Q A := match outcome with
      | .installed => { s with patches := (q, a, owner) :: s.patches }
      | _ => s
    let z := install owner rest s'
    (z.1, .patch owner q a outcome :: z.2)

end Lookup

/-- Chronological journal: the original entries interleaved with aux records. -/
structure PRun (Public Request Publication Q A Ctx R : Type) where
  result : R
  journal : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)
  final : OracleState Q A

def PTrace.runFrom [DecidableEq Q] {R : Type} (H : Q → A) :
    PTrace Public Request Publication Q A Ctx R → OracleState Q A →
    PRun Public Request Publication Q A Ctx R
  | .done r, s => ⟨r, [], s⟩
  | .read o q next, s =>
    let a := effective s.patches H q
    let z := (next a).runFrom H { s with reads := (q, o) :: s.reads }
    let hit : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) :=
      match findPatch s.patches q with
      | some p => [.inr (.patchedRead o q p.2)]
      | none => []
    ⟨z.result, .inl (.read o q a) :: (hit ++ z.journal), z.final⟩
  | .mark e next, s =>
    let z := next.runFrom H s
    ⟨z.result, .inl (.event e) :: z.journal, z.final⟩
  | .program owner p next, s =>
    let i := install owner p s
    let z := next.runFrom H i.1
    ⟨z.result, i.2.map Sum.inr ++ z.journal, z.final⟩

/-- The original-format log: every entry of the journal, in order. -/
def entries : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) →
    Log (Public := Public) (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)
  | [] => []
  | .inl e :: j => e :: entries j
  | .inr _ :: j => entries j

def auxOf : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) → List (Aux Q A)
  | [] => []
  | .inl _ :: j => auxOf j
  | .inr x :: j => x :: auxOf j

@[simp] theorem entries_nil : entries ([] : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) = [] := rfl
@[simp] theorem entries_inl (e : Entry Public Request Publication Q A Ctx)
    (j : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (.inl e :: j) = e :: entries j := rfl
@[simp] theorem entries_inr (x : Aux Q A) (j : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (.inr x :: j) = entries j := rfl

@[simp] theorem entries_append (j k : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (j ++ k) = entries j ++ entries k := by
  induction j with
  | nil => rfl
  | cons x j ih => cases x <;> simp [ih]

@[simp] theorem entries_map_inl (l : List (Entry Public Request Publication Q A Ctx)) :
    entries (l.map (Sum.inl (β := Aux Q A))) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih]

@[simp] theorem entries_map_inr (l : List (Aux Q A)) :
    entries (l.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih]

@[simp] theorem auxOf_map_inl (l : List (Entry Public Request Publication Q A Ctx)) :
    auxOf (l.map (Sum.inl (β := Aux Q A))) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih => simpa [auxOf] using ih

theorem runFrom_bind [DecidableEq Q] {R S : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (s : OracleState Q A) :
    (T.bind f).runFrom H s =
      let a := T.runFrom H s
      let b := (f a.result).runFrom H a.final
      ⟨b.result, a.journal ++ b.journal, b.final⟩ := by
  induction T generalizing s with
  | done r => rfl
  | read o q next ih => simp only [PTrace.bind, PTrace.runFrom, ih, List.cons_append, List.append_assoc]
  | mark e next ih => simp only [PTrace.bind, PTrace.runFrom, ih, List.cons_append]
  | program i p next ih => simp only [PTrace.bind, PTrace.runFrom, ih, List.append_assoc]

theorem embed_bind {R S : Type} (T : Trace Public Request Publication Q A Ctx R)
    (f : R → Trace Public Request Publication Q A Ctx S) :
    embed (T.bind f) = (embed T).bind (fun r => embed (f r)) := by
  induction T with
  | done r => rfl
  | read o q next ih => simp only [Trace.bind, embed, PTrace.bind, ih]
  | mark e next ih => simp only [Trace.bind, embed, PTrace.bind, ih]

/-- With no installed patch, an embedded original trace runs exactly as before:
same result, same entries (as left journal items), no aux record, still no patch. -/
theorem runFrom_embed [DecidableEq Q] {R : Type} (H : Q → A)
    (T : Trace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A), s.patches = [] →
      ((embed T).runFrom H s).result = (T.run H).1 ∧
      ((embed T).runFrom H s).journal = (T.run H).2.map Sum.inl ∧
      ((embed T).runFrom H s).final.patches = [] := by
  induction T with
  | done r => intro s hs; exact ⟨rfl, rfl, hs⟩
  | read o q next ih =>
    intro s hs
    have e : effective s.patches H q = H q := by simp [hs, effective, findPatch]
    have f : findPatch s.patches q = none := by simp [hs, findPatch]
    obtain ⟨h1, h2, h3⟩ := ih (H q) { s with reads := (q, o) :: s.reads } hs
    simp only [embed, PTrace.runFrom, Trace.run, e, f, h1, h2, h3, List.map_cons, List.nil_append,
      and_self]
  | mark e next ih =>
    intro s hs
    obtain ⟨h1, h2, h3⟩ := ih s hs
    simp only [embed, PTrace.runFrom, Trace.run, h1, h2, h3, List.map_cons, and_self]

theorem embed_facts [DecidableEq Q] {R : Type} (H : Q → A)
    (T : Trace Public Request Publication Q A Ctx R) (s : OracleState Q A) (hs : s.patches = []) :
    entries ((embed T).runFrom H s).journal = (T.run H).2 ∧
      ((embed T).runFrom H s).final.patches = [] := by
  obtain ⟨_, h2, h3⟩ := runFrom_embed H T s hs
  exact ⟨by rw [h2, entries_map_inl], h3⟩

/-! ## Revised provider and execution -/

/-- A programming simulator: its code phase returns the reply AND the points it
programs. Sampler and code read the one programmed oracle like everybody else. -/
structure ProgPhases (Public Request Publication Q A Ctx S Seed M : Type) where
  sampler : Nat → Ctx → Request → Public → S → Seed → Program Q A (M × S)
  code : Nat → Ctx → Request → Public → M → S → Seed →
    Program Q A ((Reply Publication × Patch Q A) × S)

/-- What the ORIGINAL interface does with the same simulator: patches discarded. -/
def ProgPhases.forget {S Seed M : Type} (F : ProgPhases Public Request Publication Q A Ctx S Seed M) :
    Phases Public Request Publication Q A Ctx S Seed M :=
  ⟨F.sampler, fun i c r x m st seed => (F.code i c r x m st seed).bind (fun z => .done (z.1.1, z.2))⟩

/-- `base.simulate` is NOT used by the revised world; `simulateP` replaces it.
`exposed pub` lists the points a publication makes public (for the Aspis
instance: the replay addresses that det62 programs). A larger list only
REMOVES events from the one-call charge, so it makes that obligation harder,
never easier; it cannot make the obligation vacuous. -/
structure ProgProvider (Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type) where
  base : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  simulateP : ProgPhases Public Request Publication Q A Ctx SimStore Seed SimSample
  exposed : Publication → List Q

/-- Optional coherence with an original provider: same simulator, patches dropped. -/
def ProgProvider.Coherent {Secrets Witness Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample) : Prop :=
  RP.base.simulate = RP.simulateP.forget

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

def plift {R : Type} (origin : Origin) (p : Program Q A R) : PTrace Public Request Publication Q A Ctx R :=
  embed (lift origin p)

/-- Simulated phases; the programming step is the last step of the call. -/
def simPhaseCall (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    PTrace Public Request Publication Q A Ctx (Reply Publication × SimStore) :=
  .mark (.samplerStarts i) ((plift (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).bind fun z =>
    .mark (.codeStarts i) ((plift (.simulator i .code) (RP.simulateP.code i c r x z.1 z.2 cc)).bind fun w =>
      .program i w.1.2 (.done (w.1.1, w.2))))

/-- Real: the ORIGINAL checkedCall, embedded. Simulated: same public check and
failure branch; the success branch runs the programming simulator. -/
def pcheckedCall (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) : PTrace Public Request Publication Q A Ctx (Reply Publication × Store × SimStore) :=
  match world with
  | .real => embed (checkedCall RP.base .real d i c r st ss)
  | .simulated =>
    let x := RP.base.publicOf d.family c r
    .mark (.request i r x) (if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
      .mark (.checked i x true) ((simPhaseCall RP i c r x ss (d.simSamplerCoins i) (d.simCodeCoins i)).bind
        (fun z => .done (z.1, st, z.2)))
      else .mark (.checked i x false) (.done (none, st, ss)))

/-- Scheduled revised game; the same campaign moves and counters as `scheduled`. -/
def pscheduled (E : Environment Public Witness Publication Q A Ctx Seed) (mode : Nat → World)
    (d : Draw Secrets Q A Seed) : Campaign Public Witness Request Publication Q A Ctx →
    Ctx → Store → SimStore → Nat → Nat → Nat →
    PTrace Public Request Publication Q A Ctx (Bool × Store × SimStore)
  | .stop b, _, st, ss, _, _, _ => .done (b, st, ss)
  | .ask q next, c, st, ss, i, j, o => .read .requester q (fun a =>
      pscheduled E mode d (next a) c (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss) i j o)
  | .call r deliver next, c, st, ss, i, j, o =>
      (pcheckedCall RP (mode i) d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (pscheduled E mode d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)
  | .prove x w next, c, st, ss, i, j, o =>
      (embed (external RP.base (.ownProver o) (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).bind fun z =>
          .mark (.ownReply x z.1) (pscheduled E mode d (next z.1) c z.2.1 z.2.2 i j (o+1))
  | .submit code next, c, st, ss, i, j, o =>
      (embed (external RP.base .requester code st ss)).bind fun z =>
        (embed (external RP.base (.verifier j) (E.verify z.1) z.2.1 z.2.2)).bind fun v =>
          .mark (.submitted j z.1 v.1) (pscheduled E mode d (next v.1) c v.2.1 v.2.2 i (j+1) o)
  | .advance proposed next, c, st, ss, i, j, o =>
      let c' := E.contextStep c proposed
      .mark (.contextChanged c') (pscheduled E mode d next c' st ss i j o)

def pscheduledExecution [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :=
  (pscheduled RP E mode d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty

def pexecution [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed) (world : World)
    (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  pscheduledExecution RP E (fun _ => world) c C d

/-! ## The real world is unchanged -/

/-- Trace identity: the revised all-real game IS the original real game. -/
theorem pscheduled_real (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    pscheduled RP E (fun _ => .real) d C c st ss i j o = embed (game RP.base E .real d C c st ss i j o) := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih => simp only [pscheduled, game, embed, ih]
  | call r deliver next ih => simp only [pscheduled, game, pcheckedCall, embed_bind, embed, ih]
  | prove x w next ih => simp only [pscheduled, game, embed_bind, embed, ih]
  | submit code next ih => simp only [pscheduled, game, embed_bind, embed, ih]
  | advance proposed next ih => simp only [pscheduled, game, embed, ih]

/-- Execution identity: same result, same chronological log (origins, events,
positions), and no auxiliary record at all. -/
theorem pexecution_real [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    (pexecution RP E .real c C d).result = (execution RP.base E .real c C d).1 ∧
    entries (pexecution RP E .real c C d).journal = (execution RP.base E .real c C d).2 ∧
    auxOf (pexecution RP E .real c C d).journal = [] := by
  obtain ⟨h1, h2, _⟩ := runFrom_embed d.oracle (game RP.base E .real d C c RP.base.initial RP.base.simInitial 0 0 0)
    OracleState.empty rfl
  unfold pexecution pscheduledExecution execution
  rw [pscheduled_real]
  exact ⟨h1, by rw [h2, entries_map_inl], by rw [h2, auxOf_map_inl]⟩

/-! ## High hybrid endpoint (structural, from the real reached-call count) -/

theorem pscheduled_cutoff_real [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (H : Q → A) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A), s.patches = [] →
    i + requestCount (entries ((pscheduled RP E (fun _ => .real) d C c st ss i j o).runFrom H s).journal) ≤ k →
    (pscheduled RP E (cutoff k) d C c st ss i j o).runFrom H s =
      (pscheduled RP E (fun _ => .real) d C c st ss i j o).runFrom H s := by
  induction C with
  | stop b => intro c st ss i j o s hs h; rfl
  | ask q next ih =>
    intro c st ss i j o s hs h
    have f : findPatch s.patches q = none := by simp [hs, findPatch]
    simp only [pscheduled, PTrace.runFrom, f, List.nil_append, entries_inl, requestCount_read] at h ⊢
    rw [ih (effective s.patches H q) c (RP.base.observeRead q (effective s.patches H q) st)
      (RP.base.simObserveRead q (effective s.patches H q) ss) i j o
      { s with reads := (q, .requester) :: s.reads } hs h]
  | call r deliver next ih =>
    intro c st ss i j o s hs h
    obtain ⟨he, hp⟩ := embed_facts H (checkedCall RP.base .real d i c r st ss) s hs
    simp only [pscheduled, pcheckedCall, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      requestCount_append, requestCount_event, he, requestCount_checked, Nat.zero_add] at h
    have hi : i < k := by omega
    simp only [pscheduled, cutoff, if_pos hi, pcheckedCall, runFrom_bind, PTrace.runFrom]
    generalize (embed (checkedCall RP.base .real d i c r st ss)).runFrom H s = z at hp h ⊢
    rw [ih (if deliver then some z.result.1 else none) c z.result.2.1 z.result.2.2 (i+1) j o
      z.final hp (by omega)]
  | prove x w next ih =>
    intro c st ss i j o s hs h
    obtain ⟨he, hp⟩ := embed_facts H (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss) s hs
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      requestCount_append, requestCount_event, he, requestCount_external, Nat.zero_add] at h
    simp only [pscheduled, runFrom_bind, PTrace.runFrom]
    generalize (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom H s = z at hp h ⊢
    rw [ih z.result.1 c z.result.2.1 z.result.2.2 i j (o+1) z.final hp (by omega)]
  | submit code next ih =>
    intro c st ss i j o s hs h
    obtain ⟨he, hp⟩ := embed_facts H (external RP.base .requester code st ss) s hs
    simp only [pscheduled, runFrom_bind, PTrace.runFrom] at h ⊢
    generalize (embed (external RP.base .requester code st ss)).runFrom H s = z at he hp h ⊢
    obtain ⟨he2, hp2⟩ := embed_facts H
      (external RP.base (.verifier j) (E.verify z.result.1) z.result.2.1 z.result.2.2) z.final hp
    generalize (embed (external RP.base (.verifier j) (E.verify z.result.1) z.result.2.1
      z.result.2.2)).runFrom H z.final = v at he2 hp2 h ⊢
    simp only [entries_append, entries_inl, requestCount_append, requestCount_event, he, he2,
      requestCount_external, Nat.zero_add] at h
    rw [ih v.result.1 c v.result.2.1 v.result.2.2 i (j+1) o v.final hp2 (by omega)]
  | advance proposed next ih =>
    intro c st ss i j o s hs h
    simp only [pscheduled, PTrace.runFrom, entries_inl, requestCount_event, Nat.zero_add] at h ⊢
    rw [ih (E.contextStep c proposed) st ss i j o s hs (by omega)]

#print axioms runFrom_bind
#print axioms runFrom_embed
#print axioms pscheduled_real
#print axioms pexecution_real
#print axioms pscheduled_cutoff_real
end HonestCall.Rev2
