import AspisRRRealAssemble

/-! Branch B2 (`ShownReuseFailureC`), LAYER 1: a provider-level classification
of patch addresses and the three-way split of B2 by the kind of the shown
patch that the failing submission's verifier met. Generic over an arbitrary
`ProgProvider`; this file does NOT import the KS bridge or any lane closure.

* `ProviderClassified cls RP`: every output of every simulator code phase
  programs only addresses that `cls` sorts into `transcript`, `head` or `root`
  (over all oracle answers). It describes the provider, not the campaign.
* `patched_facts`: on the programmed simulated journal of ANY campaign, every
  read answered from a patch is at a classified address, and a verifier read
  answered from a patch satisfies whatever the verifier program guarantees for
  all of its asks (`AllAsk`). Proved by a structural invariant over the trace
  (`Good`) and over the interpreter (`good_run`).
* `shownReuse_split`, `shownReuse_mass`, `shownReuse_cmean`: B2 is contained in
  the union of the three kind branches, with the union bound in law mass and
  in the coin average.
* Head branch, generic in whether head points are shown: empty if the
  provider's `exposed` lists no head address (`head_unshown`; the head
  patches met are then in B3), and empty if the verifier never asks a head
  address (`head_unread`).

Record: docs/research/future-version/refine/RR-REAL-REUSE-RECORD.md.
No existing file is edited. Not a security result. -/
set_option autoImplicit false
namespace AspisRR.RealReuse
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-! ## 1. The classification premise -/
section Classification

/-- The three kinds of programmed point that the auxiliary provider installs. -/
inductive PatchKind where
  | transcript
  | head
  | root
  deriving DecidableEq

/-- `cls κ q`: address `q` is of kind `κ`. -/
abbrev Classification (Q : Type) := PatchKind → Q → Prop

def Classified (cls : Classification Q) (q : Q) : Prop := ∃ κ, cls κ q

/-- Every output leaf of an interface program satisfies `φ` (over all answers). -/
def AllOut {O : Type} (φ : O → Prop) : Program Q A O → Prop
  | .done o => φ o
  | .ask _ next => ∀ a, AllOut φ (next a)

/-- Every address an interface program can ask satisfies `V` (over all answers). -/
def AllAsk {O : Type} (V : Q → Prop) : Program Q A O → Prop
  | .done _ => True
  | .ask q next => V q ∧ ∀ a, AllAsk V (next a)

theorem allOut_ask_iff {O : Type} (φ : O → Prop) (q : Q) (next : A → Program Q A O) :
    AllOut φ (Program.ask q next) ↔ ∀ a, AllOut φ (next a) := Iff.rfl

theorem allAsk_ask_iff {O : Type} (V : Q → Prop) (q : Q) (next : A → Program Q A O) :
    AllAsk V (Program.ask q next) ↔ V q ∧ ∀ a, AllAsk V (next a) := Iff.rfl

theorem allOut_mono {O : Type} (φ ψ : O → Prop) (h : ∀ o, φ o → ψ o) :
    ∀ p : Program Q A O, AllOut φ p → AllOut ψ p
  | .done o, hp => h o hp
  | .ask q next, hp => (allOut_ask_iff ψ q next).2 fun a =>
      allOut_mono φ ψ h (next a) ((allOut_ask_iff φ q next).1 hp a)

theorem allAsk_mono {O : Type} (V W : Q → Prop) (h : ∀ q, V q → W q) :
    ∀ p : Program Q A O, AllAsk V p → AllAsk W p
  | .done _, _ => trivial
  | .ask q next, hp => (allAsk_ask_iff W q next).2
      ⟨h q ((allAsk_ask_iff V q next).1 hp).1, fun a =>
        allAsk_mono V W h (next a) (((allAsk_ask_iff V q next).1 hp).2 a)⟩

theorem allAsk_of {O : Type} (V : Q → Prop) (h : ∀ q, V q) : ∀ p : Program Q A O, AllAsk V p
  | .done _ => trivial
  | .ask q next => (allAsk_ask_iff V q next).2 ⟨h q, fun a => allAsk_of V h (next a)⟩

/-- THE PROVIDER-LEVEL CLASSIFICATION PREMISE. Every output of every code phase
(every ordinal, context, request, statement, sample, store, coins, and every
oracle answer) programs only addresses of one of the three kinds. It is a
statement about the provider's simulator; it does not mention any campaign. -/
def ProviderClassified (cls : Classification Q)
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample) :
    Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Public) (m : SimSample) (ss : SimStore) (cc : Seed),
    AllOut (fun w : (Reply Publication × Patch Q A) × SimStore => ∀ qa ∈ w.1.2, Classified cls qa.1)
      (RP.simulateP.code i c r x m ss cc)

/-- Satisfiability sanity check: a provider that programs nothing satisfies the
premise for every classification. -/
theorem providerClassified_of_empty (cls : Classification Q)
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (h : ∀ i c r x m ss cc, AllOut (fun w : (Reply Publication × Patch Q A) × SimStore => w.1.2 = [])
      (RP.simulateP.code i c r x m ss cc)) :
    ProviderClassified cls RP := fun i c r x m ss cc =>
  allOut_mono _ _ (fun w hw qa hq => by simp [hw] at hq) _ (h i c r x m ss cc)

end Classification

/-! ## 2. A structural invariant of programmed traces -/
section Invariant

/-- Every programmed point satisfies `P`; every read node satisfies `R`. -/
def Good (P : Q → Prop) (R : Origin → Q → Prop) {X : Type} :
    PTrace Public Request Publication Q A Ctx X → Prop
  | .done _ => True
  | .read o q next => R o q ∧ ∀ a, Good P R (next a)
  | .mark _ next => Good P R next
  | .program _ p next => (∀ qa ∈ p, P qa.1) ∧ Good P R next

/-- Every result leaf satisfies `φ`. -/
def TOut {X : Type} (φ : X → Prop) : PTrace Public Request Publication Q A Ctx X → Prop
  | .done r => φ r
  | .read _ _ next => ∀ a, TOut φ (next a)
  | .mark _ next => TOut φ next
  | .program _ _ next => TOut φ next

variable (P : Q → Prop) (R : Origin → Q → Prop)

theorem good_read_iff {X : Type} (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx X) :
    Good P R (PTrace.read o q next) ↔ R o q ∧ ∀ a, Good P R (next a) := Iff.rfl
theorem good_mark_iff {X : Type} (e : Event Public Request Publication Ctx)
    (next : PTrace Public Request Publication Q A Ctx X) :
    Good P R (PTrace.mark e next) ↔ Good P R next := Iff.rfl
theorem good_program_iff {X : Type} (i : Nat) (p : Patch Q A) (next : PTrace Public Request Publication Q A Ctx X) :
    Good P R (PTrace.program i p next) ↔ (∀ qa ∈ p, P qa.1) ∧ Good P R next := Iff.rfl
theorem good_done {X : Type} (x : X) : Good P R (PTrace.done x : PTrace Public Request Publication Q A Ctx X) :=
  trivial

theorem tout_read_iff {X : Type} (φ : X → Prop) (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx X) :
    TOut φ (PTrace.read o q next) ↔ ∀ a, TOut φ (next a) := Iff.rfl
theorem tout_mark_iff {X : Type} (φ : X → Prop) (e : Event Public Request Publication Ctx)
    (next : PTrace Public Request Publication Q A Ctx X) :
    TOut φ (PTrace.mark e next) ↔ TOut φ next := Iff.rfl
theorem tout_program_iff {X : Type} (φ : X → Prop) (i : Nat) (p : Patch Q A)
    (next : PTrace Public Request Publication Q A Ctx X) :
    TOut φ (PTrace.program i p next) ↔ TOut φ next := Iff.rfl

theorem tout_all {X : Type} (φ : X → Prop) (h : ∀ x, φ x) (T : PTrace Public Request Publication Q A Ctx X) :
    TOut φ T := by
  induction T with
  | done r => exact h r
  | read o q next ih => exact (tout_read_iff φ o q next).2 fun a => ih a
  | mark e next ih => exact (tout_mark_iff φ e next).2 ih
  | program i p next ih => exact (tout_program_iff φ i p next).2 ih

theorem good_bind {X Y : Type} (T : PTrace Public Request Publication Q A Ctx X)
    (f : X → PTrace Public Request Publication Q A Ctx Y)
    (hT : Good P R T) (hf : TOut (fun x => Good P R (f x)) T) : Good P R (T.bind f) := by
  induction T with
  | done r => exact hf
  | read o q next ih =>
    exact (good_read_iff P R o q _).2 ⟨((good_read_iff P R o q next).1 hT).1, fun a =>
      ih a (((good_read_iff P R o q next).1 hT).2 a) ((tout_read_iff _ o q next).1 hf a)⟩
  | mark e next ih =>
    exact (good_mark_iff P R e _).2 (ih ((good_mark_iff P R e next).1 hT) ((tout_mark_iff _ e next).1 hf))
  | program i p next ih =>
    exact (good_program_iff P R i p _).2 ⟨((good_program_iff P R i p next).1 hT).1,
      ih ((good_program_iff P R i p next).1 hT).2 ((tout_program_iff _ i p next).1 hf)⟩

theorem good_plift (o : Origin) (ho : ∀ q, R o q) {X : Type} (p : Program Q A X) :
    Good P R (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => trivial
  | ask q next ih => exact (good_read_iff P R o q _).2 ⟨ho q, fun a => ih a⟩

theorem tout_plift (o : Origin) {X : Type} (φ : X → Prop) (p : Program Q A X) (hp : AllOut φ p) :
    TOut φ (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => exact hp
  | ask q next ih => exact (tout_read_iff φ o q _).2 fun a => ih a ((allOut_ask_iff φ q next).1 hp a)

theorem good_ext (Pv : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) {X : Type} (p : Program Q A X) (hp : AllAsk (R o) p) :
    ∀ (st : Store) (ss : SimStore), Good P R (embed (external Pv o p st ss)) := by
  induction p with
  | done r => intro st ss; trivial
  | ask q next ih =>
    intro st ss
    exact (good_read_iff P R o q _).2 ⟨((allAsk_ask_iff (R o) q next).1 hp).1, fun a =>
      ih a (((allAsk_ask_iff (R o) q next).1 hp).2 a) _ _⟩

end Invariant

/-! ## 3. The interpreter preserves the invariant -/
section Run
variable [DecidableEq Q]

theorem findPatch_mem : ∀ (ps : List (Q × A × Nat)) (q : Q) (v : A × Nat),
    findPatch ps q = some v → ∃ e ∈ ps, e.1 = q
  | [], q, v, h => by simp [findPatch] at h
  | p :: rest, q, v, h => by
    simp only [findPatch] at h
    split_ifs at h with hp
    · exact ⟨p, List.mem_cons.2 (Or.inl rfl), hp⟩
    · obtain ⟨e, he, he'⟩ := findPatch_mem rest q v h
      exact ⟨e, List.mem_cons.2 (Or.inr he), he'⟩

theorem install_good (P : Q → Prop) (owner : Nat) : ∀ (p : Patch Q A) (s : OracleState Q A),
    (∀ qa ∈ p, P qa.1) → (∀ e ∈ s.patches, P e.1) →
      (∀ e ∈ (install owner p s).1.patches, P e.1) ∧
        ∀ o q k, Aux.patchedRead o q k ∉ (install owner p s).2
  | [], s, _, hs => ⟨hs, fun o q k h => by simp [install] at h⟩
  | (q, a) :: rest, s, hp, hs => by
    have hq : P q := hp (q, a) (List.mem_cons.2 (Or.inl rfl))
    have hr : ∀ qa ∈ rest, P qa.1 := fun qa h => hp qa (List.mem_cons.2 (Or.inr h))
    cases hc : classify s q with
    | installed =>
      have hs' : ∀ e ∈ ({ s with patches := (q, a, owner) :: s.patches } : OracleState Q A).patches, P e.1 := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hq
        · exact hs e he
      obtain ⟨h1, h2⟩ := install_good P owner rest _ hr hs'
      refine ⟨?_, ?_⟩
      · simp only [install, hc]; exact h1
      · intro o q' k h
        simp only [install, hc, List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact h2 o q' k h
    | readBefore r =>
      obtain ⟨h1, h2⟩ := install_good P owner rest s hr hs
      refine ⟨?_, ?_⟩
      · simp only [install, hc]; exact h1
      · intro o q' k h
        simp only [install, hc, List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact h2 o q' k h
    | patchedBefore k0 =>
      obtain ⟨h1, h2⟩ := install_good P owner rest s hr hs
      refine ⟨?_, ?_⟩
      · simp only [install, hc]; exact h1
      · intro o q' k h
        simp only [install, hc, List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact h2 o q' k h

/-- THE RUN LEMMA. On a trace whose programmed points satisfy `P` and whose read
nodes satisfy `R`, started from a state whose installed patches satisfy `P`,
every read answered from a patch is at a `P` address, and its read node
satisfies `R`. -/
theorem good_run (P : Q → Prop) (R : Origin → Q → Prop) (H : Q → A) {X : Type}
    (T : PTrace Public Request Publication Q A Ctx X) :
    ∀ s : OracleState Q A, Good P R T → (∀ e ∈ s.patches, P e.1) →
      ∀ o q k, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal → P q ∧ R o q := by
  induction T with
  | done r =>
    intro s _ _ o q k h
    simp [PTrace.runFrom, auxOf] at h
  | read o q next ih =>
    intro s hT hs o' q' k' h
    have hT' := (good_read_iff P R o q next).1 hT
    cases hf : findPatch s.patches q with
    | none =>
      simp only [PTrace.runFrom, hf, auxOf, List.nil_append] at h
      exact ih _ { s with reads := (q, o) :: s.reads } (hT'.2 _) hs o' q' k' h
    | some v =>
      simp only [PTrace.runFrom, hf, auxOf, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with h | h
      · cases h
        obtain ⟨e, he, heq⟩ := findPatch_mem s.patches q v hf
        exact ⟨heq ▸ hs e he, hT'.1⟩
      · exact ih _ { s with reads := (q, o) :: s.reads } (hT'.2 _) hs o' q' k' h
  | mark e next ih =>
    intro s hT hs o q k h
    simp only [PTrace.runFrom, auxOf] at h
    exact ih s ((good_mark_iff P R e next).1 hT) hs o q k h
  | program i p next ih =>
    intro s hT hs o q k h
    have hT' := (good_program_iff P R i p next).1 hT
    obtain ⟨h1, h2⟩ := install_good P i p s hT'.1 hs
    simp only [PTrace.runFrom, auxOf_append, auxOf_map_inr, List.mem_append] at h
    rcases h with h | h
    · exact absurd h (h2 o q k)
    · exact ih _ hT'.2 h1 o q k h

/-- The read predicate used for the verifier: reads of submission verifiers
satisfy `Vok`; every other origin is unconstrained. -/
abbrev verR (Vok : Q → Prop) (o : Origin) (q : Q) : Prop := ∀ j, o = .verifier j → Vok q

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem good_pchecked (cls : Classification Q) (Vok : Q → Prop) (hP : ProviderClassified cls RP)
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    Good (Classified cls) (verR Vok) (pcheckedCall RP .simulated d i c r st ss) := by
  have hsim : ∀ (ph : Phase) (q : Q), verR Vok (.simulator i ph) q := fun ph q j h => by cases h
  simp only [pcheckedCall]
  refine (good_mark_iff _ _ _ _).2 ?_
  split
  · refine (good_mark_iff _ _ _ _).2 (good_bind _ _ _ _ ?_ (tout_all _ (fun _ => trivial) _))
    simp only [simPhaseCall]
    refine (good_mark_iff _ _ _ _).2 (good_bind _ _ _ _ (good_plift _ _ _ (hsim .sampler) _)
      (tout_all _ (fun z => ?_) _))
    refine (good_mark_iff _ _ _ _).2 (good_bind _ _ _ _ (good_plift _ _ _ (hsim .code) _) ?_)
    refine tout_plift _ _ _ (allOut_mono _ _ (fun w hw => ?_) _ (hP i c r _ z.1 z.2 _))
    exact (good_program_iff _ _ _ _ _).2 ⟨hw, trivial⟩
  · exact (good_mark_iff _ _ _ _).2 trivial

theorem good_sched (cls : Classification Q) (Vok : Q → Prop) (hP : ProviderClassified cls RP)
    (hV : ∀ pub, AllAsk Vok (E.verify pub)) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      Good (Classified cls) (verR Vok) (pscheduled RP E (fun _ => .simulated) d C c st ss i j o) := by
  induction C with
  | stop b => intro c st ss i j o; simp only [pscheduled]; trivial
  | ask q next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    exact (good_read_iff _ _ _ _ _).2 ⟨(fun j' h => by cases h), fun a => ih a _ _ _ _ _ _⟩
  | call r deliver next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    refine good_bind _ _ _ _ (good_pchecked RP cls Vok hP d i c r st ss) (tout_all _ (fun z => ?_) _)
    exact (good_mark_iff _ _ _ _).2 (ih _ _ _ _ _ _ _)
  | prove x w next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    refine good_bind _ _ _ _ (good_ext _ _ RP.base (.ownProver o) _
      (allAsk_of _ (fun q j' h => by cases h) _) st ss) (tout_all _ (fun z => ?_) _)
    exact (good_mark_iff _ _ _ _).2 (ih _ _ _ _ _ _ _)
  | submit code next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    refine good_bind _ _ _ _ (good_ext _ _ RP.base .requester _
      (allAsk_of _ (fun q j' h => by cases h) _) st ss) (tout_all _ (fun z => ?_) _)
    refine good_bind _ _ _ _ (good_ext _ _ RP.base (.verifier j) _
      (allAsk_mono _ _ (fun q hq j' _ => hq) _ (hV _)) _ _) (tout_all _ (fun v => ?_) _)
    exact (good_mark_iff _ _ _ _).2 (ih _ _ _ _ _ _ _)
  | advance proposed next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    exact (good_mark_iff _ _ _ _).2 (ih _ _ _ _ _ _)

variable (ctx : Ctx)

/-- On the programmed simulated journal of ANY campaign: every read answered from
a patch is at a classified address; a verifier read answered from a patch is at
an address the verifier program may ask (`Vok`). -/
theorem patched_facts (cls : Classification Q) (Vok : Q → Prop) (hP : ProviderClassified cls RP)
    (hV : ∀ pub, AllAsk Vok (E.verify pub)) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (simJournal RP E ctx C d) → Classified cls q ∧ verR Vok o q :=
  good_run _ _ d.oracle _ OracleState.empty
    (good_sched RP E cls Vok hP hV d C ctx RP.base.initial RP.base.simInitial 0 0 0)
    (fun e he => by simp [OracleState.empty] at he)

theorem patched_classified (cls : Classification Q) (hP : ProviderClassified cls RP)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (simJournal RP E ctx C d) → Classified cls q :=
  fun o q k h => (patched_facts RP E ctx cls (fun _ => True) hP (fun _ => allAsk_of _ (fun _ => trivial) _)
    C d o q k h).1

end Run

/-! ## 4. The three branches of B2 and the split -/
section Branches
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
variable (cls : Classification Q)

/-- Submission `j`'s verifier read a patch point of kind `κ` that a delivered
reply shows. -/
def VerifierMeetsShownKind (κ : PatchKind) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ShownBy RP J k q ∧ cls κ q

/-- B2 restricted to shown patches of kind `κ`. -/
def ShownKindFailureC (κ : PatchKind) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAtC RP V Rel extract J pos j pub ∧ VerifierMeetsShownKind RP cls κ J j

/-- THE SPLIT. If every patch read of `J` is at a classified address, B2 lies in
the union of its transcript, head and root parts. -/
theorem shownReuse_split (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (hJ : ∀ o q k, Aux.patchedRead o q k ∈ auxOf J → Classified cls q) :
    ShownReuseFailureC RP V Rel extract J →
      ShownKindFailureC RP V Rel extract cls .transcript J ∨ ShownKindFailureC RP V Rel extract cls .head J ∨
        ShownKindFailureC RP V Rel extract cls .root J := by
  rintro ⟨pos, j, pub, hat, q, k, hm, hs⟩
  obtain ⟨κ, hκ⟩ := hJ _ q k hm
  cases κ with
  | transcript => exact Or.inl ⟨pos, j, pub, hat, q, k, hm, hs, hκ⟩
  | head => exact Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs, hκ⟩)
  | root => exact Or.inr (Or.inr ⟨pos, j, pub, hat, q, k, hm, hs, hκ⟩)

theorem shownReuse_mass {T : Type} (law : Law T) (jour : T → List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (hJ : ∀ t o q k, Aux.patchedRead o q k ∈ auxOf (jour t) → Classified cls q) :
    law.mass (fun t => ShownReuseFailureC RP V Rel extract (jour t)) ≤
      law.mass (fun t => ShownKindFailureC RP V Rel extract cls .transcript (jour t)) +
      law.mass (fun t => ShownKindFailureC RP V Rel extract cls .head (jour t)) +
      law.mass (fun t => ShownKindFailureC RP V Rel extract cls .root (jour t)) := by
  have h0 := mass_mono law _ _ (fun t h => shownReuse_split RP V Rel extract cls (jour t) (hJ t) h)
  have h1 := mass_or_le law (fun t => ShownKindFailureC RP V Rel extract cls .transcript (jour t))
    (fun t => ShownKindFailureC RP V Rel extract cls .head (jour t) ∨
      ShownKindFailureC RP V Rel extract cls .root (jour t))
  have h2 := mass_or_le law (fun t => ShownKindFailureC RP V Rel extract cls .head (jour t))
    (fun t => ShownKindFailureC RP V Rel extract cls .root (jour t))
  linarith

/-- Head branch, shown-ness generic: if no exposed address is a head address,
the head branch is EMPTY (head patches met by a verifier are then hidden, B3). -/
theorem head_unshown (hNS : ∀ pub q, q ∈ RP.exposed pub → ¬ cls .head q)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    ¬ ShownKindFailureC RP V Rel extract cls .head J := by
  rintro ⟨_, _, _, _, q, _, _, ⟨pub', _, hq⟩, hh⟩
  exact hNS pub' q hq hh

end Branches

/-! ## 5. Coin averages, the head facts on simulated journals, and B2 -/
section Averages
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (V : PublicParser Public Statement Nullifier)
variable (ctx : Ctx) (Rel : Public → W' → Prop) (cls : Classification Q)

theorem listMass_none {T : Type} (ev : T → Prop) (h : ∀ t, ¬ ev t) :
    ∀ l : List (T × ℚ), (l.map fun z => @ite ℚ (ev z.1) (Classical.propDecidable _) z.2 0).sum = 0
  | [] => rfl
  | z :: l => by simp only [List.map_cons, List.sum_cons, if_neg (h z.1), listMass_none ev h l, add_zero]

theorem mass_none {T : Type} (law : Law T) (ev : T → Prop) (h : ∀ t, ¬ ev t) : law.mass ev = 0 := by
  unfold Law.mass
  exact listMass_none ev h law.weights

/-- Head branch, verifier form: if the verifier program never asks a head
address, the head branch is EMPTY on every programmed simulated journal. -/
theorem head_unread (hP : ProviderClassified cls RP)
    (hV : ∀ pub, AllAsk (fun q => ¬ cls .head q) (E.verify pub))
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    ¬ ShownKindFailureC RP V Rel extract cls .head (simJournal RP E ctx C d) := by
  rintro ⟨_, j, _, _, q, k, hm, _, hh⟩
  exact (patched_facts RP E ctx cls _ hP hV C d _ q k hm).2 j rfl hh

/-- The coin-averaged union bound on the simulated journals of one campaign. -/
theorem shownReuse_cmean {X : Type} [Fintype X] (hP : ProviderClassified cls RP)
    (extract : X → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (C : Campaign Public Witness Request Publication Q A Ctx) :
    cmean (fun c => law.mass (fun d => ShownReuseFailureC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      cmean (fun c => law.mass (fun d =>
        ShownKindFailureC RP V Rel (extract c) cls .transcript (simJournal RP E ctx C d))) +
      cmean (fun c => law.mass (fun d =>
        ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d))) +
      cmean (fun c => law.mass (fun d =>
        ShownKindFailureC RP V Rel (extract c) cls .root (simJournal RP E ctx C d))) := by
  calc _ ≤ cmean (fun c =>
        (law.mass (fun d => ShownKindFailureC RP V Rel (extract c) cls .transcript (simJournal RP E ctx C d)) +
          law.mass (fun d => ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d))) +
          law.mass (fun d => ShownKindFailureC RP V Rel (extract c) cls .root (simJournal RP E ctx C d))) :=
        cmean_mono (fun c => shownReuse_mass RP V Rel (extract c) cls law (fun d => simJournal RP E ctx C d)
          (fun d => patched_classified RP E ctx cls hP C d))
    _ = _ := by rw [cmean_add, cmean_add]

/-- B2 FROM THE THREE BRANCH BOUNDS. -/
theorem B2_of_branches {X : Type} [Fintype X] (hP : ProviderClassified cls RP)
    (extract : X → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (C : Campaign Public Witness Request Publication Q A Ctx)
    (Bt Bh Br : ℚ)
    (ht : cmean (fun c => law.mass (fun d =>
      ShownKindFailureC RP V Rel (extract c) cls .transcript (simJournal RP E ctx C d))) ≤ Bt)
    (hh : cmean (fun c => law.mass (fun d =>
      ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d))) ≤ Bh)
    (hr : cmean (fun c => law.mass (fun d =>
      ShownKindFailureC RP V Rel (extract c) cls .root (simJournal RP E ctx C d))) ≤ Br) :
    cmean (fun c => law.mass (fun d => ShownReuseFailureC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      Bt + Bh + Br := by
  have := shownReuse_cmean RP E V ctx Rel cls hP extract law C
  linarith

/-- The head branch has coin-averaged mass 0 when the verifier never asks a head
address. -/
theorem head_cmean_zero {X : Type} [Fintype X] (hP : ProviderClassified cls RP)
    (hV : ∀ pub, AllAsk (fun q => ¬ cls .head q) (E.verify pub))
    (extract : X → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (C : Campaign Public Witness Request Publication Q A Ctx) :
    cmean (fun c => law.mass (fun d =>
      ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d))) ≤ 0 := by
  have e : ∀ c, law.mass (fun d => ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d)) = 0 :=
    fun c => mass_none law _ (fun d => head_unread RP E V ctx Rel cls hP hV (extract c) C d)
  rw [cmean_congr e]
  unfold cmean
  simp

/-- The head branch has coin-averaged mass 0 when no exposed address is a head
address (the head points are then hidden and belong to B3). -/
theorem head_cmean_zero_unshown {X : Type} [Fintype X]
    (hNS : ∀ pub q, q ∈ RP.exposed pub → ¬ cls .head q)
    (extract : X → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (C : Campaign Public Witness Request Publication Q A Ctx) :
    cmean (fun c => law.mass (fun d =>
      ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d))) ≤ 0 := by
  have e : ∀ c, law.mass (fun d => ShownKindFailureC RP V Rel (extract c) cls .head (simJournal RP E ctx C d)) = 0 :=
    fun c => mass_none law _ (fun d => head_unshown RP V Rel (extract c) cls hNS _)
  rw [cmean_congr e]
  unfold cmean
  simp

end Averages

#print axioms providerClassified_of_empty
#print axioms good_bind
#print axioms install_good
#print axioms good_run
#print axioms good_pchecked
#print axioms good_sched
#print axioms patched_facts
#print axioms patched_classified
#print axioms shownReuse_split
#print axioms shownReuse_mass
#print axioms head_unshown
#print axioms head_unread
#print axioms shownReuse_cmean
#print axioms B2_of_branches
#print axioms head_cmean_zero
#print axioms head_cmean_zero_unshown
end AspisRR.RealReuse
