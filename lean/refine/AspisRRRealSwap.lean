import AspisRRRealHidden

/-! The simulator swap (RR-REAL-SWAP-RECORD.md), generic over the shared
honest-call interface. Two programming providers `RP` and `RPL` with the SAME
base. `RPL` is an AUXILIARY provider internal to the redirect proof: it reads
the shared oracle where `RP` draws fresh labels from its seed and patches them.

T1. `SimSwapClose RP RPL jlaw delta`: a per-call premise. For every start of a
    single simulator call (ordinal, context, request, statement, simulator
    store, oracle state) there is a law-preserving map `φ` on the call's draw
    (whole oracle function and that call's two coins) that fixes the oracle at
    every address already read, such that, off an event of conditional mass at
    most `delta`, the `RP` call on `u` and the `RPL` call on `φ u` return the
    same reply and next simulator store and leave the same EFFECTIVE oracle view
    (`ViewEq`: the same answer at every address and the same free/blocked status
    for later patches). Journal marks are not mentioned.
T2. `swap_transport`: for every campaign with at most `n` honest-call requests
    on every branch (`CallsBelow`, structural, world-independent) and every test
    of the visible observation, the `RP`-simulated and the `RPL`-simulated masses
    differ by at most `n * delta`; hybrid over calls with the mixed providers
    `mixP RP RPL k` (calls `< k` by `RPL`, the others by `RP`).
    `transport_swap`: `VisibleTransportFor RP ... eps0` gives
    `VisibleTransportFor RPL ... (eps0 + n * delta)`.

The law premise is `SwapResample` (joint resampling of the oracle and one
call's coins), not `OracleResample`.

No existing file is edited. Not a security result. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace AspisRR.RealSwap
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealSimSplit
  AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealHidden

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-! ## 1. Oracle views: what the rest of a run can depend on -/
section View
variable [DecidableEq Q]

/-- Address `q` is neither read nor patched: a later patch there would be installed. -/
def Free (s : OracleState Q A) (q : Q) : Prop :=
  findReader s.reads q = none ∧ findPatch s.patches q = none

/-- Two (oracle, oracle state) pairs give the same effective oracle and the same
install behaviour at every address. -/
def ViewEq (H1 : Q → A) (s1 : OracleState Q A) (H2 : Q → A) (s2 : OracleState Q A) : Prop :=
  ∀ q, effective s1.patches H1 q = effective s2.patches H2 q ∧ (Free s1 q ↔ Free s2 q)

theorem viewEq_refl (H : Q → A) (s : OracleState Q A) : ViewEq H s H s := fun _ => ⟨rfl, Iff.rfl⟩

theorem classify_installed (s : OracleState Q A) (q : Q) : classify s q = .installed ↔ Free s q := by
  unfold classify Free
  cases findReader s.reads q with
  | some o => simp
  | none =>
    cases findPatch s.patches q with
    | some p => simp
    | none => simp

theorem view_read (H1 H2 : Q → A) (s1 s2 : OracleState Q A) (q : Q) (o1 o2 : Origin)
    (h : ViewEq H1 s1 H2 s2) :
    ViewEq H1 { s1 with reads := (q, o1) :: s1.reads } H2 { s2 with reads := (q, o2) :: s2.reads } := by
  intro q'
  obtain ⟨he, hf⟩ := h q'
  refine ⟨he, ?_⟩
  show (findReader ((q, o1) :: s1.reads) q' = none ∧ findPatch s1.patches q' = none) ↔
    (findReader ((q, o2) :: s2.reads) q' = none ∧ findPatch s2.patches q' = none)
  unfold Free at hf
  by_cases e : q = q'
  · subst e; simp [findReader]
  · simpa [findReader, e] using hf

theorem findPatch_cons_ne (q q' : Q) (a : A) (n : Nat) (ps : List (Q × A × Nat)) (e : q ≠ q') :
    findPatch ((q, a, n) :: ps) q' = findPatch ps q' := by
  simp [findPatch, e]

theorem view_patch (H1 H2 : Q → A) (s1 s2 : OracleState Q A) (q : Q) (a : A) (n : Nat)
    (h : ViewEq H1 s1 H2 s2) :
    ViewEq H1 { s1 with patches := (q, a, n) :: s1.patches } H2 { s2 with patches := (q, a, n) :: s2.patches } := by
  intro q'
  obtain ⟨he, hf⟩ := h q'
  unfold Free at hf
  show effective ((q, a, n) :: s1.patches) H1 q' = effective ((q, a, n) :: s2.patches) H2 q' ∧
    ((findReader s1.reads q' = none ∧ findPatch ((q, a, n) :: s1.patches) q' = none) ↔
      (findReader s2.reads q' = none ∧ findPatch ((q, a, n) :: s2.patches) q' = none))
  by_cases e : q = q'
  · subst e; simp [effective, findPatch]
  · unfold effective at he ⊢
    rw [findPatch_cons_ne q q' a n _ e, findPatch_cons_ne q q' a n _ e]
    exact ⟨he, hf⟩

theorem view_install (o : Nat) (p : Patch Q A) :
    ∀ (H1 H2 : Q → A) (s1 s2 : OracleState Q A), ViewEq H1 s1 H2 s2 →
      ViewEq H1 (install o p s1).1 H2 (install o p s2).1 := by
  induction p with
  | nil => intro H1 H2 s1 s2 h; exact h
  | cons qa rest ih =>
    intro H1 H2 s1 s2 h
    obtain ⟨q0, a0⟩ := qa
    have hq := (h q0).2
    rw [← classify_installed, ← classify_installed] at hq
    have c11 := view_patch H1 H2 s1 s2 q0 a0 o h
    cases h1 : classify s1 q0 <;> cases h2 : classify s2 q0 <;> simp only [install, h1, h2] <;> apply ih
    all_goals first
      | exact h
      | exact c11
      | (rw [h1, h2] at hq; simp at hq)

/-- THE VIEW LEMMA: a trace run from two view-equal states gives the same result,
the same original-format entries, and view-equal final states. -/
theorem runFrom_view {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (H1 H2 : Q → A) (s1 s2 : OracleState Q A), ViewEq H1 s1 H2 s2 →
      (T.runFrom H1 s1).result = (T.runFrom H2 s2).result ∧
      entries (T.runFrom H1 s1).journal = entries (T.runFrom H2 s2).journal ∧
      ViewEq H1 (T.runFrom H1 s1).final H2 (T.runFrom H2 s2).final := by
  induction T with
  | done r => intro H1 H2 s1 s2 h; exact ⟨rfl, rfl, h⟩
  | read o q next ih =>
    intro H1 H2 s1 s2 h
    have ha : effective s1.patches H1 q = effective s2.patches H2 q := (h q).1
    obtain ⟨r1, r2, r3⟩ := ih (effective s1.patches H1 q) H1 H2 _ _ (view_read H1 H2 s1 s2 q o o h)
    rw [runFrom_read_eq, runFrom_read_eq]
    simp only [entries_inl, entries_append, entries_hitList, List.nil_append]
    rw [← ha]
    exact ⟨r1, by rw [r2], r3⟩
  | mark e next ih =>
    intro H1 H2 s1 s2 h
    obtain ⟨r1, r2, r3⟩ := ih H1 H2 s1 s2 h
    simp only [PTrace.runFrom, entries_inl]
    exact ⟨r1, by rw [r2], r3⟩
  | program n p next ih =>
    intro H1 H2 s1 s2 h
    obtain ⟨r1, r2, r3⟩ := ih H1 H2 _ _ (view_install n p H1 H2 s1 s2 h)
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]
    exact ⟨r1, r2, r3⟩

theorem reads_mono {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (q : Q) (o : Origin), (q, o) ∈ s.reads → (q, o) ∈ (T.runFrom H s).final.reads := by
  induction T with
  | done r => intro s q o h; exact h
  | read o' q' next ih =>
    intro s q o h
    rw [runFrom_read_eq]
    exact ih _ _ q o (List.mem_cons_of_mem _ h)
  | mark e next ih => intro s q o h; exact ih s q o h
  | program n p next ih =>
    intro s q o h
    exact ih _ q o (by rw [install_reads]; exact h)

/-- A run depends on the oracle only at the addresses it read. -/
theorem runFrom_agree {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (H H' : Q → A) (s : OracleState Q A),
      (∀ q o, (q, o) ∈ (T.runFrom H s).final.reads → H' q = H q) → T.runFrom H' s = T.runFrom H s := by
  induction T with
  | done r => intro H H' s _; rfl
  | read o q next ih =>
    intro H H' s h
    have hq : effective s.patches H' q = effective s.patches H q := by
      unfold effective
      cases findPatch s.patches q with
      | some p => rfl
      | none =>
        apply h q o
        rw [runFrom_read_eq]
        exact reads_mono H _ _ q o (List.mem_cons_self ..)
    rw [runFrom_read_eq] at h
    rw [runFrom_read_eq, runFrom_read_eq, hq, ih _ H H' _ h]
  | mark e next ih =>
    intro H H' s h
    simp only [PTrace.runFrom]
    rw [ih H H' s h]
  | program n p next ih =>
    intro H H' s h
    simp only [PTrace.runFrom]
    rw [ih H H' _ h]

end View

/-! ## 2. Quiet traces: simulator phases add nothing visible -/
section Quiet
variable [DecidableEq Q]

def Quiet {R : Type} : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read o q next => (∀ a, visibleEntry (Entry.read o q a : Entry Public Request Publication Q A Ctx) = none) ∧
      ∀ a, Quiet (next a)
  | .mark e next => visibleEntry (Entry.event e : Entry Public Request Publication Q A Ctx) = none ∧ Quiet next
  | .program _ _ next => Quiet next

theorem quiet_bind {R S : Type} (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (hf : ∀ r, Quiet (f r)) : Quiet T → Quiet (T.bind f) := by
  induction T with
  | done r => intro _; exact hf r
  | read o q next ih =>
    intro h
    obtain ⟨h1, h2⟩ := h
    exact And.intro h1 (fun a => ih a (h2 a))
  | mark e next ih =>
    intro h
    obtain ⟨h1, h2⟩ := h
    exact And.intro h1 (ih h2)
  | program i p next ih => intro h; exact ih h

theorem quiet_plift {R : Type} (o : Origin)
    (ho : ∀ q a, visibleEntry (Entry.read o q a : Entry Public Request Publication Q A Ctx) = none)
    (p : Program Q A R) : Quiet (plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p) := by
  induction p with
  | done r => exact trivial
  | ask q next ih => exact And.intro (ho q) (fun a => ih a)

theorem quiet_visible {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    Quiet T → ∀ (H : Q → A) (s : OracleState Q A), visible (entries (T.runFrom H s).journal) = [] := by
  induction T with
  | done r => intro _ H s; rfl
  | read o q next ih =>
    intro h H s
    obtain ⟨h1, h2⟩ := h
    rw [runFrom_read_eq]
    simp only [visible, entries_inl, entries_append, entries_hitList, List.nil_append, List.filterMap_cons, h1]
    exact ih _ (h2 _) H _
  | mark e next ih =>
    intro h H s
    obtain ⟨h1, h2⟩ := h
    simp only [PTrace.runFrom, visible, entries_inl, List.filterMap_cons, h1]
    exact ih h2 H s
  | program i p next ih =>
    intro h H s
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]
    exact ih h H _

variable (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem quiet_simPhase (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    Quiet (simPhaseCall P i c r x ss sc cc) := by
  unfold simPhaseCall
  exact And.intro rfl (quiet_bind _ _ (fun z => And.intro rfl (quiet_bind _ _ (fun w => trivial)
    (quiet_plift _ (fun _ _ => rfl) _))) (quiet_plift _ (fun _ _ => rfl) _))

end Quiet

/-! ## 3. Campaign call bounds and mixed providers -/
section Mix

/-- Every call node reachable from ordinal `i` has an ordinal satisfying `ok`. -/
def CallsOK (ok : Nat → Prop) : Campaign Public Witness Request Publication Q A Ctx → Nat → Prop
  | .stop _, _ => True
  | .ask _ next, i => ∀ a, CallsOK ok (next a) i
  | .call _ _ next, i => ok i ∧ ∀ y, CallsOK ok (next y) (i+1)
  | .prove _ _ next, i => ∀ y, CallsOK ok (next y) i
  | .submit _ next, i => ∀ y, CallsOK ok (next y) i
  | .advance _ next, i => CallsOK ok next i

/-- At most `n` honest-call requests on EVERY branch of the campaign (refused
requests included). Structural: it does not depend on a world or a draw. -/
def CallsBelow (n : Nat) (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  CallsOK (fun i => i < n) C 0

theorem callsOK_all (ok : Nat → Prop) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ i, (∀ m, i ≤ m → ok m) → CallsOK ok C i := by
  induction C with
  | stop b => intro i _; trivial
  | ask q next ih => intro i h a; exact ih a i h
  | call r deliver next ih =>
    intro i h
    exact ⟨h i (Nat.le_refl i), fun y => ih y (i+1) (fun m hm => h m (by omega))⟩
  | prove x w next ih => intro i h y; exact ih y i h
  | submit code next ih => intro i h y; exact ih y i h
  | advance proposed next ih => intro i h; exact ih i h

/-- The hybrid provider: calls with ordinal `< k` by `RPL`, the others by `RP`;
base and `exposed` of `RP`. -/
def mixP (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (k : Nat) : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample where
  base := RP.base
  simulateP := ⟨fun i => if i < k then RPL.simulateP.sampler i else RP.simulateP.sampler i,
    fun i => if i < k then RPL.simulateP.code i else RP.simulateP.code i⟩
  exposed := RP.exposed

variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem mix_lt (k m : Nat) (h : m < k) :
    (mixP RP RPL k).simulateP.sampler m = RPL.simulateP.sampler m ∧
      (mixP RP RPL k).simulateP.code m = RPL.simulateP.code m :=
  ⟨if_pos h, if_pos h⟩

theorem mix_ge (k m : Nat) (h : ¬ m < k) :
    (mixP RP RPL k).simulateP.sampler m = RP.simulateP.sampler m ∧
      (mixP RP RPL k).simulateP.code m = RP.simulateP.code m :=
  ⟨if_neg h, if_neg h⟩

end Mix

/-! ## 4. Trace congruences and the split at call `k` -/
section Split
variable [DecidableEq Q]

theorem simPhase_congr (P1 P2 : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (hs : P1.simulateP.sampler i = P2.simulateP.sampler i) (hc : P1.simulateP.code i = P2.simulateP.code i)
    (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed) :
    simPhaseCall P1 i c r x ss sc cc = simPhaseCall P2 i c r x ss sc cc := by
  unfold simPhaseCall
  rw [hs, hc]

/-- Two providers with the same base that agree at every `ok` ordinal, and two
draws that agree on family, own-prover coins and the `ok` ordinals' simulator
coins, give the same simulated trace for a campaign whose calls are all `ok`. -/
theorem psched_congr (P1 P2 : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hb : P1.base = P2.base) (E : Environment Public Witness Publication Q A Ctx Seed)
    (d1 d2 : Draw Secrets Q A Seed) (hfam : d1.family = d2.family) (hown : d1.ownCoins = d2.ownCoins)
    (ok : Nat → Prop)
    (hag : ∀ m, ok m → P1.simulateP.sampler m = P2.simulateP.sampler m ∧ P1.simulateP.code m = P2.simulateP.code m ∧
      d1.simSamplerCoins m = d2.simSamplerCoins m ∧ d1.simCodeCoins m = d2.simCodeCoins m)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, CallsOK ok C i →
      pscheduled P1 E (fun _ => .simulated) d1 C c st ss i j o = pscheduled P2 E (fun _ => .simulated) d2 C c st ss i j o := by
  obtain ⟨b1, sp1, e1⟩ := P1
  obtain ⟨b2, sp2, e2⟩ := P2
  simp only at hb hag
  subst hb
  induction C with
  | stop b => intro c st ss i j o _; rfl
  | ask q next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ (h a)
  | call r deliver next ih =>
    intro c st ss i j o h
    obtain ⟨hi, hn⟩ := h
    obtain ⟨s1, s2, c1, c2⟩ := hag i hi
    simp only [pscheduled, pcheckedCall, simPhaseCall, s1, s2, c1, c2, hfam]
    congr 1
    funext z
    rw [ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i+1) j o (hn _)]
  | prove x w next ih =>
    intro c st ss i j o h
    simp only [pscheduled, hown]
    congr 1
    funext z
    rw [ih z.1 c z.2.1 z.2.2 i j (o+1) (h _)]
  | submit code next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j+1) o (h _)]
  | advance proposed next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    rw [ih (E.contextStep c proposed) st ss i j o h]

/-- Where the run stands when call `k` is about to start. -/
structure Halt (Public Witness Request Publication Q A Ctx Store SimStore : Type) where
  r : Request
  deliver : Bool
  next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx
  c : Ctx
  st : Store
  ss : SimStore
  j : Nat
  o : Nat

/-- The simulated schedule up to (not including) call ordinal `k`. -/
def pre (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat) :
    Campaign Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
    PTrace Public Request Publication Q A Ctx
      ((Bool × Store × SimStore) ⊕ Halt Public Witness Request Publication Q A Ctx Store SimStore)
  | .stop b, _, st, ss, _, _, _ => .done (.inl (b, st, ss))
  | .ask q next, c, st, ss, i, j, o => .read .requester q (fun a =>
      pre P E d k (next a) c (P.base.observeRead q a st) (P.base.simObserveRead q a ss) i j o)
  | .call r deliver next, c, st, ss, i, j, o =>
      if i = k then .done (.inr ⟨r, deliver, next, c, st, ss, j, o⟩) else
      (pcheckedCall P .simulated d i c r st ss).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (pre P E d k (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o)
  | .prove x w next, c, st, ss, i, j, o =>
      (embed (external P.base (.ownProver o) (if @decide (P.base.relation x w) (P.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).bind fun z =>
          .mark (.ownReply x z.1) (pre P E d k (next z.1) c z.2.1 z.2.2 i j (o+1))
  | .submit code next, c, st, ss, i, j, o =>
      (embed (external P.base .requester code st ss)).bind fun z =>
        (embed (external P.base (.verifier j) (E.verify z.1) z.2.1 z.2.2)).bind fun v =>
          .mark (.submitted j z.1 v.1) (pre P E d k (next v.1) c v.2.1 v.2.2 i (j+1) o)
  | .advance proposed next, c, st, ss, i, j, o =>
      .mark (.contextChanged (E.contextStep c proposed)) (pre P E d k next (E.contextStep c proposed) st ss i j o)

/-- What follows the prefix: nothing, or call `k` and the rest of the schedule. -/
def cont (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat) :
    ((Bool × Store × SimStore) ⊕ Halt Public Witness Request Publication Q A Ctx Store SimStore) →
      PTrace Public Request Publication Q A Ctx (Bool × Store × SimStore)
  | .inl b => .done b
  | .inr h => pscheduled P E (fun _ => .simulated) d (.call h.r h.deliver h.next) h.c h.st h.ss k h.j h.o

theorem psched_pre (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, i ≤ k →
      pscheduled P E (fun _ => .simulated) d C c st ss i j o = (pre P E d k C c st ss i j o).bind (cont P E d k) := by
  induction C with
  | stop b => intro c st ss i j o _; rfl
  | ask q next ih =>
    intro c st ss i j o h
    simp only [pscheduled, pre, PTrace.bind]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ h
  | call r deliver next ih =>
    intro c st ss i j o h
    by_cases hik : i = k
    · subst hik
      simp only [pre, if_pos (rfl : i = i)]
      all_goals rfl
    · simp only [pre, if_neg hik]
      simp only [pscheduled, bind_assoc', PTrace.bind]
      congr 1
      funext z
      rw [ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i+1) j o (by omega)]
  | prove x w next ih =>
    intro c st ss i j o h
    simp only [pscheduled, pre, bind_assoc', PTrace.bind]
    congr 1
    funext z
    rw [ih z.1 c z.2.1 z.2.2 i j (o+1) h]
  | submit code next ih =>
    intro c st ss i j o h
    simp only [pscheduled, pre, bind_assoc', PTrace.bind]
    congr 1
    funext z
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j+1) o h]
  | advance proposed next ih =>
    intro c st ss i j o h
    simp only [pscheduled, pre, PTrace.bind]
    rw [ih (E.contextStep c proposed) st ss i j o h]

/-- The prefix is the same for two providers with the same base that agree at
every ordinal other than `k`, and two draws that agree everywhere except the
oracle and call `k`'s coins. -/
theorem pre_congr (P1 P2 : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hb : P1.base = P2.base) (E : Environment Public Witness Publication Q A Ctx Seed)
    (d1 d2 : Draw Secrets Q A Seed) (hfam : d1.family = d2.family) (hown : d1.ownCoins = d2.ownCoins) (k : Nat)
    (hag : ∀ m, m ≠ k → P1.simulateP.sampler m = P2.simulateP.sampler m ∧ P1.simulateP.code m = P2.simulateP.code m ∧
      d1.simSamplerCoins m = d2.simSamplerCoins m ∧ d1.simCodeCoins m = d2.simCodeCoins m)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, pre P1 E d1 k C c st ss i j o = pre P2 E d2 k C c st ss i j o := by
  obtain ⟨b1, sp1, e1⟩ := P1
  obtain ⟨b2, sp2, e2⟩ := P2
  simp only at hb hag
  subst hb
  induction C with
  | stop b => intro c st ss i j o; rfl
  | ask q next ih =>
    intro c st ss i j o
    simp only [pre]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o
    by_cases hik : i = k
    · simp only [pre, if_pos hik]
    · obtain ⟨s1, s2, c1, c2⟩ := hag i hik
      simp only [pre, if_neg hik]
      simp only [pcheckedCall, simPhaseCall, s1, s2, c1, c2, hfam]
      congr 1
      funext z
      rw [ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i+1) j o]
  | prove x w next ih =>
    intro c st ss i j o
    simp only [pre, hown]
    congr 1
    funext z
    rw [ih z.1 c z.2.1 z.2.2 i j (o+1)]
  | submit code next ih =>
    intro c st ss i j o
    simp only [pre]
    congr 1
    funext z
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j+1) o]
  | advance proposed next ih =>
    intro c st ss i j o
    simp only [pre]
    rw [ih (E.contextStep c proposed) st ss i j o]

theorem exec_split (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) (k : Nat) :
    pexecution P E .simulated ctx C d =
      ⟨((cont P E d k ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle
          OracleState.empty).result).runFrom d.oracle
          ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).final).result,
       ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).journal ++
        ((cont P E d k ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle
          OracleState.empty).result).runFrom d.oracle
          ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).final).journal,
       ((cont P E d k ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle
          OracleState.empty).result).runFrom d.oracle
          ((pre P E d k C ctx P.base.initial P.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty).final).final⟩ := by
  unfold pexecution pscheduledExecution
  rw [psched_pre P E d k C ctx _ _ 0 0 0 (Nat.zero_le k), runFrom_bind]
  all_goals rfl

/-- Call `k`, allowed: request and check marks, the simulator call, the reply mark
and the rest of the schedule. -/
theorem call_shape (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (r : Request) (deliver : Bool) (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat)
    (hal : @decide (P.base.allowed c r) (P.base.allowedDecidable c r) = true) :
    pscheduled P E (fun _ => .simulated) d (.call r deliver next) c st ss k j o =
      .mark (.request k r (P.base.publicOf d.family c r)) (.mark (.checked k (P.base.publicOf d.family c r) true)
        ((simPhaseCall P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k) (d.simCodeCoins k)).bind
          fun z => .mark (.replyReturned k z.1 deliver)
            (pscheduled P E (fun _ => .simulated) d (next (if deliver then some z.1 else none)) c st z.2 (k+1) j o))) := by
  simp only [pscheduled, pcheckedCall, if_pos hal, PTrace.bind, bind_assoc']

theorem call_obs (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (r : Request) (deliver : Bool) (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat) (H : Q → A) (s : OracleState Q A)
    (hal : @decide (P.base.allowed c r) (P.base.allowedDecidable c r) = true) :
    ((pscheduled P E (fun _ => .simulated) d (.call r deliver next) c st ss k j o).runFrom H s).result =
      ((PTrace.mark (.replyReturned k ((simPhaseCall P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k)
        (d.simCodeCoins k)).runFrom H s).result.1 deliver)
        (pscheduled P E (fun _ => .simulated) d (next (if deliver then some ((simPhaseCall P k c r
          (P.base.publicOf d.family c r) ss (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom H s).result.1 else none))
          c st ((simPhaseCall P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k)
            (d.simCodeCoins k)).runFrom H s).result.2 (k+1) j o)).runFrom H
          ((simPhaseCall P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k)
            (d.simCodeCoins k)).runFrom H s).final).result ∧
    visible (entries ((pscheduled P E (fun _ => .simulated) d (.call r deliver next) c st ss k j o).runFrom H s).journal) =
      Seen.called r :: visible (entries ((PTrace.mark (.replyReturned k ((simPhaseCall P k c r
        (P.base.publicOf d.family c r) ss (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom H s).result.1 deliver)
        (pscheduled P E (fun _ => .simulated) d (next (if deliver then some ((simPhaseCall P k c r
          (P.base.publicOf d.family c r) ss (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom H s).result.1 else none))
          c st ((simPhaseCall P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k)
            (d.simCodeCoins k)).runFrom H s).result.2 (k+1) j o)).runFrom H
          ((simPhaseCall P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k)
            (d.simCodeCoins k)).runFrom H s).final).journal) := by
  rw [call_shape P E d k r deliver next c st ss j o hal]
  have hq := quiet_visible _ (quiet_simPhase P k c r (P.base.publicOf d.family c r) ss (d.simSamplerCoins k)
    (d.simCodeCoins k)) H s
  have hreq : visibleEntry (Entry.event (.request k r (P.base.publicOf d.family c r)) :
      Entry Public Request Publication Q A Ctx) = some (.called r) := rfl
  have hchk : visibleEntry (Entry.event (.checked k (P.base.publicOf d.family c r) true) :
      Entry Public Request Publication Q A Ctx) = none := rfl
  simp only [visible] at hq
  refine ⟨?_, ?_⟩
  · simp only [PTrace.runFrom, runFrom_bind]
  · simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, visible, List.filterMap_cons,
      List.filterMap_append, hreq, hchk, hq, List.nil_append]

end Split

/-! ## 5. The premise -/
section Premise
variable [DecidableEq Q]

/-- What one simulator call can see of the randomness: the whole oracle function
and the call's (sampler, code) coins. -/
abbrev CallDraw (Q A Seed : Type) := (Q → A) × (Seed × Seed)

/-- The oracle of `d` and call `k`'s simulator coins replaced by `u`. -/
def setOC (d : Draw Secrets Q A Seed) (k : Nat) (u : CallDraw Q A Seed) : Draw Secrets Q A Seed :=
  setCoins { d with oracle := u.1 } k u.2

/-- THE LAW PREMISE (owner: wallet-law owner). The oracle and call `k`'s simulator
coins are jointly independent of everything else in the draw, with law
`jlaw k`. For a product law (family and other coins) x (oracle law) x
(per-ordinal coin laws) it holds with `jlaw k` the product of the oracle law and
the call-`k` coin law (not proved here). -/
noncomputable def SwapResample (law : Law (Draw Secrets Q A Seed)) (jlaw : Nat → Law (CallDraw Q A Seed)) : Prop :=
  ∀ (k : Nat) (ev : Draw Secrets Q A Seed → Prop),
    law.mass ev = (law.weights.map fun z => z.2 * (jlaw k).mass (fun u => ev (setOC z.1 k u))).sum

/-- An event of the call draw that depends on the oracle only at addresses read
before the call (as recorded in `s`). -/
def ReadDetermined (s : OracleState Q A) (G : CallDraw Q A Seed → Prop) : Prop :=
  ∀ u v : CallDraw Q A Seed, (∀ q o, (q, o) ∈ s.reads → u.1 q = v.1 q) → (G u ↔ G v)

/-- The `RP` call on `u` and the `RPL` call on `v`, from the same start, return
the same reply and next simulator store and leave the same effective oracle. -/
def SwapClose (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (s : OracleState Q A)
    (u v : CallDraw Q A Seed) : Prop :=
  ((simPhaseCall RP i c r x ss u.2.1 u.2.2).runFrom u.1 s).result =
      ((simPhaseCall RPL i c r x ss v.2.1 v.2.2).runFrom v.1 s).result ∧
    ViewEq u.1 ((simPhaseCall RP i c r x ss u.2.1 u.2.2).runFrom u.1 s).final
      v.1 ((simPhaseCall RPL i c r x ss v.2.1 v.2.2).runFrom v.1 s).final

/-- T1. THE PREMISE (owner: privacy lane, one call of its simulator). Same base;
and for every start of one call there is a map `φ` on the call draw that
(a) fixes the oracle at every address read before the call,
(b) preserves the call-draw law `jlaw i`, and
(c) for every event `G` determined by the oracle at those read addresses, the
    mass of `G` on which the `RP` call on `u` and the `RPL` call on `φ u` are NOT
    `SwapClose` is at most `delta` times the mass of `G`. -/
noncomputable def SimSwapClose
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) : Prop :=
  RPL.base = RP.base ∧
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (s : OracleState Q A),
    ∃ φ : CallDraw Q A Seed → CallDraw Q A Seed,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Q A Seed → Prop, (jlaw i).mass (fun u => ev (φ u)) = (jlaw i).mass ev) ∧
      ∀ G : CallDraw Q A Seed → Prop, ReadDetermined s G →
        (jlaw i).mass (fun u => G u ∧ ¬ SwapClose RP RPL i c r x ss s u (φ u)) ≤ delta * (jlaw i).mass G

variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Not vacuous at the top: with `delta = 1` it holds for ANY pair with the same base (`φ = id`). -/
theorem simSwapClose_one (jlaw : Nat → Law (CallDraw Q A Seed)) (hb : RPL.base = RP.base) :
    SimSwapClose RP RPL jlaw 1 := by
  refine ⟨hb, fun i c r x ss s => ⟨id, fun _ _ _ _ => rfl, fun _ => rfl, fun G _ => ?_⟩⟩
  rw [one_mul]
  exact mass_mono _ _ _ (fun u h => h.1)

/-- Satisfiable at `delta = 0` by the identical pair (`φ = id`). -/
theorem simSwapClose_refl (jlaw : Nat → Law (CallDraw Q A Seed)) : SimSwapClose RP RP jlaw 0 := by
  refine ⟨rfl, fun i c r x ss s => ⟨id, fun _ _ _ _ => rfl, fun _ => rfl, fun G _ => ?_⟩⟩
  rw [zero_mul]
  refine le_of_eq (mass_zero _ _ ?_)
  intro u h
  exact h.2 ⟨rfl, viewEq_refl _ _⟩

end Premise

/-! ## 6. Finite-law arithmetic -/
section Arith

theorem mass_partition {T V : Type} [DecidableEq V] (L : Law T) (f : T → V) (ev : T → Prop) :
    L.mass ev = ∑ v ∈ (L.weights.map fun z => f z.1).toFinset, L.mass (fun t => ev t ∧ f t = v) := by
  have key : ∀ (S : Finset V) (l : List (T × ℚ)), (∀ z ∈ l, f z.1 ∈ S) →
      (l.map fun z => @ite ℚ (ev z.1) (Classical.propDecidable _) z.2 0).sum =
        ∑ v ∈ S, (l.map fun z => @ite ℚ (ev z.1 ∧ f z.1 = v) (Classical.propDecidable _) z.2 0).sum := by
    intro S l
    induction l with
    | nil => intro _; simp
    | cons z l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ← ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      congr 1
      by_cases he : ev z.1
      · rw [if_pos he, Finset.sum_eq_single_of_mem (f z.1) (h z (List.mem_cons_self ..))]
        · rw [if_pos ⟨he, rfl⟩]
        · intro b _ hb
          rw [if_neg (fun hh => hb hh.2.symm)]
      · rw [if_neg he]
        symm
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg (fun hh => he hh.1)]
  unfold Law.mass
  apply key
  intro z hz
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)

theorem mass_true {T : Type} (L : Law T) : L.mass (fun _ => True) = 1 := by
  have h : ∀ l : List (T × ℚ), (l.map fun z => @ite ℚ True (Classical.propDecidable _) z.2 0).sum =
      (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons z l ih => simp only [List.map_cons, List.sum_cons, ih, if_pos trivial]
  unfold Law.mass
  rw [h, L.normalized]

theorem mass_diff_le {T : Type} (L : Law T) (K X Y Bad : T → Prop) (h : ∀ t, K t → ¬ Bad t → (X t ↔ Y t)) :
    L.mass (fun t => X t ∧ K t) - L.mass (fun t => Y t ∧ K t) ≤ L.mass (fun t => K t ∧ Bad t) := by
  have h1 : L.mass (fun t => X t ∧ K t) ≤ L.mass (fun t => (Y t ∧ K t) ∨ (K t ∧ Bad t)) := by
    apply mass_mono
    intro t ⟨hx, hk⟩
    by_cases hb : Bad t
    · exact Or.inr ⟨hk, hb⟩
    · exact Or.inl ⟨(h t hk hb).mp hx, hk⟩
  have h2 := mass_or_le L (fun t => Y t ∧ K t) (fun t => K t ∧ Bad t)
  linarith

theorem wsum_dist {T : Type} (l : List (T × ℚ)) (h0 : ∀ z ∈ l, 0 ≤ z.2) (hs : (l.map Prod.snd).sum = 1)
    (a b : T → ℚ) (delta : ℚ) (h : ∀ z ∈ l, a z.1 - b z.1 ≤ delta ∧ b z.1 - a z.1 ≤ delta) :
    distributionDistance (l.map fun z => z.2 * a z.1).sum (l.map fun z => z.2 * b z.1).sum ≤ delta := by
  have e : ∀ (f g : T → ℚ) (l : List (T × ℚ)),
      (l.map fun z => z.2 * f z.1).sum - (l.map fun z => z.2 * g z.1).sum = (l.map fun z => z.2 * (f z.1 - g z.1)).sum := by
    intro f g l
    induction l with
    | nil => simp
    | cons z l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
  have w1 := wsum_le delta l (fun t => a t - b t) h0 (fun z hz => (h z hz).1)
  have w2 := wsum_le delta l (fun t => b t - a t) h0 (fun z hz => (h z hz).2)
  rw [hs, one_mul] at w1 w2
  unfold distributionDistance
  apply max_le
  · rw [e a b l]; exact w1
  · rw [e b a l]; exact w2

theorem sumCalls_const (delta : ℚ) : ∀ n : Nat, sumCalls (fun _ => delta) n = n * delta
  | 0 => by simp [sumCalls]
  | n+1 => by simp only [sumCalls, sumCalls_const delta n]; push_cast; ring

end Arith

/-! ## 7. T2: one hybrid step and the transport -/
section Transport
variable [DecidableEq Q]
variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

theorem setOC_coins (z : Draw Secrets Q A Seed) (k : Nat) (u : CallDraw Q A Seed) :
    (setOC z k u).simSamplerCoins k = u.2.1 ∧ (setOC z k u).simCodeCoins k = u.2.2 := by
  simp [setOC, setCoins]

theorem setOC_other (z : Draw Secrets Q A Seed) (k m : Nat) (hm : m ≠ k) (u : CallDraw Q A Seed) :
    (setOC z k u).simSamplerCoins m = z.simSamplerCoins m ∧ (setOC z k u).simCodeCoins m = z.simCodeCoins m := by
  simp [setOC, setCoins, hm]

/-- The prefix of both hybrids `k` and `k+1`, on any call draw, is the prefix of
hybrid `k` on `z`. -/
theorem pre_mix (k k' : Nat) (hk : k' = k ∨ k' = k + 1) (z : Draw Secrets Q A Seed) (u : CallDraw Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (st : Store) (ss : SimStore) :
    pre (mixP RP RPL k') E (setOC z k u) k C c st ss 0 0 0 = pre (mixP RP RPL k) E z k C c st ss 0 0 0 := by
  refine pre_congr (mixP RP RPL k') (mixP RP RPL k) rfl E (setOC z k u) z rfl rfl k ?_ C c st ss 0 0 0
  intro m hm
  obtain ⟨o1, o2⟩ := setOC_other z k m hm u
  refine ⟨?_, ?_, o1, o2⟩
  · show (if m < k' then _ else _) = (if m < k then _ else _)
    rcases hk with rfl | rfl
    · rfl
    · by_cases h1 : m < k
      · rw [if_pos h1, if_pos (show m < k + 1 by omega)]
      · rw [if_neg h1, if_neg (show ¬ m < k + 1 by omega)]
  · show (if m < k' then _ else _) = (if m < k then _ else _)
    rcases hk with rfl | rfl
    · rfl
    · by_cases h1 : m < k
      · rw [if_pos h1, if_pos (show m < k + 1 by omega)]
      · rw [if_neg h1, if_neg (show ¬ m < k + 1 by omega)]

/-- The rest of the schedule after call `k` is the same trace for hybrids `k`
and `k+1` and for any two call draws. -/
theorem suffix_mix (k : Nat) (z : Draw Secrets Q A Seed) (u u' : CallDraw Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat) :
    pscheduled (mixP RP RPL k) E (fun _ => .simulated) (setOC z k u) C c st ss (k+1) j o =
      pscheduled (mixP RP RPL (k+1)) E (fun _ => .simulated) (setOC z k u') C c st ss (k+1) j o := by
  refine psched_congr (mixP RP RPL k) (mixP RP RPL (k+1)) rfl E (setOC z k u) (setOC z k u') rfl rfl
    (fun m => k < m) ?_ C c st ss (k+1) j o ?_
  · intro m hm
    obtain ⟨a1, a2⟩ := mix_ge RP RPL k m (by omega)
    obtain ⟨b1, b2⟩ := mix_ge RP RPL (k+1) m (by omega)
    obtain ⟨o1, o2⟩ := setOC_other z k m (by omega) u
    obtain ⟨o3, o4⟩ := setOC_other z k m (by omega) u'
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, o1.trans o3.symm, o2.trans o4.symm⟩
  · exact callsOK_all _ C (k+1) (fun m hm => by omega)

/-- The observation of hybrid `P` on `setOC z k u`, split at call `k`. -/
theorem obs_split (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (k : Nat) (z : Draw Secrets Q A Seed) (u : CallDraw Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hpre : pre P E (setOC z k u) k C ctx P.base.initial P.base.simInitial 0 0 0 =
      pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0) :
    pobservation (pexecution P E .simulated ctx C (setOC z k u)) =
      (((cont P E (setOC z k u) k ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom
          u.1 OracleState.empty).result).runFrom u.1
          ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom u.1
            OracleState.empty).final).result.1,
        visible (entries ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom u.1
          OracleState.empty).journal) ++
        visible (entries ((cont P E (setOC z k u) k ((pre (mixP RP RPL k) E z k C ctx RP.base.initial
          RP.base.simInitial 0 0 0).runFrom u.1 OracleState.empty).result).runFrom u.1
          ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom u.1
            OracleState.empty).final).journal)) := by
  unfold pobservation
  rw [exec_split P E ctx C (setOC z k u) k, hpre]
  simp only [entries_append, visible, List.filterMap_append]
  all_goals rfl

theorem view_tail {R : Type} (T : PTrace Public Request Publication Q A Ctx (Bool × R)) (H1 H2 : Q → A)
    (s1 s2 : OracleState Q A) (hv : ViewEq H1 s1 H2 s2) (L : List (Seen Public Request Publication Q A Ctx))
    (x : Seen Public Request Publication Q A Ctx) (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    test ((T.runFrom H1 s1).result.1, L ++ x :: visible (entries (T.runFrom H1 s1).journal)) ↔
      test ((T.runFrom H2 s2).result.1, L ++ x :: visible (entries (T.runFrom H2 s2).journal)) := by
  obtain ⟨r1, r2, _⟩ := runFrom_view T H1 H2 s1 s2 hv
  rw [r1, r2]

/-- THE HYBRID STEP: switching call `k` from `RP` to `RPL` moves the mass of
any visible test by at most `delta`. -/
theorem hybrid_step (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) (hd : 0 ≤ delta)
    (hS : SimSwapClose RP RPL jlaw delta) (law : Law (Draw Secrets Q A Seed)) (hR : SwapResample law jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) (k : Nat) :
    distributionDistance (law.mass (fun d => test (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution (mixP RP RPL (k+1)) E .simulated ctx C d)))) ≤ delta := by
  classical
  rw [hR k, hR k]
  apply wsum_dist law.weights law.nonnegative law.normalized
    (fun d => (jlaw k).mass (fun u => test (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C (setOC d k u)))))
    (fun d => (jlaw k).mass (fun u =>
      test (pobservation (pexecution (mixP RP RPL (k+1)) E .simulated ctx C (setOC d k u))))) delta
  intro zw _
  generalize zw.1 = z
  -- `z`: one value of everything except the oracle and call `k`'s coins
  let T1 : CallDraw Q A Seed → Prop := fun u =>
    test (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C (setOC z k u)))
  let T2 : CallDraw Q A Seed → Prop := fun u =>
    test (pobservation (pexecution (mixP RP RPL (k+1)) E .simulated ctx C (setOC z k u)))
  let Tp := pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0
  let F := fun u : CallDraw Q A Seed => Tp.runFrom u.1 OracleState.empty
  let K := fun u : CallDraw Q A Seed => ((F u).result, (F u).final)
  have hpk : ∀ u, pre (mixP RP RPL k) E (setOC z k u) k C ctx (mixP RP RPL k).base.initial
      (mixP RP RPL k).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k k (Or.inl rfl) z u C _ _ _
  have hpk1 : ∀ u, pre (mixP RP RPL (k+1)) E (setOC z k u) k C ctx (mixP RP RPL (k+1)).base.initial
      (mixP RP RPL (k+1)).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k (k+1) (Or.inr rfl) z u C _ _ _
  have o1 := fun u => obs_split RP RPL E ctx (mixP RP RPL k) k z u C (hpk u)
  have o2 := fun u => obs_split RP RPL E ctx (mixP RP RPL (k+1)) k z u C (hpk1 u)
  -- the prefix depends on the oracle only at the addresses it read
  have Fagree : ∀ u v : CallDraw Q A Seed, (∀ q o, (q, o) ∈ (F u).final.reads → u.1 q = v.1 q) → F v = F u := by
    intro u v h
    exact runFrom_agree Tp u.1 v.1 OracleState.empty (fun q o hm => (h q o hm).symm)
  -- the fibre bound
  have fiber : ∀ w, (jlaw k).mass (fun u => T1 u ∧ K u = w) - (jlaw k).mass (fun u => T2 u ∧ K u = w) ≤
        delta * (jlaw k).mass (fun u => True ∧ K u = w) ∧
      (jlaw k).mass (fun u => T2 u ∧ K u = w) - (jlaw k).mass (fun u => T1 u ∧ K u = w) ≤
        delta * (jlaw k).mass (fun u => True ∧ K u = w) := by
    intro w
    obtain ⟨res, sF⟩ := w
    have h0 : 0 ≤ delta * (jlaw k).mass (fun u => True ∧ K u = (res, sF)) := mul_nonneg hd (mass_nonneg _ _)
    have same : (∀ u, K u = (res, sF) → (T1 u ↔ T2 u)) →
        (jlaw k).mass (fun u => T1 u ∧ K u = (res, sF)) - (jlaw k).mass (fun u => T2 u ∧ K u = (res, sF)) ≤
          delta * (jlaw k).mass (fun u => True ∧ K u = (res, sF)) ∧
        (jlaw k).mass (fun u => T2 u ∧ K u = (res, sF)) - (jlaw k).mass (fun u => T1 u ∧ K u = (res, sF)) ≤
          delta * (jlaw k).mass (fun u => True ∧ K u = (res, sF)) := by
      intro hs
      have e : (jlaw k).mass (fun u => T1 u ∧ K u = (res, sF)) = (jlaw k).mass (fun u => T2 u ∧ K u = (res, sF)) :=
        mass_congr _ _ _ (fun u => ⟨fun h => ⟨(hs u h.2).mp h.1, h.2⟩, fun h => ⟨(hs u h.2).mpr h.1, h.2⟩⟩)
      rw [e, sub_self]
      exact ⟨h0, h0⟩
    have hK : ∀ u, K u = (res, sF) → (F u).result = res ∧ (F u).final = sF := by
      intro u h
      simp only [K, Prod.mk.injEq] at h
      exact h
    cases res with
    | inl b =>
      apply same
      intro u hu
      obtain ⟨h1, _⟩ := hK u hu
      simp only [F, Tp] at h1
      show test _ ↔ test _
      rw [o1 u, o2 u, h1]
      all_goals rfl
    | inr h =>
      by_cases hal : @decide (RP.base.allowed h.c h.r) (RP.base.allowedDecidable h.c h.r) = true
      · -- allowed: the swap
        obtain ⟨φ, hfix, hpres, hbad⟩ := hS.2 k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF
        have Kinv : ∀ u v : CallDraw Q A Seed, (∀ q o, (q, o) ∈ sF.reads → u.1 q = v.1 q) →
            (K u = (Sum.inr h, sF) ↔ K v = (Sum.inr h, sF)) := by
          intro u v huv
          constructor
          · intro hu
            have e := Fagree u v (by rw [(hK u hu).2]; exact huv)
            show ((F v).result, (F v).final) = _
            rw [e]; exact hu
          · intro hv
            have e := Fagree v u (by rw [(hK v hv).2]; exact fun q o hm => (huv q o hm).symm)
            show ((F u).result, (F u).final) = _
            rw [e]; exact hv
        have Kφ : ∀ u, K (φ u) = (Sum.inr h, sF) ↔ K u = (Sum.inr h, sF) :=
          fun u => (Kinv u (φ u) (fun q o hm => (hfix u q o hm).symm)).symm
        have m2 : (jlaw k).mass (fun u => T2 u ∧ K u = (Sum.inr h, sF)) =
            (jlaw k).mass (fun u => T2 (φ u) ∧ K u = (Sum.inr h, sF)) := by
          rw [← hpres (fun u => T2 u ∧ K u = (Sum.inr h, sF))]
          exact mass_congr _ _ _ (fun u => ⟨fun hh => ⟨hh.1, (Kφ u).mp hh.2⟩, fun hh => ⟨hh.1, (Kφ u).mpr hh.2⟩⟩)
        have hb := hbad (fun u => True ∧ K u = (Sum.inr h, sF)) (fun u v huv => by
          simp only [true_and]; exact Kinv u v huv)
        have hb' : (jlaw k).mass (fun u => K u = (Sum.inr h, sF) ∧
            ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u)) ≤
              delta * (jlaw k).mass (fun u => True ∧ K u = (Sum.inr h, sF)) := by
          refine le_trans (le_of_eq (mass_congr _ _ _ (fun u => ?_))) hb
          simp only [true_and]
        -- the core: off the bad event the two observations agree
        have core : ∀ u, K u = (Sum.inr h, sF) →
            ¬ ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u) →
              (T1 u ↔ T2 (φ u)) := by
          intro u hu hc
          have hc' := Classical.not_not.mp hc
          obtain ⟨hr1, hf1⟩ := hK u hu
          have hFφ : F (φ u) = F u := Fagree u (φ u) (by rw [hf1]; exact fun q o hm => (hfix u q o hm).symm)
          simp only [F, Tp] at hFφ hr1 hf1
          show test _ ↔ test _
          rw [o1 u, o2 (φ u), hFφ, hr1, hf1]
          simp only [cont]
          obtain ⟨c1, c2⟩ := call_obs (mixP RP RPL k) E (setOC z k u) k h.r h.deliver h.next h.c h.st h.ss h.j h.o
            u.1 sF hal
          obtain ⟨d1, d2⟩ := call_obs (mixP RP RPL (k+1)) E (setOC z k (φ u)) k h.r h.deliver h.next h.c h.st h.ss
            h.j h.o (φ u).1 sF hal
          rw [c1, c2, d1, d2]
          have ew1 : simPhaseCall (mixP RP RPL k) k h.c h.r ((mixP RP RPL k).base.publicOf (setOC z k u).family h.c h.r)
              h.ss ((setOC z k u).simSamplerCoins k) ((setOC z k u).simCodeCoins k) =
              simPhaseCall RP k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss u.2.1 u.2.2 := by
            obtain ⟨a1, a2⟩ := mix_ge RP RPL k k (Nat.lt_irrefl k)
            rw [simPhase_congr _ _ k a1 a2, (setOC_coins z k u).1, (setOC_coins z k u).2]
            all_goals rfl
          have ew2 : simPhaseCall (mixP RP RPL (k+1)) k h.c h.r ((mixP RP RPL (k+1)).base.publicOf
              (setOC z k (φ u)).family h.c h.r) h.ss ((setOC z k (φ u)).simSamplerCoins k)
              ((setOC z k (φ u)).simCodeCoins k) =
              simPhaseCall RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss (φ u).2.1 (φ u).2.2 := by
            obtain ⟨a1, a2⟩ := mix_lt RP RPL (k+1) k (Nat.lt_succ_self k)
            rw [simPhase_congr _ _ k a1 a2, (setOC_coins z k (φ u)).1, (setOC_coins z k (φ u)).2]
            all_goals rfl
          rw [ew1, ew2]
          obtain ⟨er, ev⟩ := hc'
          rw [← er, suffix_mix RP RPL E k z u (φ u)]
          exact view_tail _ u.1 (φ u).1 _ _ ev _ _ test
        constructor
        · rw [m2]
          exact le_trans (mass_diff_le (jlaw k) (fun u => K u = (Sum.inr h, sF)) T1 (fun u => T2 (φ u))
            (fun u => ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u))
            (fun u hu hc => core u hu hc)) hb'
        · rw [m2]
          exact le_trans (mass_diff_le (jlaw k) (fun u => K u = (Sum.inr h, sF)) (fun u => T2 (φ u)) T1
            (fun u => ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u))
            (fun u hu hc => (core u hu hc).symm)) hb'
      · -- refused: both hybrids run the same trace
        apply same
        intro u hu
        obtain ⟨h1, h2⟩ := hK u hu
        simp only [F, Tp] at h1 h2
        show test _ ↔ test _
        rw [o1 u, o2 u, h1, h2]
        have hal1 : ¬ (@decide ((mixP RP RPL k).base.allowed h.c h.r)
            ((mixP RP RPL k).base.allowedDecidable h.c h.r) = true) := hal
        have hal2 : ¬ (@decide ((mixP RP RPL (k+1)).base.allowed h.c h.r)
            ((mixP RP RPL (k+1)).base.allowedDecidable h.c h.r) = true) := hal
        have e : cont (mixP RP RPL k) E (setOC z k u) k (.inr h) =
            cont (mixP RP RPL (k+1)) E (setOC z k u) k (.inr h) := by
          simp only [cont, pscheduled, pcheckedCall, if_neg hal1, if_neg hal2, PTrace.bind]
          rw [suffix_mix RP RPL E k z u u]
          all_goals rfl
        rw [e]
  -- sum the fibres
  have hone : ∑ w ∈ ((jlaw k).weights.map fun y => K y.1).toFinset, (jlaw k).mass (fun u => True ∧ K u = w) = 1 := by
    have hp := mass_partition (jlaw k) K (fun _ => True)
    rw [mass_true] at hp
    exact hp.symm
  show (jlaw k).mass T1 - (jlaw k).mass T2 ≤ delta ∧ (jlaw k).mass T2 - (jlaw k).mass T1 ≤ delta
  rw [mass_partition (jlaw k) K T1, mass_partition (jlaw k) K T2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  constructor
  · calc _ ≤ ∑ w ∈ ((jlaw k).weights.map fun y => K y.1).toFinset, delta * (jlaw k).mass (fun u => True ∧ K u = w) :=
          Finset.sum_le_sum (fun w _ => (fiber w).1)
      _ = delta := by rw [← Finset.mul_sum, hone, mul_one]
  · calc _ ≤ ∑ w ∈ ((jlaw k).weights.map fun y => K y.1).toFinset, delta * (jlaw k).mass (fun u => True ∧ K u = w) :=
          Finset.sum_le_sum (fun w _ => (fiber w).2)
      _ = delta := by rw [← Finset.mul_sum, hone, mul_one]

theorem exec_mix_zero (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    pexecution (mixP RP RPL 0) E .simulated ctx C d = pexecution RP E .simulated ctx C d := by
  unfold pexecution pscheduledExecution
  rw [psched_congr (mixP RP RPL 0) RP rfl E d d rfl rfl (fun _ => True)
    (fun m _ => ⟨(mix_ge RP RPL 0 m (Nat.not_lt_zero m)).1, (mix_ge RP RPL 0 m (Nat.not_lt_zero m)).2, rfl, rfl⟩)
    C _ _ _ 0 0 0 (callsOK_all _ C 0 (fun _ _ => trivial))]
  all_goals rfl

theorem exec_mix_n (hb : RPL.base = RP.base) (n : Nat) (C : Campaign Public Witness Request Publication Q A Ctx)
    (hC : CallsBelow n C) (d : Draw Secrets Q A Seed) :
    pexecution (mixP RP RPL n) E .simulated ctx C d = pexecution RPL E .simulated ctx C d := by
  unfold pexecution pscheduledExecution
  rw [psched_congr (mixP RP RPL n) RPL hb.symm E d d rfl rfl (fun m => m < n)
    (fun m hm => ⟨(mix_lt RP RPL n m hm).1, (mix_lt RP RPL n m hm).2, rfl, rfl⟩) C _ _ _ 0 0 0 hC, hb]
  all_goals rfl

/-- T2. THE TRANSPORT: for a campaign with at most `n` honest-call requests on
every branch, every visible test moves by at most `n * delta` between the
`RP`-simulated and the `RPL`-simulated world. -/
theorem swap_transport (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) (hd : 0 ≤ delta)
    (hS : SimSwapClose RP RPL jlaw delta) (law : Law (Draw Secrets Q A Seed)) (hR : SwapResample law jlaw)
    (n : Nat) (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    distributionDistance (law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution RPL E .simulated ctx C d)))) ≤ n * delta := by
  have chain := distance_chain
    (fun i => law.mass (fun d => test (pobservation (pexecution (mixP RP RPL i) E .simulated ctx C d))))
    (fun _ => delta) n (fun i _ => hybrid_step RP RPL E ctx jlaw delta hd hS law hR C test i)
  rw [sumCalls_const] at chain
  simp only [exec_mix_zero RP RPL E ctx C, exec_mix_n RP RPL E ctx hS.1 n C hC] at chain
  exact chain

/-- T2 corollary: the privacy lane's transport for `RP` gives the transport for
`RPL`, with `n * delta` added. -/
theorem transport_swap (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) (hd : 0 ≤ delta)
    (hS : SimSwapClose RP RPL jlaw delta) (law : Law (Draw Secrets Q A Seed)) (hR : SwapResample law jlaw)
    (n : Nat) (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C) (eps0 : ℚ)
    (hT : VisibleTransportFor RP E ctx law C eps0) :
    VisibleTransportFor RPL E ctx law C (eps0 + n * delta) := by
  intro test
  have h1 := hT test
  have h2 := swap_transport RP RPL E ctx jlaw delta hd hS law hR n C hC test
  rw [hS.1]
  exact le_trans (distance_triangle _ _ _) (add_le_add h1 h2)

end Transport

end AspisRR.RealSwap

#check @AspisRR.RealSwap.SimSwapClose
#check @AspisRR.RealSwap.SwapResample
#check @AspisRR.RealSwap.runFrom_view
#check @AspisRR.RealSwap.hybrid_step
#check @AspisRR.RealSwap.swap_transport
#check @AspisRR.RealSwap.transport_swap
#check @AspisRR.RealSwap.simSwapClose_one
#check @AspisRR.RealSwap.simSwapClose_refl
#print axioms AspisRR.RealSwap.runFrom_view
#print axioms AspisRR.RealSwap.runFrom_agree
#print axioms AspisRR.RealSwap.psched_pre
#print axioms AspisRR.RealSwap.mass_partition
#print axioms AspisRR.RealSwap.hybrid_step
#print axioms AspisRR.RealSwap.swap_transport
#print axioms AspisRR.RealSwap.transport_swap
#print axioms AspisRR.RealSwap.simSwapClose_one
#print axioms AspisRR.RealSwap.simSwapClose_refl
