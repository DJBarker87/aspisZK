import R2LAsm2CampaignGen
import CampOwnEndpoints

/-!
# FixChainPost — Generic Post-Processing Reduction Theorem (Audit 28 HIGH-2, Part 1)

Proves Part (1) of the Audit 28 HIGH-2 fix: if an adaptive observer `C'` receives
`f(public data, wire, H)` instead of the raw `wire`, where `f` reads only public data
`pubOf c r` and the core `wire` and makes at most `Qf` oracle queries (`∀ x w H, queries H (f x w) ≤ Qf`),
then `C'` compiles to a wire-observing campaign `C := compilePost pubOf E.contextStep f Qf C' c0`
of class `ManySpend.CampOwn.Class C (q + n * Qf) k n p` whose observation projects
deterministically (via `projectObs`) to `C'`'s exact post-processed observation on every draw `d`,
in both the real world (both `pexecution` and `campaignLoopGen` / `emittedQuickCampaignObs`)
and the programmed simulated world.

Consequently, for every law `L` and distinguisher `testPost`, the post-processed observer's
advantage is identically equal to (hence at most) that of the wire-observing campaign `C`
with `q + n * Qf` queries.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.FixChain

open Classical
open HonestCall HonestCall.Rev2
open ManySpend.CampaignBound ManySpend.FiniteTree ManySpend.TraceFold
open PTOP.R2L.Asm2

/-! ## Post-Processed Campaign and Observable Transcript -/

/-- An adaptive observer whose honest `.call` replies are post-processed outputs
`Reply PubOut` (never the raw `Wire`). Its own `.prove` and `.submit` actions remain
over `Wire` (with the same `Environment`). -/
inductive PostCampaign (Public Witness Request Wire PubOut Q A Ctx : Type) where
  | stop : Bool → PostCampaign Public Witness Request Wire PubOut Q A Ctx
  | ask : Q → (A → PostCampaign Public Witness Request Wire PubOut Q A Ctx) →
      PostCampaign Public Witness Request Wire PubOut Q A Ctx
  | call : Request → (deliver : Bool) →
      (Option (Reply PubOut) → PostCampaign Public Witness Request Wire PubOut Q A Ctx) →
      PostCampaign Public Witness Request Wire PubOut Q A Ctx
  | prove : Public → Witness → (Reply Wire → PostCampaign Public Witness Request Wire PubOut Q A Ctx) →
      PostCampaign Public Witness Request Wire PubOut Q A Ctx
  | submit : Program Q A Wire → (Bool → PostCampaign Public Witness Request Wire PubOut Q A Ctx) →
      PostCampaign Public Witness Request Wire PubOut Q A Ctx
  | advance : Ctx → PostCampaign Public Witness Request Wire PubOut Q A Ctx →
      PostCampaign Public Witness Request Wire PubOut Q A Ctx

/-- Observable transcript of a post-processed observer: honest `.reply` carries only
`Reply PubOut` (never `Wire`), and the post-processor's internal oracle queries are hidden. -/
inductive PostSeen (Public Request Wire PubOut Q A Ctx : Type) where
  | answer : Q → A → PostSeen Public Request Wire PubOut Q A Ctx
  | called : Request → PostSeen Public Request Wire PubOut Q A Ctx
  | reply : Reply PubOut → PostSeen Public Request Wire PubOut Q A Ctx
  | proved : Public → Reply Wire → PostSeen Public Request Wire PubOut Q A Ctx
  | verdict : Wire → Bool → PostSeen Public Request Wire PubOut Q A Ctx
  | context : Ctx → PostSeen Public Request Wire PubOut Q A Ctx

/-- Syntactic resource bound for `PostCampaign`, mirroring `ManySpend.CampaignBound.CBounded`. -/
def CBoundedPost {Public Witness Request Wire PubOut Q A Ctx : Type} :
    PostCampaign Public Witness Request Wire PubOut Q A Ctx → Nat → Nat → Nat → Nat → Prop
  | .stop _, _, _, _, _ => True
  | .ask _ next, r, s, c, p => 1 ≤ r ∧ ∀ a, CBoundedPost (next a) (r - 1) s c p
  | .call _ _ next, r, s, c, p => 1 ≤ c ∧ ∀ x, CBoundedPost (next x) r s (c - 1) p
  | .prove _ _ next, r, s, c, p => 1 ≤ p ∧ ∀ y, CBoundedPost (next y) r s c (p - 1)
  | .submit code next, r, s, c, p =>
      1 ≤ s ∧ ∃ k, k ≤ r ∧ (∀ H : Q → A, queries H code ≤ k) ∧
        ∀ v, CBoundedPost (next v) (r - k) (s - 1) c p
  | .advance _ next, r, s, c, p => CBoundedPost next r s c p

/-- Map non-reply `Seen` entries (used for `.answer` entries from `.prove`/`.submit`). -/
def seenToPostSeen {Public Request Wire PubOut Q A Ctx : Type} :
    Seen Public Request Wire Q A Ctx → PostSeen Public Request Wire PubOut Q A Ctx
  | .answer q a => .answer q a
  | .called r => .called r
  | .reply _ => .reply none
  | .proved x rep => .proved x rep
  | .verdict pub v => .verdict pub v
  | .context c => .context c

/-! ## Compilation to a Wire-Observing Campaign & Query Budget Theorem -/

/-- Compile a post-processed observer `C'` into a wire-observing `HonestCall.Campaign`
that receives each honest `wire`, immediately computes `cap Qf (f (pubOf c r) wire)`
via ordinary `.ask` queries, and feeds the resulting `Reply PubOut` into `C'`. -/
def compilePost {Public Witness Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (contextStep : Ctx → Ctx → Ctx)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (Qf : Nat) :
    PostCampaign Public Witness Request Wire PubOut Q A Ctx → Ctx →
    Campaign Public Witness Request Wire Q A Ctx
  | .stop b, _ => .stop b
  | .ask q next, c => .ask q (fun a => compilePost pubOf contextStep f Qf (next a) c)
  | .call r deliver next, c =>
      .call r deliver (fun optReply =>
        match optReply with
        | none => compilePost pubOf contextStep f Qf (next none) c
        | some none => compilePost pubOf contextStep f Qf (next (some none)) c
        | some (some wire) =>
            unrollI
              (fun optOut =>
                let out : Reply PubOut := match optOut with
                  | some o => o
                  | none => none
                compilePost pubOf contextStep f Qf (next (some out)) c)
              (cap Qf (f (pubOf c r) wire)))
  | .prove x w next, c => .prove x w (fun rep => compilePost pubOf contextStep f Qf (next rep) c)
  | .submit code next, c => .submit code (fun v => compilePost pubOf contextStep f Qf (next v) c)
  | .advance proposed next, c =>
      .advance proposed (compilePost pubOf contextStep f Qf next (contextStep c proposed))

theorem unrollI_cap_cbounded {Public Witness Request Wire Q A Ctx R : Type}
    (Qf : Nat) (prog : Program Q A R)
    (K : Option R → Campaign Public Witness Request Wire Q A Ctx)
    (r s c p : Nat) (hK : ∀ x, CBounded (K x) r s c p) :
    CBounded (unrollI K (cap Qf prog)) (r + Qf) s c p := by
  induction Qf generalizing prog with
  | zero =>
    cases prog with
    | done v => simpa [cap, unrollI] using hK (some v)
    | ask q next => simpa [cap, unrollI] using hK none
  | succ Qf ih =>
    cases prog with
    | done v =>
      simp only [cap, unrollI]
      exact cbounded_mono _ _ _ _ _ _ _ _ _ (hK (some v)) (by omega) le_rfl le_rfl le_rfl
    | ask q next =>
      simp only [cap, unrollI, CBounded]
      refine ⟨by omega, fun a => ?_⟩
      have hsub : r + (Qf + 1) - 1 = r + Qf := by omega
      rw [hsub]
      exact ih (next a)

/-- Query-budget preservation: compiling a post-processed campaign `C'` of class `(q, k, n, p)`
with post-processor cap `Qf` produces a wire-observing campaign of class `(q + n * Qf, k, n, p)`. -/
theorem compilePost_cbounded {Public Witness Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (contextStep : Ctx → Ctx → Ctx)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (Qf : Nat)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx) :
    ∀ (c0 : Ctx) (q k n p : Nat),
      CBoundedPost C' q k n p →
      ManySpend.CampOwn.Class (compilePost pubOf contextStep f Qf C' c0) (q + n * Qf) k n p := by
  induction C' with
  | stop b =>
    intro c0 q k n p _
    trivial
  | ask addr next ih =>
    intro c0 q k n p h
    obtain ⟨hq, hnext⟩ := h
    simp only [ManySpend.CampOwn.Class, compilePost, CBounded]
    refine ⟨by omega, fun a => ?_⟩
    have h1 := ih a c0 (q - 1) k n p (hnext a)
    have hsub : q + n * Qf - 1 = q - 1 + n * Qf := by omega
    rw [hsub]
    exact h1
  | call req del next ih =>
    intro c0 q k n p h
    obtain ⟨hn, hnext⟩ := h
    simp only [ManySpend.CampOwn.Class, compilePost, CBounded]
    refine ⟨hn, fun optReply => ?_⟩
    have hmul : q + (n - 1) * Qf + Qf = q + n * Qf := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.succ_sub_one, Nat.succ_mul]
        omega
    cases optReply with
    | none =>
      exact cbounded_mono _ _ _ _ _ _ _ _ _ (ih none c0 q k (n - 1) p (hnext none))
        (by omega) le_rfl le_rfl le_rfl
    | some rep =>
      cases rep with
      | none =>
        exact cbounded_mono _ _ _ _ _ _ _ _ _ (ih (some none) c0 q k (n - 1) p (hnext (some none)))
          (by omega) le_rfl le_rfl le_rfl
      | some wire =>
        rw [← hmul]
        apply unrollI_cap_cbounded
        intro optOut
        cases optOut with
        | none => exact ih (some none) c0 q k (n - 1) p (hnext (some none))
        | some out => exact ih (some out) c0 q k (n - 1) p (hnext (some out))
  | prove x w next ih =>
    intro c0 q k n p h
    obtain ⟨hp, hnext⟩ := h
    simp only [ManySpend.CampOwn.Class, compilePost, CBounded]
    exact ⟨hp, fun rep => ih rep c0 q k n (p - 1) (hnext rep)⟩
  | submit code next ih =>
    intro c0 q k n p h
    obtain ⟨hk1, m, hm, hqcode, hnext⟩ := h
    simp only [ManySpend.CampOwn.Class, compilePost, CBounded]
    refine ⟨hk1, m, by omega, hqcode, fun v => ?_⟩
    have hsub : q + n * Qf - m = q - m + n * Qf := by omega
    rw [hsub]
    exact ih v c0 (q - m) (k - 1) n p (hnext v)
  | advance proposed next ih =>
    intro c0 q k n p h
    exact ih (contextStep c0 proposed) q k n p h

/-! ## Deterministic Projection from Wire Observation to Post-Processed Observation -/

/-- Consume the `.answer` entries produced by running `cap Qf (f x wire)` from the
front of a `Seen` list, returning the post-processed reply and the remaining entries. -/
def consumeCapProg {Public Request Wire PubOut Q A Ctx : Type} :
    Program Q A (Option (Reply PubOut)) → List (Seen Public Request Wire Q A Ctx) →
    Reply PubOut × List (Seen Public Request Wire Q A Ctx)
  | .done (some out), rest => (out, rest)
  | .done none, rest => (none, rest)
  | .ask _ next, .answer _ a :: rest => consumeCapProg (next a) rest
  | .ask _ _, rest => (none, rest)

theorem consumeCapProg_length_le {Public Request Wire PubOut Q A Ctx : Type} :
    ∀ (prog : Program Q A (Option (Reply PubOut))) (l : List (Seen Public Request Wire Q A Ctx)),
      (consumeCapProg prog l).2.length ≤ l.length
  | .done (some _), _ => le_rfl
  | .done none, _ => le_rfl
  | .ask _ _, [] => le_rfl
  | .ask _ next, .answer _ a :: rest =>
      Nat.le_trans (consumeCapProg_length_le (next a) rest) (Nat.le_succ _)
  | .ask _ _, .called _ :: _ => le_rfl
  | .ask _ _, .reply _ :: _ => le_rfl
  | .ask _ _, .proved _ _ :: _ => le_rfl
  | .ask _ _, .verdict _ _ :: _ => le_rfl
  | .ask _ _, .context _ :: _ => le_rfl

/-- Deterministically project a wire-level visible transcript to the post-processed
observer's transcript: replaces every `.called r :: .reply (some wire) :: fAnswers`
segment by `.called r :: .reply out` without exposing `wire` or `f`'s queries. -/
def projectSeen {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (Qf : Nat) :
    Ctx → List (Seen Public Request Wire Q A Ctx) →
    List (PostSeen Public Request Wire PubOut Q A Ctx)
  | _, [] => []
  | c, .answer q a :: rest =>
      .answer q a :: projectSeen pubOf f Qf c rest
  | c, .called r :: .reply (some wire) :: rest =>
      let z := consumeCapProg (cap Qf (f (pubOf c r) wire)) rest
      .called r :: .reply z.1 :: projectSeen pubOf f Qf c z.2
  | c, .called r :: .reply none :: rest =>
      .called r :: .reply none :: projectSeen pubOf f Qf c rest
  | c, .called r :: rest =>
      .called r :: projectSeen pubOf f Qf c rest
  | c, .reply _ :: rest =>
      .reply none :: projectSeen pubOf f Qf c rest
  | c, .proved x rep :: rest =>
      .proved x rep :: projectSeen pubOf f Qf c rest
  | c, .verdict pub v :: rest =>
      .verdict pub v :: projectSeen pubOf f Qf c rest
  | _, .context c' :: rest =>
      .context c' :: projectSeen pubOf f Qf c' rest
termination_by _ l => l.length
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have h := consumeCapProg_length_le (cap Qf (f (pubOf c r) wire)) rest
    omega

def projectObs {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (Qf : Nat) (c0 : Ctx)
    (obs : Bool × List (Seen Public Request Wire Q A Ctx)) :
    Bool × List (PostSeen Public Request Wire PubOut Q A Ctx) :=
  (obs.1, projectSeen pubOf f Qf c0 obs.2)

private theorem projectSeen_nil {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c : Ctx) :
    projectSeen pubOf f Qf c [] = [] := by
  rw [projectSeen]

private theorem projectSeen_answer {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c : Ctx)
    (q : Q) (a : A) (rest : List (Seen Public Request Wire Q A Ctx)) :
    projectSeen pubOf f Qf c (.answer q a :: rest) =
      .answer q a :: projectSeen pubOf f Qf c rest := by
  rw [projectSeen]

private theorem projectSeen_called_some {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c : Ctx)
    (r : Request) (wire : Wire) (rest : List (Seen Public Request Wire Q A Ctx)) :
    projectSeen pubOf f Qf c (.called r :: .reply (some wire) :: rest) =
      let z := consumeCapProg (cap Qf (f (pubOf c r) wire)) rest
      .called r :: .reply z.1 :: projectSeen pubOf f Qf c z.2 := by
  rw [projectSeen]

private theorem projectSeen_called_none {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c : Ctx)
    (r : Request) (rest : List (Seen Public Request Wire Q A Ctx)) :
    projectSeen pubOf f Qf c (.called r :: .reply none :: rest) =
      .called r :: .reply none :: projectSeen pubOf f Qf c rest := by
  rw [projectSeen]

private theorem projectSeen_proved {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c : Ctx)
    (x : Public) (rep : Reply Wire) (rest : List (Seen Public Request Wire Q A Ctx)) :
    projectSeen pubOf f Qf c (.proved x rep :: rest) =
      .proved x rep :: projectSeen pubOf f Qf c rest := by
  rw [projectSeen]

private theorem projectSeen_verdict {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c : Ctx)
    (pub : Wire) (v : Bool) (rest : List (Seen Public Request Wire Q A Ctx)) :
    projectSeen pubOf f Qf c (.verdict pub v :: rest) =
      .verdict pub v :: projectSeen pubOf f Qf c rest := by
  rw [projectSeen]

private theorem projectSeen_context {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat) (c c' : Ctx)
    (rest : List (Seen Public Request Wire Q A Ctx)) :
    projectSeen pubOf f Qf c (.context c' :: rest) =
      .context c' :: projectSeen pubOf f Qf c' rest := by
  rw [projectSeen]

private theorem projectSeen_called_nonReply {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (c : Ctx) (r : Request) (rest : List (Seen Public Request Wire Q A Ctx))
    (hne : ∀ rep tail, rest ≠ .reply rep :: tail) :
    projectSeen pubOf f Qf c (.called r :: rest) =
      .called r :: projectSeen pubOf f Qf c rest := by
  conv_lhs =>
    rw [projectSeen]
    · skip
    · exact fun wire tail h => hne (some wire) tail h
    · exact fun tail h => hne none tail h

private theorem projectSeen_append_answers {Public Request Wire PubOut Q A Ctx : Type}
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (c : Ctx) (l₁ l₂ : List (Seen Public Request Wire Q A Ctx))
    (hans : ∀ e ∈ l₁, ∃ q a, e = .answer q a) :
    projectSeen pubOf f Qf c (l₁ ++ l₂) =
      l₁.map seenToPostSeen ++ projectSeen pubOf f Qf c l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨q, a, rfl⟩ := hans e List.mem_cons_self
    simp only [List.cons_append, List.map_cons, seenToPostSeen]
    rw [projectSeen_answer, ih (fun e' he' => hans e' (List.mem_cons_of_mem _ he'))]

/-! ## Direct Post-Processed Execution against Any `ProgProvider` -/

/-- Run a post-processing program `f(pub, wire)` against the active (possibly programmed)
oracle, recording its reads as `.requester` in `OracleState` and updating `Store`/`SimStore`,
without emitting any `.answer` entries to the observer's transcript. -/
def runPostProg
    {Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) :
    Program Q A R → Store → SimStore → OracleState Q A →
    R × Store × SimStore × OracleState Q A
  | .done r, st, ss, s => (r, st, ss, s)
  | .ask q next, st, ss, s =>
      let a := effective s.patches H q
      runPostProg P H (next a) (P.observeRead q a st) (P.simObserveRead q a ss)
        { s with reads := (q, .requester) :: s.reads }

/-- Direct scheduled execution of a post-processed observer `C'` against any `ProgProvider RP`
(real or programmed simulated world). -/
def postPScheduledObs
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (mode : Nat → World)
    (d : Draw Secrets Q A Seed) :
    PostCampaign Public Witness Request Wire PubOut Q A Ctx →
    Ctx → Store → SimStore → Nat → Nat → Nat → OracleState Q A →
    Bool × List (PostSeen Public Request Wire PubOut Q A Ctx)
  | .stop b, _, _, _, _, _, _, _ => (b, [])
  | .ask q next, c, st, ss, i, j, o, s =>
      let a := effective s.patches d.oracle q
      let tail := postPScheduledObs RP E pubOf f mode d (next a) c
        (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss) i j o
        { s with reads := (q, .requester) :: s.reads }
      (tail.1, .answer q a :: tail.2)
  | .call r deliver next, c, st, ss, i, j, o, s =>
      let z := (pcheckedCall RP (mode i) d i c r st ss).runFrom d.oracle s
      match deliver, z.result.1 with
      | false, _ =>
          let tail := postPScheduledObs RP E pubOf f mode d (next none) c
            z.result.2.1 z.result.2.2 (i + 1) j o z.final
          (tail.1, .called r :: tail.2)
      | true, none =>
          let tail := postPScheduledObs RP E pubOf f mode d (next (some none)) c
            z.result.2.1 z.result.2.2 (i + 1) j o z.final
          (tail.1, .called r :: .reply none :: tail.2)
      | true, some wire =>
          let p := runPostProg RP.base d.oracle (f (pubOf c r) wire) z.result.2.1 z.result.2.2 z.final
          let tail := postPScheduledObs RP E pubOf f mode d (next (some p.1)) c
            p.2.1 p.2.2.1 (i + 1) j o p.2.2.2
          (tail.1, .called r :: .reply p.1 :: tail.2)
  | .prove x w next, c, st, ss, i, j, o, s =>
      let prog :=
        if @decide (RP.base.relation x w) (RP.base.relationDecidable x w) then
          E.ownProve c x w (d.ownCoins o)
        else .done none
      let z := (embed (external RP.base (.ownProver o) prog st ss)).runFrom d.oracle s
      let ans := (visible (entries z.journal)).map seenToPostSeen
      let tail := postPScheduledObs RP E pubOf f mode d (next z.result.1) c
        z.result.2.1 z.result.2.2 i j (o + 1) z.final
      (tail.1, ans ++ .proved x z.result.1 :: tail.2)
  | .submit code next, c, st, ss, i, j, o, s =>
      let z := (embed (external RP.base .requester code st ss)).runFrom d.oracle s
      let v := (embed (external RP.base (.verifier j) (E.verify z.result.1) z.result.2.1 z.result.2.2)).runFrom d.oracle z.final
      let ans := (visible (entries z.journal)).map seenToPostSeen
      let tail := postPScheduledObs RP E pubOf f mode d (next v.result.1) c
        v.result.2.1 v.result.2.2 i (j + 1) o v.final
      (tail.1, ans ++ .verdict z.result.1 v.result.1 :: tail.2)
  | .advance proposed next, c, st, ss, i, j, o, s =>
      let c' := E.contextStep c proposed
      let tail := postPScheduledObs RP E pubOf f mode d next c' st ss i j o s
      (tail.1, .context c' :: tail.2)

/-- Top-level post-processed execution observation in `.real` or `.simulated` world. -/
def postPExecutionObs
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (world : World) (c0 : Ctx)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    Bool × List (PostSeen Public Request Wire PubOut Q A Ctx) :=
  postPScheduledObs RP E pubOf f (fun _ => world) d C' c0 RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

private theorem visible_append_fix {Public Request Publication Q A Ctx : Type}
    (l₁ l₂ : List (Entry Public Request Publication Q A Ctx)) :
    visible (l₁ ++ l₂) = visible l₁ ++ visible l₂ :=
  List.filterMap_append

private theorem entries_read_step {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    entries ((PTrace.read o q next).runFrom H s).journal =
      .read o q (effective s.patches H q) ::
        entries ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal := by
  dsimp only [PTrace.runFrom]
  rw [entries_inl, entries_append]
  cases findPatch s.patches q <;> rfl

private theorem visible_entries_plift_silent
    {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (origin : Origin)
    (hsilent : ∀ (q : Q) (a : A), visibleEntry (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) (.read origin q a) = none)
    (prog : Program Q A R) :
    ∀ s, visible (entries ((plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) origin prog).runFrom H s).journal) = [] := by
  induction prog with
  | done r => intro s; rfl
  | ask q next ih =>
    intro s
    change visible (entries ((PTrace.read origin q (fun a => plift origin (next a))).runFrom H s).journal) = []
    rw [entries_read_step]
    simp only [visible, List.filterMap_cons, hsilent]
    exact ih (effective s.patches H q) { s with reads := (q, origin) :: s.reads }

private theorem visible_entries_external_silent
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (origin : Origin)
    (hsilent : ∀ (q : Q) (a : A), visibleEntry (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) (.read origin q a) = none)
    (prog : Program Q A R) :
    ∀ st ss s,
      visible (entries ((embed (external P origin prog st ss)).runFrom H s).journal) = [] := by
  induction prog with
  | done r => intro st ss s; rfl
  | ask q next ih =>
    intro st ss s
    change visible (entries ((PTrace.read origin q (fun a =>
      embed (external P origin (next a) (P.observeRead q a st) (P.simObserveRead q a ss)))).runFrom H s).journal) = []
    rw [entries_read_step]
    simp only [visible, List.filterMap_cons, hsilent]
    exact ih (effective s.patches H q)
      (P.observeRead q (effective s.patches H q) st)
      (P.simObserveRead q (effective s.patches H q) ss)
      { s with reads := (q, origin) :: s.reads }

private theorem visible_entries_external_answers
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (origin : Origin)
    (hvis : ∀ (q : Q) (a : A), visibleEntry (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) (.read origin q a) = some (.answer q a))
    (prog : Program Q A R) :
    ∀ st ss s e,
      e ∈ visible (entries ((embed (external P origin prog st ss)).runFrom H s).journal) →
      ∃ q a, e = .answer q a := by
  induction prog with
  | done r => intro st ss s e he; cases he
  | ask q next ih =>
    intro st ss s e he
    change e ∈ visible (entries ((PTrace.read origin q (fun a =>
      embed (external P origin (next a) (P.observeRead q a st) (P.simObserveRead q a ss)))).runFrom H s).journal) at he
    rw [entries_read_step] at he
    simp only [visible, List.filterMap_cons, hvis] at he
    rcases List.mem_cons.mp he with rfl | htail
    · exact ⟨q, effective s.patches H q, rfl⟩
    · exact ih (effective s.patches H q)
        (P.observeRead q (effective s.patches H q) st)
        (P.simObserveRead q (effective s.patches H q) ss)
        { s with reads := (q, origin) :: s.reads } e htail

private theorem visible_entries_pcheckedCall
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (w : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (s : OracleState Q A) :
    visible (entries ((pcheckedCall RP w d i c r st ss).runFrom d.oracle s).journal) = [.called r] := by
  cases w with
  | real =>
    simp only [pcheckedCall, checkedCall, embed]
    split_ifs
    · simp only [phaseCall, embed_bind, embed, PTrace.runFrom, runFrom_bind, entries_inl,
        entries_append]
      set z1 := (embed (lift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.sampler i)
        (RP.base.sampler i c r (RP.base.publicOf d.family c r) st (d.samplerCoins i)))).runFrom d.oracle s
      have h1 : visible (entries z1.journal) = [] :=
        visible_entries_plift_silent (Public := Public) (Request := Request)
          (Publication := Publication) (Ctx := Ctx) d.oracle (.sampler i) (fun _ _ => rfl)
          (RP.base.sampler i c r (RP.base.publicOf d.family c r) st (d.samplerCoins i)) s
      have h2 := visible_entries_plift_silent (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) d.oracle (.code i) (fun _ _ => rfl)
        (RP.base.code i c r (RP.base.publicOf d.family c r)
          (RP.base.witnessFor d.family c r) z1.result.1 z1.result.2 (d.codeCoins i)) z1.final
      simp only [plift, Provider.honest, visible, List.filterMap_cons, List.filterMap_append,
        visibleEntry] at h1 h2 ⊢
      change Seen.called r :: (List.filterMap visibleEntry (entries z1.journal) ++
        List.filterMap visibleEntry (entries ((embed (lift (.code i)
          (RP.base.code i c r (RP.base.publicOf d.family c r)
            (RP.base.witnessFor d.family c r) z1.result.1 z1.result.2 (d.codeCoins i)))).runFrom d.oracle z1.final).journal) ++ []) = [Seen.called r]
      rw [h1, h2]
      rfl
    · simp only [embed, PTrace.runFrom, entries_inl, entries_nil, visible, List.filterMap_cons,
        List.filterMap_nil, visibleEntry]
  | simulated =>
    simp only [pcheckedCall]
    split_ifs
    · simp only [simPhaseCall, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
        entries_map_inr]
      set z1 := (plift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.simulator i .sampler)
        (RP.simulateP.sampler i c r (RP.base.publicOf d.family c r) ss (d.simSamplerCoins i))).runFrom d.oracle s
      have h1 : visible (entries z1.journal) = [] :=
        visible_entries_plift_silent (Public := Public) (Request := Request)
          (Publication := Publication) (Ctx := Ctx) d.oracle (.simulator i .sampler) (fun _ _ => rfl)
          (RP.simulateP.sampler i c r (RP.base.publicOf d.family c r) ss (d.simSamplerCoins i)) s
      have h2 := visible_entries_plift_silent (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) d.oracle (.simulator i .code) (fun _ _ => rfl)
        (RP.simulateP.code i c r (RP.base.publicOf d.family c r) z1.result.1 z1.result.2 (d.simCodeCoins i)) z1.final
      simp only [visible, List.filterMap_cons, List.filterMap_append,
        visibleEntry] at h1 h2 ⊢
      rw [h1, h2]
      rfl
    · simp only [PTrace.runFrom, entries_inl, entries_nil, visible, List.filterMap_cons,
        List.filterMap_nil, visibleEntry]

private theorem pscheduled_visible_head_ne_reply
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) :
    ∀ rep tail,
      visible (entries ((pscheduled RP E mode d C c st ss i j o).runFrom d.oracle s).journal) ≠
        .reply rep :: tail := by
  intro rep tail h
  cases C with
  | stop b =>
    simp [pscheduled, PTrace.runFrom, entries, visible] at h
  | ask q next =>
    dsimp only [pscheduled] at h
    rw [entries_read_step] at h
    simp [visible, visibleEntry] at h
  | call r deliver next =>
    simp only [pscheduled, runFrom_bind, entries_append, visible_append_fix,
      visible_entries_pcheckedCall] at h
    simp at h
  | prove x w next =>
    simp only [pscheduled, runFrom_bind, entries_append, visible_append_fix,
      PTrace.runFrom, entries_inl] at h
    set ans := visible (entries ((embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w) then
        E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom d.oracle s).journal)
    cases hans : ans with
    | nil =>
      rw [hans] at h
      simp [visible, visibleEntry] at h
    | cons hd tl =>
      have hmem : hd ∈ ans := by rw [hans]; exact List.mem_cons_self
      obtain ⟨q, a, rfl⟩ := visible_entries_external_answers RP.base d.oracle (.ownProver o)
        (fun _ _ => rfl) _ st ss s hd hmem
      rw [hans] at h
      simp at h
  | submit code next =>
    simp only [pscheduled, runFrom_bind, entries_append, visible_append_fix,
      PTrace.runFrom, entries_inl] at h
    set ans := visible (entries ((embed (external RP.base .requester code st ss)).runFrom d.oracle s).journal)
    have hv := visible_entries_external_silent RP.base d.oracle (.verifier j) (fun _ _ => rfl)
      (E.verify ((embed (external RP.base .requester code st ss)).runFrom d.oracle s).result.1)
      ((embed (external RP.base .requester code st ss)).runFrom d.oracle s).result.2.1
      ((embed (external RP.base .requester code st ss)).runFrom d.oracle s).result.2.2
      ((embed (external RP.base .requester code st ss)).runFrom d.oracle s).final
    rw [hv, List.nil_append] at h
    cases hans : ans with
    | nil =>
      rw [hans] at h
      simp [visible, visibleEntry] at h
    | cons hd tl =>
      have hmem : hd ∈ ans := by rw [hans]; exact List.mem_cons_self
      obtain ⟨q, a, rfl⟩ := visible_entries_external_answers RP.base d.oracle .requester
        (fun _ _ => rfl) code st ss s hd hmem
      rw [hans] at h
      simp at h
  | advance proposed next =>
    simp [pscheduled, PTrace.runFrom, entries, visible, visibleEntry] at h

private theorem unrollI_cap_pscheduled
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (K : Option (Reply PubOut) → Campaign Public Witness Request Wire Q A Ctx)
    (c : Ctx) (i j o : Nat) :
    ∀ (Qf : Nat) (prog : Program Q A (Reply PubOut)) (st : Store) (ss : SimStore) (s : OracleState Q A),
      queries (effective s.patches d.oracle) prog ≤ Qf →
      let p := runPostProg RP.base d.oracle prog st ss s
      let z := (pscheduled RP E mode d (unrollI K (cap Qf prog)) c st ss i j o).runFrom d.oracle s
      let tail := (pscheduled RP E mode d (K (some p.1)) c p.2.1 p.2.2.1 i j o).runFrom d.oracle p.2.2.2
      z.result.1 = tail.result.1 ∧
      consumeCapProg (cap Qf prog) (visible (entries z.journal)) =
        (p.1, visible (entries tail.journal)) := by
  intro Qf
  induction Qf with
  | zero =>
    intro prog st ss s hq
    cases prog with
    | done r =>
      exact ⟨rfl, rfl⟩
    | ask q next =>
      simp only [queries] at hq
      omega
  | succ Qf ih =>
    intro prog st ss s hq
    cases prog with
    | done r =>
      exact ⟨rfl, rfl⟩
    | ask q next =>
      simp only [queries] at hq
      have hq' : queries (effective s.patches d.oracle) (next (effective s.patches d.oracle q)) ≤ Qf :=
        Nat.le_of_succ_le_succ (by simpa [Nat.add_comm] using hq)
      have hstep := ih (next (effective s.patches d.oracle q))
        (RP.base.observeRead q (effective s.patches d.oracle q) st)
        (RP.base.simObserveRead q (effective s.patches d.oracle q) ss)
        { s with reads := (q, .requester) :: s.reads } hq'
      dsimp only [cap, unrollI, pscheduled, runPostProg]
      refine ⟨?_, ?_⟩
      · exact hstep.1
      · rw [entries_read_step]
        simp only [visible, List.filterMap_cons, visibleEntry, consumeCapProg]
        exact hstep.2

/-- Exact pointwise observation identity for ANY `ProgProvider RP` (real or simulated):
the direct post-processed execution of `C'` equals `projectObs` of `pscheduled` on
`compilePost pubOf E.contextStep f Qf C' c`. -/
theorem postPScheduledObs_eq_projectObs
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (hf : ∀ x w H, queries H (f x w) ≤ Qf)
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      postPScheduledObs RP E pubOf f mode d C' c st ss i j o s =
      projectObs pubOf f Qf c
        (let z := (pscheduled RP E mode d (compilePost pubOf E.contextStep f Qf C' c) c st ss i j o).runFrom d.oracle s
         (z.result.1, visible (entries z.journal))) := by
  induction C' with
  | stop b =>
    intro c st ss i j o s
    simp only [postPScheduledObs, compilePost, pscheduled, PTrace.runFrom, entries, visible, projectObs]
    rw [Prod.mk.injEq]
    exact ⟨rfl, (projectSeen_nil pubOf f Qf c).symm⟩
  | ask q next ih =>
    intro c st ss i j o s
    dsimp only [postPScheduledObs, compilePost, pscheduled, projectObs]
    rw [entries_read_step]
    simp only [visible, List.filterMap_cons, visibleEntry]
    rw [projectSeen_answer]
    have h := ih (effective s.patches d.oracle q) c
      (RP.base.observeRead q (effective s.patches d.oracle q) st)
      (RP.base.simObserveRead q (effective s.patches d.oracle q) ss)
      i j o { s with reads := (q, .requester) :: s.reads }
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h, congrArg (.answer q (effective s.patches d.oracle q) :: ·) (congrArg Prod.snd h)⟩
  | call r deliver next ih =>
    intro c st ss i j o s
    rw [postPScheduledObs.eq_def, compilePost]
    dsimp only [pscheduled, projectObs]
    rw [runFrom_bind]
    set z1 := (pcheckedCall RP (mode i) d i c r st ss).runFrom d.oracle s
    have hcallVis : visible (entries z1.journal) = [.called r] :=
      visible_entries_pcheckedCall RP (mode i) d i c r st ss s
    cases deliver with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PTrace.runFrom, entries_append, entries_inl,
        visible_append_fix, hcallVis, List.singleton_append]
      change ((postPScheduledObs RP E pubOf f mode d (next none) c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final).1,
        .called r :: (postPScheduledObs RP E pubOf f mode d (next none) c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final).2) =
        ((PTrace.runFrom d.oracle (pscheduled RP E mode d (compilePost pubOf E.contextStep f Qf (next none) c) c
            z1.result.2.1 z1.result.2.2 (i + 1) j o) z1.final).result.1,
          projectSeen pubOf f Qf c (.called r :: visible (entries (PTrace.runFrom d.oracle
            (pscheduled RP E mode d (compilePost pubOf E.contextStep f Qf (next none) c) c
              z1.result.2.1 z1.result.2.2 (i + 1) j o) z1.final).journal)))
      have hne := pscheduled_visible_head_ne_reply RP E mode d
        (compilePost pubOf E.contextStep f Qf (next none) c) c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final
      rw [projectSeen_called_nonReply pubOf f Qf c r _ hne]
      have h := ih none c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final
      dsimp only [projectObs] at h
      rw [Prod.mk.injEq]
      exact ⟨congrArg Prod.fst h, congrArg (.called r :: ·) (congrArg Prod.snd h)⟩
    | true =>
      cases hrep : z1.result.1 with
      | none =>
        simp only [↓reduceIte, PTrace.runFrom, entries_append, entries_inl,
          visible_append_fix, hcallVis, List.singleton_append, hrep]
        change ((postPScheduledObs RP E pubOf f mode d (next (some none)) c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final).1,
          .called r :: .reply none :: (postPScheduledObs RP E pubOf f mode d (next (some none)) c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final).2) =
          ((PTrace.runFrom d.oracle (pscheduled RP E mode d (compilePost pubOf E.contextStep f Qf (next (some none)) c) c
              z1.result.2.1 z1.result.2.2 (i + 1) j o) z1.final).result.1,
            projectSeen pubOf f Qf c (.called r :: .reply none :: visible (entries (PTrace.runFrom d.oracle
              (pscheduled RP E mode d (compilePost pubOf E.contextStep f Qf (next (some none)) c) c
                z1.result.2.1 z1.result.2.2 (i + 1) j o) z1.final).journal)))
        rw [projectSeen_called_none]
        have h := ih (some none) c z1.result.2.1 z1.result.2.2 (i + 1) j o z1.final
        dsimp only [projectObs] at h
        rw [Prod.mk.injEq]
        exact ⟨congrArg Prod.fst h, congrArg (fun l => .called r :: .reply none :: l) (congrArg Prod.snd h)⟩
      | some wire =>
        simp only [↓reduceIte, PTrace.runFrom, entries_append, entries_inl,
          visible_append_fix, hcallVis, List.singleton_append, hrep]
        set K : Option (Reply PubOut) → Campaign Public Witness Request Wire Q A Ctx :=
          fun optOut =>
            let out : Reply PubOut := match optOut with | some o => o | none => none
            compilePost pubOf E.contextStep f Qf (next (some out)) c
        set p := runPostProg RP.base d.oracle (f (pubOf c r) wire) z1.result.2.1 z1.result.2.2 z1.final
        change ((postPScheduledObs RP E pubOf f mode d (next (some p.1)) c p.2.1 p.2.2.1 (i + 1) j o p.2.2.2).1,
          .called r :: .reply p.1 :: (postPScheduledObs RP E pubOf f mode d (next (some p.1)) c p.2.1 p.2.2.1 (i + 1) j o p.2.2.2).2) =
          ((PTrace.runFrom d.oracle (pscheduled RP E mode d (unrollI K (cap Qf (f (pubOf c r) wire))) c
              z1.result.2.1 z1.result.2.2 (i + 1) j o) z1.final).result.1,
            projectSeen pubOf f Qf c (.called r :: .reply (some wire) :: visible (entries (PTrace.runFrom d.oracle
              (pscheduled RP E mode d (unrollI K (cap Qf (f (pubOf c r) wire))) c
                z1.result.2.1 z1.result.2.2 (i + 1) j o) z1.final).journal)))
        rw [projectSeen_called_some]
        have hu := unrollI_cap_pscheduled RP E mode d K
          c (i + 1) j o Qf (f (pubOf c r) wire) z1.result.2.1 z1.result.2.2 z1.final
          (hf (pubOf c r) wire (effective z1.final.patches d.oracle))
        have h := ih (some p.1) c p.2.1 p.2.2.1 (i + 1) j o p.2.2.2
        dsimp only [projectObs] at h
        rw [hu.1, hu.2, Prod.mk.injEq]
        exact ⟨congrArg Prod.fst h,
          congrArg (fun l => .called r :: .reply p.1 :: l) (congrArg Prod.snd h)⟩
  | prove x w next ih =>
    intro c st ss i j o s
    dsimp only [postPScheduledObs, compilePost, pscheduled, projectObs]
    rw [runFrom_bind]
    set prog := if @decide (RP.base.relation x w) (RP.base.relationDecidable x w) then
      E.ownProve c x w (d.ownCoins o) else .done none
    set z1 := (embed (external RP.base (.ownProver o) prog st ss)).runFrom d.oracle s
    simp only [PTrace.runFrom, entries_append, entries_inl, visible_append_fix]
    have hans := visible_entries_external_answers RP.base d.oracle (.ownProver o) (fun _ _ => rfl) prog st ss s
    rw [projectSeen_append_answers pubOf f Qf c _ _ hans]
    simp only [visible, List.filterMap_cons, visibleEntry]
    rw [projectSeen_proved]
    have h := ih z1.result.1 c z1.result.2.1 z1.result.2.2 i j (o + 1) z1.final
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h,
      congrArg (fun l => (visible (entries z1.journal)).map seenToPostSeen ++ .proved x z1.result.1 :: l)
        (congrArg Prod.snd h)⟩
  | submit code next ih =>
    intro c st ss i j o s
    dsimp only [compilePost]
    dsimp only [postPScheduledObs, pscheduled, projectObs]
    simp only [runFrom_bind]
    set z1 := (embed (external RP.base .requester code st ss)).runFrom d.oracle s
    set v1 := (embed (external RP.base (.verifier j) (E.verify z1.result.1) z1.result.2.1 z1.result.2.2)).runFrom d.oracle z1.final
    simp only [PTrace.runFrom, entries_append, entries_inl, visible_append_fix]
    have hv := visible_entries_external_silent RP.base d.oracle (.verifier j) (fun _ _ => rfl)
      (E.verify z1.result.1) z1.result.2.1 z1.result.2.2 z1.final
    rw [hv, List.nil_append]
    have hans := visible_entries_external_answers RP.base d.oracle .requester (fun _ _ => rfl) code st ss s
    rw [projectSeen_append_answers pubOf f Qf c _ _ hans]
    simp only [visible, List.filterMap_cons, visibleEntry]
    rw [projectSeen_verdict]
    have h := ih v1.result.1 c v1.result.2.1 v1.result.2.2 i (j + 1) o v1.final
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h,
      congrArg (fun l => (visible (entries z1.journal)).map seenToPostSeen ++ .verdict z1.result.1 v1.result.1 :: l)
        (congrArg Prod.snd h)⟩
  | advance proposed next ih =>
    intro c st ss i j o s
    dsimp only [postPScheduledObs, compilePost, pscheduled, PTrace.runFrom, projectObs]
    simp only [entries_inl, visible, List.filterMap_cons, visibleEntry]
    rw [projectSeen_context]
    have h := ih (E.contextStep c proposed) st ss i j o s
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h,
      congrArg (.context (E.contextStep c proposed) :: ·) (congrArg Prod.snd h)⟩

theorem postPExecutionObs_eq_projectObs
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (hf : ∀ x w H, queries H (f x w) ≤ Qf)
    (world : World) (c0 : Ctx)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    postPExecutionObs RP E pubOf f world c0 C' d =
    projectObs pubOf f Qf c0
      (pobservation (pexecution RP E world c0 (compilePost pubOf E.contextStep f Qf C' c0) d)) :=
  postPScheduledObs_eq_projectObs RP E pubOf f Qf hf (fun _ => world) d C' c0
    RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

/-! ## Generic Post-Processing Advantage Reduction (Part 1 Headline) -/

/-- **Generic Post-Processing Theorem (Part 1)**: for ANY `ProgProvider RP`, ANY law `L`,
ANY post-processing function `f(public, wire, H)` making at most `Qf` oracle queries,
ANY post-processed observer `C'` with `(q, k, n, p)` budget, and ANY distinguisher `testPost`,
there exists a wire-observing campaign `C` of class `ManySpend.CampOwn.Class C (q + n * Qf) k n p`
and wire distinguisher `testWire` achieving the EXACT same distinguishing advantage. -/
theorem post_advantage_eq_wire
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (hf : ∀ x w H, queries H (f x w) ≤ Qf)
    (L : Law (Draw Secrets Q A Seed))
    (c0 : Ctx) (q k n p : Nat)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx)
    (hC' : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen Public Request Wire PubOut Q A Ctx) → Prop) :
    ManySpend.CampOwn.Class (compilePost pubOf E.contextStep f Qf C' c0) (q + n * Qf) k n p ∧
    distributionDistance
      (L.mass (fun d => testPost (postPExecutionObs RP E pubOf f .real c0 C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RP E pubOf f .simulated c0 C' d))) =
    distributionDistance
      (L.mass (fun d => testPost (projectObs pubOf f Qf c0
        (pobservation (pexecution RP E .real c0 (compilePost pubOf E.contextStep f Qf C' c0) d)))))
      (L.mass (fun d => testPost (projectObs pubOf f Qf c0
        (pobservation (pexecution RP E .simulated c0 (compilePost pubOf E.contextStep f Qf C' c0) d))))) := by
  refine ⟨compilePost_cbounded pubOf E.contextStep f Qf C' c0 q k n p hC', ?_⟩
  have hR :
      (fun d => testPost (postPExecutionObs RP E pubOf f .real c0 C' d)) =
      (fun d => testPost (projectObs pubOf f Qf c0
        (pobservation (pexecution RP E .real c0 (compilePost pubOf E.contextStep f Qf C' c0) d)))) := by
    funext d
    exact congrArg testPost (postPExecutionObs_eq_projectObs RP E pubOf f Qf hf .real c0 C' d)
  have hS :
      (fun d => testPost (postPExecutionObs RP E pubOf f .simulated c0 C' d)) =
      (fun d => testPost (projectObs pubOf f Qf c0
        (pobservation (pexecution RP E .simulated c0 (compilePost pubOf E.contextStep f Qf C' c0) d)))) := by
    funext d
    exact congrArg testPost (postPExecutionObs_eq_projectObs RP E pubOf f Qf hf .simulated c0 C' d)
  rw [hR, hS]

/-- Inequality form of `post_advantage_eq_wire`: any uniform bound `ε` on wire-observing
campaigns with `q + n * Qf` queries transfers verbatim to the post-processed observer. -/
theorem post_advantage_le_wire
    {Secrets Public Witness Request Wire PubOut Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Wire Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Wire Q A Ctx Seed)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (hf : ∀ x w H, queries H (f x w) ≤ Qf)
    (L : Law (Draw Secrets Q A Seed))
    (c0 : Ctx) (q k n p : Nat) (ε : ℚ)
    (hwire : ∀ (C : Campaign Public Witness Request Wire Q A Ctx),
      ManySpend.CampOwn.Class C (q + n * Qf) k n p →
      ∀ (test : Bool × List (Seen Public Request Wire Q A Ctx) → Prop),
      distributionDistance
        (L.mass (fun d => test (pobservation (pexecution RP E .real c0 C d))))
        (L.mass (fun d => test (pobservation (pexecution RP E .simulated c0 C d)))) ≤ ε)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx)
    (hC' : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen Public Request Wire PubOut Q A Ctx) → Prop) :
    distributionDistance
      (L.mass (fun d => testPost (postPExecutionObs RP E pubOf f .real c0 C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RP E pubOf f .simulated c0 C' d))) ≤ ε := by
  have ⟨hcls, heq⟩ := post_advantage_eq_wire RP E pubOf f Qf hf L c0 q k n p C' hC' testPost
  rw [heq]
  exact hwire (compilePost pubOf E.contextStep f Qf C' c0) hcls
    (fun obs => testPost (projectObs pubOf f Qf c0 obs))

/-! ## Direct Post-Processed `campaignLoopPost` (for `emittedQuickCampaignObs`) -/

/-- Direct post-processed campaign loop for a pure per-call function `callFn` (such as
the emitted Rust core prover `emittedRetryReplyAndStore`): evaluates `f(pubOf c r, wire)`
directly against `d.oracle` via `evalProgram`, returning only `Reply PubOut`. -/
def campaignLoopPost
    {Secrets Public Witness Request Wire PubOut Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Wire × PStore)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut))
    (env : Environment Public Witness Wire Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) :
    PostCampaign Public Witness Request Wire PubOut Q A Ctx →
    Ctx → PStore → Nat → Nat → Nat →
    Bool × List (PostSeen Public Request Wire PubOut Q A Ctx)
  | .stop b, _, _, _, _, _ => (b, [])
  | .ask q next, c, store, i, j, o =>
      let z := campaignLoopPost publicOf allowed relation callFn pubOf f env d (next (d.oracle q)) c store i j o
      (z.1, .answer q (d.oracle q) :: z.2)
  | .call r deliver next, c, store, i, j, o =>
      let x := publicOf d.family c r
      let (reply, nextStore) :=
        if @decide (allowed c r) (Classical.propDecidable _) then
          callFn i c r x d.oracle (d.samplerCoins i) store
        else (none, store)
      match deliver, reply with
      | false, _ =>
          let tail := campaignLoopPost publicOf allowed relation callFn pubOf f env d
            (next none) c nextStore (i + 1) j o
          (tail.1, .called r :: tail.2)
      | true, none =>
          let tail := campaignLoopPost publicOf allowed relation callFn pubOf f env d
            (next (some none)) c nextStore (i + 1) j o
          (tail.1, .called r :: .reply none :: tail.2)
      | true, some wire =>
          let out := evalProgram d.oracle (f (pubOf c r) wire)
          let tail := campaignLoopPost publicOf allowed relation callFn pubOf f env d
            (next (some out)) c nextStore (i + 1) j o
          (tail.1, .called r :: .reply out :: tail.2)
  | .prove x w next, c, store, i, j, o =>
      let prog :=
        if @decide (relation x w) (Classical.propDecidable _) then
          env.ownProve c x w (d.ownCoins o)
        else .done none
      let z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
        (Ctx := Ctx) d.oracle true prog
      let tail := campaignLoopPost publicOf allowed relation callFn pubOf f env d (next z.1) c store i j (o + 1)
      (tail.1, z.2.map seenToPostSeen ++ .proved x z.1 :: tail.2)
  | .submit code next, c, store, i, j, o =>
      let z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
        (Ctx := Ctx) d.oracle true code
      let v := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
        (Ctx := Ctx) d.oracle false (env.verify z.1)
      let tail := campaignLoopPost publicOf allowed relation callFn pubOf f env d (next v.1) c store i (j + 1) o
      (tail.1, z.2.map seenToPostSeen ++ .verdict z.1 v.1 :: tail.2)
  | .advance proposed next, c, store, i, j, o =>
      let c' := env.contextStep c proposed
      let tail := campaignLoopPost publicOf allowed relation callFn pubOf f env d next c' store i j o
      (tail.1, .context c' :: tail.2)

private theorem runProgObsGen_false_snd {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) (prog : Program Q A R) :
    (runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) H false prog).2 = [] := by
  induction prog with
  | done r => rfl
  | ask q next ih => simpa [runProgObsGen] using ih (H q)

private theorem runProgObsGen_true_answers {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) (prog : Program Q A R) :
    ∀ e ∈ (runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) H true prog).2, ∃ q a, e = .answer q a := by
  induction prog with
  | done r => intro e he; cases he
  | ask q next ih =>
    intro e he
    simp only [runProgObsGen, ↓reduceIte] at he
    rcases List.mem_cons.mp he with rfl | htail
    · exact ⟨q, H q, rfl⟩
    · exact ih (H q) e htail

private theorem campaignLoopGen_head_ne_reply
    {Secrets Public Witness Request Publication Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Publication × PStore)
    (env : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (store : PStore) (i j o : Nat) :
    ∀ rep tail,
      (campaignLoopGen publicOf allowed relation callFn env d C c store i j o).2 ≠
        .reply rep :: tail := by
  intro rep tail h
  cases C with
  | stop b => simp [campaignLoopGen] at h
  | ask q next => simp [campaignLoopGen] at h
  | call r deliver next => simp [campaignLoopGen] at h
  | prove x w next =>
    dsimp only [campaignLoopGen] at h
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) d.oracle true
      (if @decide (relation x w) (Classical.propDecidable _) then env.ownProve c x w (d.ownCoins o) else .done none)
    cases hz : z.2 with
    | nil => rw [hz] at h; simp at h
    | cons hd tl =>
      have hmem : hd ∈ z.2 := by rw [hz]; exact List.mem_cons_self
      obtain ⟨q, a, rfl⟩ := runProgObsGen_true_answers d.oracle _ hd hmem
      rw [hz] at h; simp at h
  | submit code next =>
    dsimp only [campaignLoopGen] at h
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) d.oracle true code
    have hv := runProgObsGen_false_snd (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) d.oracle (env.verify z.1)
    rw [hv, List.append_nil] at h
    cases hz : z.2 with
    | nil => rw [hz] at h; simp at h
    | cons hd tl =>
      have hmem : hd ∈ z.2 := by rw [hz]; exact List.mem_cons_self
      obtain ⟨q, a, rfl⟩ := runProgObsGen_true_answers d.oracle code hd hmem
      rw [hz] at h; simp at h
  | advance proposed next => simp [campaignLoopGen] at h

private theorem unrollI_cap_campaignLoopGen
    {Secrets Public Witness Request Wire PubOut Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Wire × PStore)
    (env : Environment Public Witness Wire Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (K : Option (Reply PubOut) → Campaign Public Witness Request Wire Q A Ctx)
    (c : Ctx) (store : PStore) (i j o : Nat) :
    ∀ (Qf : Nat) (prog : Program Q A (Reply PubOut)),
      queries d.oracle prog ≤ Qf →
      let out := evalProgram d.oracle prog
      let z := campaignLoopGen publicOf allowed relation callFn env d (unrollI K (cap Qf prog)) c store i j o
      let tail := campaignLoopGen publicOf allowed relation callFn env d (K (some out)) c store i j o
      z.1 = tail.1 ∧ consumeCapProg (cap Qf prog) z.2 = (out, tail.2) := by
  intro Qf
  induction Qf with
  | zero =>
    intro prog hq
    cases prog with
    | done r => exact ⟨rfl, rfl⟩
    | ask q next => simp only [queries] at hq; omega
  | succ Qf ih =>
    intro prog hq
    cases prog with
    | done r => exact ⟨rfl, rfl⟩
    | ask q next =>
      simp only [queries] at hq
      have hq' : queries d.oracle (next (d.oracle q)) ≤ Qf :=
        Nat.le_of_succ_le_succ (by simpa [Nat.add_comm] using hq)
      dsimp only [cap, unrollI, campaignLoopGen, evalProgram, consumeCapProg]
      exact ih (next (d.oracle q)) hq'

/-- Exact pointwise identity between `campaignLoopPost` (evaluating `f` directly against
`d.oracle`) and `projectObs` of `campaignLoopGen` on `compilePost`. -/
theorem campaignLoopPost_eq_projectObs
    {Secrets Public Witness Request Wire PubOut Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Wire × PStore)
    (pubOf : Ctx → Request → Public)
    (f : Public → Wire → Program Q A (Reply PubOut)) (Qf : Nat)
    (hf : ∀ x w H, queries H (f x w) ≤ Qf)
    (env : Environment Public Witness Wire Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (C' : PostCampaign Public Witness Request Wire PubOut Q A Ctx) :
    ∀ (c : Ctx) (store : PStore) (i j o : Nat),
      campaignLoopPost publicOf allowed relation callFn pubOf f env d C' c store i j o =
      projectObs pubOf f Qf c
        (campaignLoopGen publicOf allowed relation callFn env d
          (compilePost pubOf env.contextStep f Qf C' c) c store i j o) := by
  induction C' with
  | stop b =>
    intro c store i j o
    simp only [campaignLoopPost, compilePost, campaignLoopGen, projectObs]
    rw [Prod.mk.injEq]
    exact ⟨rfl, (projectSeen_nil pubOf f Qf c).symm⟩
  | ask q next ih =>
    intro c store i j o
    dsimp only [campaignLoopPost, compilePost, campaignLoopGen, projectObs]
    rw [projectSeen_answer]
    have h := ih (d.oracle q) c store i j o
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h, congrArg (.answer q (d.oracle q) :: ·) (congrArg Prod.snd h)⟩
  | call r deliver next ih =>
    intro c store i j o
    cases deliver with
    | false =>
      rw [compilePost]
      dsimp only [campaignLoopPost, campaignLoopGen, projectObs]
      set res := if @decide (allowed c r) (Classical.propDecidable _) then
        callFn i c r (publicOf d.family c r) d.oracle (d.samplerCoins i) store else (none, store)
      change ((campaignLoopPost publicOf allowed relation callFn pubOf f env d (next none) c res.2 (i + 1) j o).1,
        .called r :: (campaignLoopPost publicOf allowed relation callFn pubOf f env d (next none) c res.2 (i + 1) j o).2) =
        ((campaignLoopGen publicOf allowed relation callFn env d
          (compilePost pubOf env.contextStep f Qf (next none) c) c res.2 (i + 1) j o).1,
        projectSeen pubOf f Qf c (.called r :: (campaignLoopGen publicOf allowed relation callFn env d
          (compilePost pubOf env.contextStep f Qf (next none) c) c res.2 (i + 1) j o).2))
      have hne := campaignLoopGen_head_ne_reply publicOf allowed relation callFn env d
        (compilePost pubOf env.contextStep f Qf (next none) c) c res.2 (i + 1) j o
      rw [projectSeen_called_nonReply pubOf f Qf c r _ hne]
      have h := ih none c res.2 (i + 1) j o
      dsimp only [projectObs] at h
      rw [Prod.mk.injEq]
      exact ⟨congrArg Prod.fst h, congrArg (.called r :: ·) (congrArg Prod.snd h)⟩
    | true =>
      rw [campaignLoopPost, compilePost]
      dsimp only [campaignLoopGen, projectObs]
      set res := if @decide (allowed c r) (Classical.propDecidable _) then
        callFn i c r (publicOf d.family c r) d.oracle (d.samplerCoins i) store else (none, store)
      cases hrep : res.1 with
      | none =>
        simp only [↓reduceIte]
        change ((campaignLoopPost publicOf allowed relation callFn pubOf f env d (next (some none)) c res.2 (i + 1) j o).1,
          .called r :: .reply none :: (campaignLoopPost publicOf allowed relation callFn pubOf f env d (next (some none)) c res.2 (i + 1) j o).2) =
          ((campaignLoopGen publicOf allowed relation callFn env d
            (compilePost pubOf env.contextStep f Qf (next (some none)) c) c res.2 (i + 1) j o).1,
          projectSeen pubOf f Qf c (.called r :: .reply none :: (campaignLoopGen publicOf allowed relation callFn env d
            (compilePost pubOf env.contextStep f Qf (next (some none)) c) c res.2 (i + 1) j o).2))
        rw [projectSeen_called_none]
        have h := ih (some none) c res.2 (i + 1) j o
        dsimp only [projectObs] at h
        rw [Prod.mk.injEq]
        exact ⟨congrArg Prod.fst h,
          congrArg (fun l => .called r :: .reply none :: l) (congrArg Prod.snd h)⟩
      | some wire =>
        simp only [↓reduceIte]
        set K : Option (Reply PubOut) → Campaign Public Witness Request Wire Q A Ctx :=
          fun optOut =>
            let out : Reply PubOut := match optOut with | some o => o | none => none
            compilePost pubOf env.contextStep f Qf (next (some out)) c
        set out := evalProgram d.oracle (f (pubOf c r) wire)
        change ((campaignLoopPost publicOf allowed relation callFn pubOf f env d (next (some out)) c res.2 (i + 1) j o).1,
          .called r :: .reply out :: (campaignLoopPost publicOf allowed relation callFn pubOf f env d (next (some out)) c res.2 (i + 1) j o).2) =
          ((campaignLoopGen publicOf allowed relation callFn env d
            (unrollI K (cap Qf (f (pubOf c r) wire))) c res.2 (i + 1) j o).1,
          projectSeen pubOf f Qf c (.called r :: .reply (some wire) :: (campaignLoopGen publicOf allowed relation callFn env d
            (unrollI K (cap Qf (f (pubOf c r) wire))) c res.2 (i + 1) j o).2))
        rw [projectSeen_called_some]
        have hu := unrollI_cap_campaignLoopGen publicOf allowed relation callFn env d
          K c res.2 (i + 1) j o Qf (f (pubOf c r) wire) (hf (pubOf c r) wire d.oracle)
        have h := ih (some out) c res.2 (i + 1) j o
        dsimp only [projectObs] at h
        rw [hu.1, hu.2, Prod.mk.injEq]
        exact ⟨congrArg Prod.fst h,
          congrArg (fun l => .called r :: .reply out :: l) (congrArg Prod.snd h)⟩
  | prove x w next ih =>
    intro c store i j o
    dsimp only [campaignLoopPost, compilePost, campaignLoopGen, projectObs]
    set prog := if @decide (relation x w) (Classical.propDecidable _) then
      env.ownProve c x w (d.ownCoins o) else .done none
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
      (Ctx := Ctx) d.oracle true prog
    have hans := runProgObsGen_true_answers (Public := Public) (Request := Request)
      (Publication := Wire) (Ctx := Ctx) d.oracle prog
    rw [projectSeen_append_answers pubOf f Qf c _ _ hans]
    rw [projectSeen_proved]
    have h := ih z.1 c store i j (o + 1)
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h,
      congrArg (fun l => z.2.map seenToPostSeen ++ .proved x z.1 :: l) (congrArg Prod.snd h)⟩
  | submit code next ih =>
    intro c store i j o
    dsimp only [campaignLoopPost, compilePost, campaignLoopGen, projectObs]
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
      (Ctx := Ctx) d.oracle true code
    set v := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
      (Ctx := Ctx) d.oracle false (env.verify z.1)
    have hv : v.2 = [] := runProgObsGen_false_snd d.oracle (env.verify z.1)
    rw [hv, List.append_nil]
    have hans := runProgObsGen_true_answers (Public := Public) (Request := Request)
      (Publication := Wire) (Ctx := Ctx) d.oracle code
    rw [projectSeen_append_answers pubOf f Qf c _ _ hans]
    rw [projectSeen_verdict]
    have h := ih v.1 c store i (j + 1) o
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h,
      congrArg (fun l => z.2.map seenToPostSeen ++ .verdict z.1 v.1 :: l) (congrArg Prod.snd h)⟩
  | advance proposed next ih =>
    intro c store i j o
    dsimp only [campaignLoopPost, compilePost, campaignLoopGen, projectObs]
    rw [projectSeen_context]
    have h := ih (env.contextStep c proposed) store i j o
    dsimp only [projectObs] at h
    rw [Prod.mk.injEq]
    exact ⟨congrArg Prod.fst h,
      congrArg (.context (env.contextStep c proposed) :: ·) (congrArg Prod.snd h)⟩

#print axioms compilePost_cbounded
#print axioms postPExecutionObs_eq_projectObs
#print axioms post_advantage_eq_wire
#print axioms post_advantage_le_wire
#print axioms campaignLoopPost_eq_projectObs

end PTOP.R2L.FixChain
end
