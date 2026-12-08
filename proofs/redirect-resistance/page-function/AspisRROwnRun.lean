import AspisRROwnInline
import AspisRRBlitzEventPartition

/-! Step (2): Execution equivalence between a campaign `C` under `E` and its
inlined campaign `inlineOwn P E own C c 0` under any `E'` sharing `verify` and
`contextStep`, for every draw `d` with `d.ownCoins = own`.
Corollary: `RedirectContract` is preserved by `stripOwnLog` and by inlining. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AspisRROwn

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement (PublicParser honestBook realLog)
open AspisRR.BlitzEvent (ContractAt RedirectContract)

section RunEquiv

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

/-- Drop `.ownReply` marks and rewrite `.ownProver _` read origins to `.requester`. -/
def stripOwnEntry :
    Entry Public Request Publication Q A Ctx → Option (Entry Public Request Publication Q A Ctx)
  | .read (.ownProver _) q a => some (.read .requester q a)
  | .event (.ownReply _ _) => none
  | e => some e

def stripOwnLog (log : List (Entry Public Request Publication Q A Ctx)) :
    List (Entry Public Request Publication Q A Ctx) :=
  log.filterMap stripOwnEntry

theorem stripOwnLog_append (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    stripOwnLog (l1 ++ l2) = stripOwnLog l1 ++ stripOwnLog l2 :=
  List.filterMap_append

theorem trace_run_bind {R S : Type} (H : Q → A)
    (t : Trace Public Request Publication Q A Ctx R)
    (f : R → Trace Public Request Publication Q A Ctx S) :
    (t.bind f).run H =
      let z := t.run H
      let w := (f z.1).run H
      (w.1, z.2 ++ w.2) := by
  induction t with
  | done r => simp [Trace.bind, Trace.run]
  | read o q next ih => simp [Trace.bind, Trace.run, ih (H q)]
  | mark e next ih => simp [Trace.bind, Trace.run, ih]

theorem stripOwnEntry_read_nonOwn (o : Origin) (ho : ∀ m, o ≠ .ownProver m) (q : Q) (a : A) :
    stripOwnEntry (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (.read o q a) = some (.read o q a) := by
  cases o with
  | ownProver m => exact absurd rfl (ho m)
  | requester | sampler _ | code _ | simulator _ _ | verifier _ => rfl

theorem stripOwnLog_lift {R : Type} (H : Q → A) (o : Origin) (ho : ∀ m, o ≠ .ownProver m)
    (p : Program Q A R) :
    stripOwnLog (lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p |>.run H).2 =
      (lift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) o p |>.run H).2 := by
  induction p with
  | done r => rfl
  | ask q next ih =>
      simp only [lift, Trace.run, stripOwnLog, List.filterMap_cons,
        stripOwnEntry_read_nonOwn o ho q (H q)]
      exact congrArg (Entry.read o q (H q) :: ·) (ih (H q))

theorem stripOwnLog_phaseCall {S M : Type} (H : Q → A)
    (F : Phases Public Request Publication Q A Ctx S Seed M)
    (so co : Origin) (hso : ∀ m, so ≠ .ownProver m) (hco : ∀ m, co ≠ .ownProver m)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (st : S) (sc cc : Seed) :
    stripOwnLog ((phaseCall F so co i c r x st sc cc).run H).2 =
      ((phaseCall F so co i c r x st sc cc).run H).2 := by
  simp only [phaseCall, Trace.run, trace_run_bind, stripOwnLog, List.filterMap_cons,
    stripOwnEntry, List.filterMap_append]
  change Entry.event (.samplerStarts i) ::
      (stripOwnLog ((lift so (F.sampler i c r x st sc)).run H).2 ++
        Entry.event (.codeStarts i) ::
          stripOwnLog ((lift co (F.code i c r x ((lift so (F.sampler i c r x st sc)).run H).1.1
            ((lift so (F.sampler i c r x st sc)).run H).1.2 cc)).run H).2) = _
  rw [stripOwnLog_lift H so hso, stripOwnLog_lift H co hco]

theorem stripOwnLog_checkedCall
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (world : World) (d : Draw Secrets Q A Seed)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    stripOwnLog ((checkedCall P world d i c r st ss).run d.oracle).2 =
      ((checkedCall P world d i c r st ss).run d.oracle).2 := by
  unfold checkedCall
  split
  · cases world with
    | real =>
        simp only [Trace.run, trace_run_bind, stripOwnLog, List.filterMap_cons,
          stripOwnEntry, List.filterMap_append, List.filterMap_nil]
        change Entry.event (.request i r _) :: Entry.event (.checked i _ true) ::
            (stripOwnLog ((phaseCall (P.honest d.family) (.sampler i) (.code i) i c r
              (P.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i)).run d.oracle).2 ++ []) = _
        rw [stripOwnLog_phaseCall d.oracle (P.honest d.family) (.sampler i) (.code i)
          (fun _ h => nomatch h) (fun _ h => nomatch h)]
    | simulated =>
        simp only [Trace.run, trace_run_bind, stripOwnLog, List.filterMap_cons,
          stripOwnEntry, List.filterMap_append, List.filterMap_nil]
        change Entry.event (.request i r _) :: Entry.event (.checked i _ true) ::
            (stripOwnLog ((phaseCall P.simulate (.simulator i .sampler) (.simulator i .code) i c r
              (P.publicOf d.family c r) ss (d.simSamplerCoins i) (d.simCodeCoins i)).run d.oracle).2 ++ []) = _
        rw [stripOwnLog_phaseCall d.oracle P.simulate (.simulator i .sampler) (.simulator i .code)
          (fun _ h => nomatch h) (fun _ h => nomatch h)]
  · simp [Trace.run, stripOwnLog, stripOwnEntry]

theorem stripOwnLog_external_nonOwn {R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) (ho : ∀ m, o ≠ .ownProver m)
    (prog : Program Q A R) (st : Store) (ss : SimStore) :
    stripOwnLog ((external P o prog st ss).run H).2 =
      ((external P o prog st ss).run H).2 := by
  induction prog generalizing st ss with
  | done r => rfl
  | ask q next ih =>
      simp only [external, Trace.run, stripOwnLog, List.filterMap_cons,
        stripOwnEntry_read_nonOwn o ho q (H q)]
      exact congrArg (Entry.read o q (H q) :: ·)
        (ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss))

theorem game_inlineProg_run {R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E' : Environment Public Witness Publication Q A Ctx Seed)
    (world : World) (d : Draw Secrets Q A Seed)
    (prog : Program Q A R)
    (next2 : R → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o' o : Nat) :
    let ext := (external P (.ownProver o) prog st ss).run d.oracle
    let rest := (game P E' world d (next2 ext.1.1) c ext.1.2.1 ext.1.2.2 i j o').run d.oracle
    (game P E' world d (inlineProg prog next2) c st ss i j o').run d.oracle =
      (rest.1, stripOwnLog ext.2 ++ rest.2) := by
  induction prog generalizing st ss with
  | done r =>
      simp [external, Trace.run, inlineProg, stripOwnLog]
  | ask q cont ih =>
      have h := ih (d.oracle q)
        (P.observeRead q (d.oracle q) st) (P.simObserveRead q (d.oracle q) ss)
      dsimp only at h ⊢
      simp only [inlineProg, game, external, Trace.run]
      rw [h]
      rfl

/-- Core execution equivalence: for every draw `d` with `d.ownCoins = own`, running `C` under `E`
and running `inlineOwn P E own C c o` under any `E'` with the same `verify` and `contextStep`
yield the same final `(Bool × Store × SimStore)` and `stripOwnLog` of the log. -/
theorem game_inlineOwn_run
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E E' : Environment Public Witness Publication Q A Ctx Seed)
    (hver : ∀ p, E'.verify p = E.verify p)
    (hctx : ∀ c p, E'.contextStep c p = E.contextStep c p)
    (world : World) (d : Draw Secrets Q A Seed)
    (own : Nat → Seed) (hown : d.ownCoins = own) :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx)
      (c : Ctx) (st : Store) (ss : SimStore) (i j o o' : Nat),
      let r1 := (game P E world d C c st ss i j o).run d.oracle
      let r2 := (game P E' world d (inlineOwn P E own C c o) c st ss i j o').run d.oracle
      r2.1 = r1.1 ∧ r2.2 = stripOwnLog r1.2
  | .stop b, c, st, ss, i, j, o, o' => ⟨rfl, rfl⟩
  | .ask q next, c, st, ss, i, j, o, o' => by
      have ih := game_inlineOwn_run P E E' hver hctx world d own hown
        (next (d.oracle q)) c (P.observeRead q (d.oracle q) st)
        (P.simObserveRead q (d.oracle q) ss) i j o o'
      dsimp only at ih ⊢
      simp only [inlineOwn, game, Trace.run, stripOwnLog, List.filterMap_cons, stripOwnEntry]
      exact ⟨ih.1, congrArg (Entry.read .requester q (d.oracle q) :: ·) ih.2⟩
  | .call r deliver next, c, st, ss, i, j, o, o' => by
      dsimp only
      simp only [inlineOwn, game, trace_run_bind, Trace.run]
      set z := (checkedCall P world d i c r st ss).run d.oracle
      have ih := game_inlineOwn_run P E E' hver hctx world d own hown
        (next (if deliver then some z.1.1 else none)) c z.1.2.1 z.1.2.2 (i + 1) j o o'
      dsimp only at ih
      refine ⟨ih.1, ?_⟩
      rw [stripOwnLog_append, stripOwnLog_checkedCall P world d i c r st ss]
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
      exact congrArg (z.2 ++ Entry.event (.replyReturned i z.1.1 deliver) :: ·) ih.2
  | .prove x w next, c, st, ss, i, j, o, o' => by
      dsimp only
      simp only [inlineOwn, game, trace_run_bind, Trace.run, hown]
      set prog : Program Q A (Reply Publication) :=
        if @decide (P.relation x w) (P.relationDecidable x w) then E.ownProve c x w (own o)
        else .done none
      have hprog := game_inlineProg_run P E' world d prog
        (fun y => inlineOwn P E own (next y) c (o + 1)) c st ss i j o' o
      dsimp only at hprog
      rw [hprog]
      set ext := (external P (.ownProver o) prog st ss).run d.oracle
      have ih := game_inlineOwn_run P E E' hver hctx world d own hown
        (next ext.1.1) c ext.1.2.1 ext.1.2.2 i j (o + 1) o'
      dsimp only at ih
      refine ⟨ih.1, ?_⟩
      rw [stripOwnLog_append]
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
      exact congrArg (stripOwnLog ext.2 ++ ·) ih.2
  | .submit code next, c, st, ss, i, j, o, o' => by
      dsimp only
      simp only [inlineOwn, game, trace_run_bind, Trace.run]
      set z := (external P .requester code st ss).run d.oracle
      rw [hver z.1.1]
      set v := (external P (.verifier j) (E.verify z.1.1) z.1.2.1 z.1.2.2).run d.oracle
      have ih := game_inlineOwn_run P E E' hver hctx world d own hown
        (next v.1.1) c v.1.2.1 v.1.2.2 i (j + 1) o o'
      dsimp only at ih
      refine ⟨ih.1, ?_⟩
      rw [stripOwnLog_append, stripOwnLog_append,
        stripOwnLog_external_nonOwn P d.oracle .requester (fun _ h => nomatch h),
        stripOwnLog_external_nonOwn P d.oracle (.verifier j) (fun _ h => nomatch h)]
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
      exact congrArg (fun tail => z.2 ++ (v.2 ++ Entry.event (.submitted j z.1.1 v.1.1) :: tail)) ih.2
  | .advance proposed next, c, st, ss, i, j, o, o' => by
      dsimp only
      simp only [inlineOwn, game, Trace.run, hctx c proposed]
      have ih := game_inlineOwn_run P E E' hver hctx world d own hown
        next (E.contextStep c proposed) st ss i j o o'
      dsimp only at ih
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
      exact ⟨ih.1, congrArg (Entry.event (.contextChanged (E.contextStep c proposed)) :: ·) ih.2⟩

theorem execution_inlineOwn
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E E' : Environment Public Witness Publication Q A Ctx Seed)
    (hver : ∀ p, E'.verify p = E.verify p)
    (hctx : ∀ c p, E'.contextStep c p = E.contextStep c p)
    (world : World) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (own : Nat → Seed) (hown : d.ownCoins = own) :
    let r1 := execution P E world c C d
    let r2 := execution P E' world c (inlineOwn P E own C c 0) d
    r2.1 = r1.1 ∧ r2.2 = stripOwnLog r1.2 :=
  game_inlineOwn_run P E E' hver hctx world d own hown C c P.initial P.simInitial 0 0 0 0

theorem realLog_inlineOwn
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E E' : Environment Public Witness Publication Q A Ctx Seed)
    (hver : ∀ p, E'.verify p = E.verify p)
    (hctx : ∀ c p, E'.contextStep c p = E.contextStep c p)
    (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (own : Nat → Seed) (hown : d.ownCoins = own) :
    realLog RP E' c (inlineOwn RP.base E own C c 0) d =
      stripOwnLog (realLog RP E c C d) :=
  (execution_inlineOwn RP.base E E' hver hctx .real c C d own hown).2

/-! ## `RedirectContract` invariance under `stripOwnLog` -/

private theorem mem_iff_exists_getElem? {α : Type} :
    ∀ (l : List α) (a : α), a ∈ l ↔ ∃ k : Nat, l[k]? = some a
  | [], a => by simp
  | x :: xs, a => by
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hmem
        · exact ⟨0, rfl⟩
        · rcases (mem_iff_exists_getElem? xs a).mp hmem with ⟨k, hk⟩
          exact ⟨k + 1, hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
            simp at hk
            subst hk
            exact List.mem_cons_self
        | succ k =>
            exact List.mem_cons_of_mem x ((mem_iff_exists_getElem? xs a).mpr ⟨k, hk⟩)

theorem honestStatements_stripOwnLog (L : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (stripOwnLog L) = honestStatements L := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
      cases e with
      | read o q a =>
          cases o <;>
          · change honestStatements (stripOwnLog rest) = honestStatements rest
            exact ih
      | event ev =>
          cases ev with
          | checked i x b =>
              cases b
              · change honestStatements (stripOwnLog rest) = honestStatements rest
                exact ih
              · change x :: honestStatements (stripOwnLog rest) = x :: honestStatements rest
                exact congrArg (x :: ·) ih
          | request _ _ _ | samplerStarts _ | codeStarts _ | replyReturned _ _ _
          | ownReply _ _ | submitted _ _ _ | contextChanged _ =>
              change honestStatements (stripOwnLog rest) = honestStatements rest
              exact ih

theorem honestBook_stripOwnLog (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    honestBook V (stripOwnLog L) = honestBook V L := by
  simp only [honestBook, honestStatements_stripOwnLog]

theorem mem_visible_verdict_stripOwnLog_iff
    (L : List (Entry Public Request Publication Q A Ctx)) (pub : Publication) (v : Bool) :
    Seen.verdict pub v ∈ visible (stripOwnLog L) ↔ Seen.verdict pub v ∈ visible L := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
      cases e with
      | read o q a =>
          cases o with
          | requester | ownProver _ =>
              change Seen.verdict pub v ∈ Seen.answer q a :: visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ Seen.answer q a :: visible rest
              simp only [List.mem_cons, ih]
          | sampler _ | code _ | simulator _ _ | verifier _ =>
              change Seen.verdict pub v ∈ visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ visible rest
              exact ih
      | event ev =>
          cases ev with
          | request _ r _ =>
              change Seen.verdict pub v ∈ Seen.called r :: visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ Seen.called r :: visible rest
              simp only [List.mem_cons, ih]
          | replyReturned _ rep del =>
              cases del
              · change Seen.verdict pub v ∈ visible (stripOwnLog rest) ↔
                  Seen.verdict pub v ∈ visible rest
                exact ih
              · change Seen.verdict pub v ∈ Seen.reply rep :: visible (stripOwnLog rest) ↔
                  Seen.verdict pub v ∈ Seen.reply rep :: visible rest
                simp only [List.mem_cons, ih]
          | ownReply x rep =>
              change Seen.verdict pub v ∈ visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ Seen.proved x rep :: visible rest
              simp only [List.mem_cons, reduceCtorEq, false_or]
              exact ih
          | submitted _ p b =>
              change Seen.verdict pub v ∈ Seen.verdict p b :: visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ Seen.verdict p b :: visible rest
              simp only [List.mem_cons, ih]
          | contextChanged c =>
              change Seen.verdict pub v ∈ Seen.context c :: visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ Seen.context c :: visible rest
              simp only [List.mem_cons, ih]
          | checked _ _ _ | samplerStarts _ | codeStarts _ =>
              change Seen.verdict pub v ∈ visible (stripOwnLog rest) ↔
                Seen.verdict pub v ∈ visible rest
              exact ih

theorem redirectContract_stripOwnLog_iff
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    RedirectContract P V (stripOwnLog L) ↔ RedirectContract P V L := by
  constructor
  · rintro ⟨k, pub, s, hk, hparse, hfresh, hshare⟩
    have hmem : Seen.verdict pub true ∈ visible L :=
      (mem_visible_verdict_stripOwnLog_iff L pub true).mp
        ((mem_iff_exists_getElem? (visible (stripOwnLog L)) (.verdict pub true)).mpr ⟨k, hk⟩)
    rcases (mem_iff_exists_getElem? (visible L) (.verdict pub true)).mp hmem with ⟨k', hk'⟩
    rw [honestBook_stripOwnLog] at hfresh hshare
    exact ⟨k', pub, s, hk', hparse, hfresh, hshare⟩
  · rintro ⟨k, pub, s, hk, hparse, hfresh, hshare⟩
    have hmem : Seen.verdict pub true ∈ visible (stripOwnLog L) :=
      (mem_visible_verdict_stripOwnLog_iff L pub true).mpr
        ((mem_iff_exists_getElem? (visible L) (.verdict pub true)).mpr ⟨k, hk⟩)
    rcases (mem_iff_exists_getElem? (visible (stripOwnLog L)) (.verdict pub true)).mp hmem with ⟨k', hk'⟩
    rw [← honestBook_stripOwnLog V L] at hfresh hshare
    exact ⟨k', pub, s, hk', hparse, hfresh, hshare⟩

theorem redirectContract_realLog_inlineOwn_iff
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (E E' : Environment Public Witness Publication Q A Ctx Seed)
    (hver : ∀ p, E'.verify p = E.verify p)
    (hctx : ∀ c p, E'.contextStep c p = E.contextStep c p)
    (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (own : Nat → Seed) (hown : d.ownCoins = own) :
    RedirectContract RP.base V (realLog RP E' c (inlineOwn RP.base E own C c 0) d) ↔
      RedirectContract RP.base V (realLog RP E c C d) := by
  rw [realLog_inlineOwn RP E E' hver hctx c C d own hown]
  exact redirectContract_stripOwnLog_iff RP.base V (realLog RP E c C d)

end RunEquiv

#check @game_inlineOwn_run
#check @redirectContract_realLog_inlineOwn_iff
#print axioms game_inlineOwn_run
#print axioms redirectContract_realLog_inlineOwn_iff

end AspisRROwn
