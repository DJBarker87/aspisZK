import AspisRRBlitzEventFamilyCoverage

/-! Own-proof coverage for the literal contract redirect event:
- Counterexample showing that without `OwnProveAligned` (the own prover's returned
  publication carries the statement it was called on), `RedirectOwn` can have mass 1
  while `FamilyVisibleTransportFor ... 0` holds, every adversary has 0 `WitnessGame`
  advantage, and `ownWitnessAdversary` has 0 `WitnessGameAnyX` advantage.
- Under `OwnProveAligned`, an explicit computable adversary `ownWitnessAdversary`
  (no extractor, no oracle table) bounds `RedirectOwn` in the simulated world by
  `witnessAdvantage` (and hence `witnessAdvantageAnyX`), in the real world by
  `witnessAdvantageAnyX + eps` via `ReferenceTransportFor` / `FamilyVisibleTransportFor`,
  and combines with `RedirectHonestContact` under a SINGLE transport cost `eps`. -/
set_option autoImplicit false
namespace AspisRR.BlitzAll6

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealAssemble
open AspisRR.BlitzEvent

section Core
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

/-- Direct evaluation of a `Program` against an oracle `H`. -/
def progEval {R : Type} (H : Q → A) : Program Q A R → R
  | .done r => r
  | .ask q next => progEval H (next (H q))

/-- Own-prover statement alignment: whenever `E.ownProve c x w seed` succeeds
against any oracle and returns `some pub`, the publication's statement is `x`. -/
def OwnProveAligned
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) : Prop :=
  ∀ c x w seed (H : Q → A) pub,
    progEval H (E.ownProve c x w seed) = some pub → P.publicationStatement pub = x

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Explicit, computable witness-game runner: simulates the campaign against
`pubOracle` (exactly like `qrunJ`) and records `(x, w)` whenever an own-prover
call `.prove x w next` returns `some _`. No extractor, no oracle table. -/
def qrunOwn (v : WView Q A Seed) (x0 : Public) :
    Campaign Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
      OracleState Q A →
      Program (Ctx × Request) (Option Public) (List (Public × Witness))
  | .stop _, _, _, _, _, _, _, _ => .done []
  | .ask q next, c, st, ss, i, j, o, s =>
    qrunOwn v x0 (next (effective s.patches v.oracle q)) c
      (RP.base.observeRead q (effective s.patches v.oracle q) st)
      (RP.base.simObserveRead q (effective s.patches v.oracle q) ss) i j o
      { s with reads := (q, .requester) :: s.reads }
  | .call r deliver next, c, st, ss, i, j, o, s =>
    if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
      .ask (c, r) fun ans =>
        let x := ans.getD x0
        let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
        qrunOwn v x0 (next (if deliver then some t.result.1 else none)) c st t.result.2 (i+1) j o t.final
    else
      qrunOwn v x0 (next (if deliver then some none else none)) c st ss (i+1) j o s
  | .prove x w next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (v.ownCoins o) else .done none) st ss)).runFrom v.oracle s
    (qrunOwn v x0 (next t.result.1) c t.result.2.1 t.result.2.2 i j (o+1) t.final).bind fun ws =>
      .done (match t.result.1 with | some _ => (x, w) :: ws | none => ws)
  | .submit code next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      v.oracle t.final
    qrunOwn v x0 (next u.result.1) c u.result.2.1 u.result.2.2 i (j+1) o u.final
  | .advance proposed next, c, st, ss, i, j, o, s =>
    qrunOwn v x0 next (E.contextStep c proposed) st ss i j o s

/-- Explicit witness-game adversary for own-proofs. -/
def ownWitnessAdversary (ctx : Ctx) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    WAdversary Ctx Request Public Witness Q A Seed := fun v =>
  qrunOwn RP E v x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

private theorem embed_external_facts {R : Type} (origin : Origin) (p : Program Q A R)
    (H : Q → A) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
      ((embed (external RP.base origin p st ss)).runFrom H s).result.1 =
        progEval (effective s.patches H) p ∧
      honestStatements (entries ((embed (external RP.base origin p st ss)).runFrom H s).journal) = [] ∧
      ∀ x pub, Entry.event (.ownReply x (some pub)) ∉
        entries ((embed (external RP.base origin p st ss)).runFrom H s).journal := by
  induction p with
  | done r =>
    intro st ss s
    refine ⟨rfl, rfl, ?_⟩
    intro x pub h
    cases h
  | ask q next ih =>
    intro st ss s
    have h1 := ih (effective s.patches H q)
      (RP.base.observeRead q (effective s.patches H q) st)
      (RP.base.simObserveRead q (effective s.patches H q) ss)
      { s with reads := (q, origin) :: s.reads }
    simp only [external, embed, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append, progEval, hs_read]
    refine ⟨h1.1, h1.2.1, ?_⟩
    intro x pub hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
    · exact h1.2.2 x pub htail

private theorem plift_facts {R : Type} (origin : Origin) (p : Program Q A R) (H : Q → A) :
    ∀ (s : OracleState Q A),
      honestStatements (entries ((plift (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) origin p).runFrom H s).journal) = [] ∧
      ∀ (x : Public) (pub : Publication), Entry.event (.ownReply x (some pub)) ∉
        entries ((plift (Public := Public) (Request := Request)
          (Publication := Publication) (Ctx := Ctx) origin p).runFrom H s).journal := by
  induction p with
  | done r =>
    intro s
    exact ⟨rfl, fun _ _ h => by cases h⟩
  | ask q next ih =>
    intro s
    have h1 := ih (effective s.patches H q) { s with reads := (q, origin) :: s.reads }
    simp only [plift, lift, embed, runFrom_read_eq, entries_inl, entries_append, entries_hitList,
      List.nil_append, hs_read]
    refine ⟨h1.1, ?_⟩
    intro x pub hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
    · exact h1.2 x pub htail

private theorem simPhaseCall_facts (i : Nat) (c : Ctx) (r : Request) (x : Public)
    (ss : SimStore) (sc cc : Seed) (H : Q → A) (s : OracleState Q A) :
    honestStatements (entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal) = [] ∧
    ∀ x' pub, Entry.event (.ownReply x' (some pub)) ∉
      entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal := by
  simp only [simPhaseCall, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
    entries_map_inr, List.append_nil, hs_samplerStarts, hs_codeStarts, hs_append]
  have h1 := plift_facts (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc) H s
  have h2 := plift_facts (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .code)
    (RP.simulateP.code i c r x
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).result.1
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).result.2 cc)
    H
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s).final
  refine ⟨by rw [h1.1, h2.1]; rfl, ?_⟩
  intro x' pub hmem
  rcases List.mem_cons.mp hmem with hhead | hrest
  · cases hhead
  · rcases List.mem_append.mp hrest with h1m | hrest2
    · exact h1.2 x' pub h1m
    · rcases List.mem_cons.mp hrest2 with hhead2 | h2m
      · cases hhead2
      · exact h2.2 x' pub h2m

/-- Core simulation correspondence for `qrunOwn`: handed-out statements match
`honestStatements` of the simulated run exactly, and under `OwnProveAligned` every
successful `.ownReply x (some pub)` in the simulated run yields a valid `(x, w)`
candidate in `qrunOwn`'s output with `RP.base.publicationStatement pub = x`. -/
theorem qrunOwn_sim (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      (qeval (pubOracle RP.base d.family) (qrunOwn RP E (wview d) x0 C c st ss i j o s)).2 =
        honestStatements (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom
          d.oracle s).journal) ∧
      (OwnProveAligned RP.base E →
        ∀ x pub, Entry.event (.ownReply x (some pub)) ∈
          entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom d.oracle s).journal →
          ∃ w, (x, w) ∈ (qeval (pubOracle RP.base d.family) (qrunOwn RP E (wview d) x0 C c st ss i j o s)).1 ∧
            RP.base.relation x w ∧ RP.base.publicationStatement pub = x) := by
  induction C with
  | stop b =>
    intro c st ss i j o s
    exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | ask q next ih =>
    intro c st ss i j o s
    have hrec := ih (effective s.patches d.oracle q) c
      (RP.base.observeRead q (effective s.patches d.oracle q) st)
      (RP.base.simObserveRead q (effective s.patches d.oracle q) ss) i j o
      { s with reads := (q, .requester) :: s.reads }
    simp only [qrunOwn, pscheduled, wview_oracle, runFrom_read_eq, entries_inl, entries_append,
      entries_hitList, List.nil_append, hs_read]
    refine ⟨hrec.1, fun hAl x pub hmem => ?_⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
    · exact hrec.2 hAl x pub htail
  | call r deliver next ih =>
    intro c st ss i j o s
    cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
    | false =>
      have hF : ¬ (@decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) := by
        rw [hal]; exact Bool.false_ne_true
      have hrec := ih (if deliver then some none else none) c st ss (i+1) j o s
      simp only [qrunOwn, pscheduled, pcheckedCall, if_neg hF, PTrace.bind, PTrace.runFrom,
        entries_inl, hs_request, hs_checked_false, hs_reply]
      refine ⟨hrec.1, fun hAl x pub hmem => ?_⟩
      rcases List.mem_cons.mp hmem with h1 | h1
      · cases h1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · cases h2
        · rcases List.mem_cons.mp h2 with h3 | h3
          · cases h3
          · exact hrec.2 hAl x pub h3
    | true =>
      have hT : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true := hal
      have hpo : pubOracle RP.base d.family c r = some (RP.base.publicOf d.family c r) := by
        unfold pubOracle; rw [if_pos hT]
      set x := RP.base.publicOf d.family c r
      set t := (simPhaseCall RP i c r x ss (d.simSamplerCoins i) (d.simCodeCoins i)).runFrom d.oracle s
      have hsp := simPhaseCall_facts RP i c r x ss (d.simSamplerCoins i) (d.simCodeCoins i) d.oracle s
      have hrec := ih (if deliver then some t.result.1 else none) c st t.result.2 (i+1) j o t.final
      simp only [qrunOwn, if_pos hT, qeval, hpo, Option.getD_some, Option.toList_some,
        wview_oracle, wview_simSamplerCoins, wview_simCodeCoins, List.singleton_append,
        pscheduled, pcheckedCall, PTrace.bind, PTrace.runFrom, runFrom_bind,
        entries_inl, entries_append, List.append_nil,
        hs_request, hs_checked_true, hs_append, hs_reply]
      refine ⟨by rw [hsp.1, List.nil_append, hrec.1], fun hAl x' pub hmem => ?_⟩
      rcases List.mem_cons.mp hmem with h1 | h1
      · cases h1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · cases h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact absurd h3 (hsp.2 x' pub)
          · rcases List.mem_cons.mp h3 with h4 | h4
            · cases h4
            · exact hrec.2 hAl x' pub h4
  | prove x w next ih =>
    intro c st ss i j o s
    set prog := if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
      then E.ownProve c x w (d.ownCoins o) else .done none
    set t := (embed (external RP.base (.ownProver o) prog st ss)).runFrom d.oracle s
    have hte := embed_external_facts RP (.ownProver o) prog d.oracle st ss s
    have hrec := ih t.result.1 c t.result.2.1 t.result.2.2 i j (o+1) t.final
    simp only [qrunOwn, wview_oracle, wview_ownCoins, qeval_bind_done, pscheduled,
      runFrom_bind, PTrace.runFrom, entries_inl, entries_append, hs_append, hs_ownReply]
    refine ⟨by rw [hte.2.1, List.nil_append, hrec.1], fun hAl x' pub hmem => ?_⟩
    rcases List.mem_append.mp hmem with htmem | hrest
    · exact absurd htmem (hte.2.2 x' pub)
    · rcases List.mem_cons.mp hrest with hhead | htail
      · simp only [Entry.event.injEq, Event.ownReply.injEq] at hhead
        rcases hhead with ⟨rfl, hrep⟩
        have hres : progEval (effective s.patches d.oracle) prog = some pub := by
          rw [← hte.1]; exact hrep.symm
        cases hdec : @decide (RP.base.relation x' w) (RP.base.relationDecidable x' w) with
        | false =>
          have hp : prog = .done none := by simp only [prog, hdec]; rfl
          rw [hp] at hres
          cases hres
        | true =>
          have hrel : RP.base.relation x' w := @of_decide_eq_true _ (RP.base.relationDecidable x' w) hdec
          have hp : prog = E.ownProve c x' w (d.ownCoins o) := by simp only [prog, hdec]; rfl
          rw [hp] at hres
          have hst : RP.base.publicationStatement pub = x' := hAl c x' w (d.ownCoins o) _ pub hres
          refine ⟨w, ?_, hrel, hst⟩
          rw [hdec] at hrep
          rw [← hrep]
          exact List.mem_cons_self
      · obtain ⟨w', hw', hrel', hst'⟩ := hrec.2 hAl x' pub htail
        refine ⟨w', ?_, hrel', hst'⟩
        cases htr : t.result.1 with
        | none => simpa [htr] using hw'
        | some _ => exact List.mem_cons_of_mem _ (by simpa [htr] using hw')
  | submit code next ih =>
    intro c st ss i j o s
    set t := (embed (external RP.base .requester code st ss)).runFrom d.oracle s
    set u := (embed (external RP.base (.verifier j) (E.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      d.oracle t.final
    have hte := embed_external_facts RP .requester code d.oracle st ss s
    have hue := embed_external_facts RP (.verifier j) (E.verify t.result.1) d.oracle t.result.2.1 t.result.2.2 t.final
    have hrec := ih u.result.1 c u.result.2.1 u.result.2.2 i (j+1) o u.final
    simp only [qrunOwn, wview_oracle, pscheduled, runFrom_bind, PTrace.runFrom,
      entries_inl, entries_append, hs_append, hs_submitted]
    refine ⟨by rw [hte.2.1, hue.2.1, List.nil_append, List.nil_append, hrec.1], fun hAl x' pub hmem => ?_⟩
    rcases List.mem_append.mp hmem with htmem | hrest
    · exact absurd htmem (hte.2.2 x' pub)
    · rcases List.mem_append.mp hrest with humem | hrest2
      · exact absurd humem (hue.2.2 x' pub)
      · rcases List.mem_cons.mp hrest2 with hhead | htail
        · cases hhead
        · exact hrec.2 hAl x' pub htail
  | advance proposed next ih =>
    intro c st ss i j o s
    have hrec := ih (E.contextStep c proposed) st ss i j o s
    simp only [qrunOwn, pscheduled, PTrace.runFrom, entries_inl, hs_context]
    refine ⟨hrec.1, fun hAl x' pub hmem => ?_⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
    · exact hrec.2 hAl x' pub htail

variable (V : PublicParser Public Statement Nullifier)

omit [DecidableEq Q] in
private theorem mem_ownReply_of_seenOwnBook {L : List (Entry Public Request Publication Q A Ctx)}
    {k : Nat} {s : Statement}
    (hs : s ∈ seenOwnBook RP.base V ((visible L).take k)) :
    ∃ x pub', Entry.event (.ownReply x (some pub')) ∈ L ∧ V.parse (RP.base.publicationStatement pub') = some s := by
  unfold seenOwnBook at hs
  rcases List.mem_filterMap.mp hs with ⟨e, he_take, he_parse⟩
  have he_vis : e ∈ visible L := List.mem_of_mem_take he_take
  unfold visible at he_vis
  rcases List.mem_filterMap.mp he_vis with ⟨ent, hent_L, hent_vis⟩
  cases e with
  | proved x rep =>
    cases rep with
    | none => simp at he_parse
    | some pub' =>
      cases ent with
      | read o q a =>
        cases o <;> simp [visibleEntry] at hent_vis
      | event ev =>
        cases ev with
        | ownReply x' rep' =>
          simp only [visibleEntry, Option.some.injEq, Seen.proved.injEq] at hent_vis
          rcases hent_vis with ⟨rfl, rfl⟩
          exact ⟨x', pub', hent_L, he_parse⟩
        | request _ _ _ => simp [visibleEntry] at hent_vis
        | checked _ _ _ => simp [visibleEntry] at hent_vis
        | samplerStarts _ => simp [visibleEntry] at hent_vis
        | codeStarts _ => simp [visibleEntry] at hent_vis
        | replyReturned _ _ dl => cases dl <;> simp [visibleEntry] at hent_vis
        | submitted _ _ _ => simp [visibleEntry] at hent_vis
        | contextChanged _ => simp [visibleEntry] at hent_vis
  | answer _ _ => simp at he_parse
  | called _ => simp at he_parse
  | reply _ => simp at he_parse
  | verdict _ _ => simp at he_parse
  | context _ => simp at he_parse

/-- Pointwise simulated-world reduction: `RedirectOwn` implies a win of `WitnessGame`
(with freshness) by `ownWitnessAdversary`. -/
theorem redirect_own_sim_witness (ctx : Ctx) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (hAl : OwnProveAligned RP.base E)
    (hOwn : RedirectOwn RP.base V (simLog RP E ctx C d)) :
    WitnessGame RP.base V (ownWitnessAdversary RP E ctx x0 C) d := by
  rcases hOwn with ⟨k, pub, s, ⟨_, _, hfresh, ⟨u, hu, hsh⟩⟩, hseen⟩
  obtain ⟨x, pub', hmem, hparse⟩ := mem_ownReply_of_seenOwnBook RP V hseen
  obtain ⟨hhs, hown⟩ := qrunOwn_sim RP E d x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  obtain ⟨w, hcand, hrel, hst⟩ := hown hAl x pub' hmem
  unfold WitnessGame WitnessWin ownWitnessAdversary
  refine ⟨x, w, s, hcand, ?_, ?_, ?_, hrel⟩
  · rw [← hst]; exact hparse
  · rw [hhs]; exact hfresh
  · rw [hhs]; exact ⟨u, hu, hsh⟩

/-- Simulated-world own-proof bound against `witnessAdvantage` (with freshness). -/
theorem redirect_own_sim_bound (ctx : Ctx) (x0 : Public)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hAl : OwnProveAligned RP.base E) :
    law.mass (fun d => RedirectOwn RP.base V (simLog RP E ctx C d)) ≤
      witnessAdvantage RP.base V law (ownWitnessAdversary RP E ctx x0 C) :=
  mass_mono law _ _ (fun d hd => redirect_own_sim_witness RP E V ctx x0 C d hAl hd)

/-- Simulated-world own-proof bound against `witnessAdvantageAnyX` (no freshness). -/
theorem redirect_own_sim_bound_anyX (ctx : Ctx) (x0 : Public)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hAl : OwnProveAligned RP.base E) :
    law.mass (fun d => RedirectOwn RP.base V (simLog RP E ctx C d)) ≤
      witnessAdvantageAnyX RP.base V RP.base.relation law (ownWitnessAdversary RP E ctx x0 C) := by
  apply le_trans (redirect_own_sim_bound RP E V ctx x0 law C hAl)
  apply mass_mono
  rintro d ⟨x, w, s, hc, hp, _, hu, hr⟩
  exact ⟨x, w, s, hc, hp, hu, hr⟩

/-- Real-world own-proof bound via `ReferenceTransportFor`. -/
theorem redirect_own_real_bound (ctx : Ctx) (x0 : Public)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (eps : ℚ) (hAl : OwnProveAligned RP.base E)
    (hT : ReferenceTransportFor RP E ctx law C eps) :
    law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) ≤
      witnessAdvantageAnyX RP.base V RP.base.relation law (ownWitnessAdversary RP E ctx x0 C) + eps := by
  have ht := hT (fun z => ∃ k pub s,
    (z.2[k]? = some (.verdict pub true) ∧
      V.parse (RP.base.publicationStatement pub) = some s ∧
      s ∉ z.1.filterMap V.parse ∧
      ∃ u ∈ z.1.filterMap V.parse, shares V s u) ∧
    s ∈ seenOwnBook RP.base V (z.2.take k))
  change law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) ≤
    law.mass (fun d => RedirectOwn RP.base V (simLog RP E ctx C d)) + eps at ht
  have hs := redirect_own_sim_bound_anyX RP E V ctx x0 law C hAl
  linarith

/-- Real-world own-proof bound via `FamilyVisibleTransportFor`. -/
theorem redirect_own_real_bound_family (ctx : Ctx) (x0 : Public)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (eps : ℚ) (hAl : OwnProveAligned RP.base E)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps) :
    law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) ≤
      witnessAdvantageAnyX RP.base V RP.base.relation law (ownWitnessAdversary RP E ctx x0 C) + eps :=
  redirect_own_real_bound RP E V ctx x0 law C eps hAl
    (reference_transport_of_family RP E ctx law C eps hPrivacy)

/-- Combined contract bound under family-dependent privacy, transporting
`RedirectHonestContact ∨ RedirectOwn` in ONE step (paying `eps` only once). -/
theorem contract_real_bound_own_family {W' : Type} (Rel : Public → W' → Prop)
    (ctx : Ctx) (x0 : Public)
    (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hAl : OwnProveAligned RP.base E)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) +
      witnessAdvantageAnyX RP.base V RP.base.relation law (ownWitnessAdversary RP E ctx x0 C) := by
  have hT := reference_transport_of_family RP E ctx law C eps hPrivacy
  have hpart : law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d) ∨
        RedirectOwn RP.base V (realLog RP E ctx C d)) :=
    mass_mono_support law _ _ (fun d hd => contract_honest_or_own RP.base V _ (hAligned d hd))
  have ht := hT (fun z =>
    (∃ k pub s, z.2[k]? = some (.verdict pub true) ∧
      V.parse (RP.base.publicationStatement pub) = some s ∧
      s ∉ deliveredBook RP.base V z.2 ∧ s ∉ seenOwnBook RP.base V (z.2.take k) ∧
      ∃ u ∈ z.1.filterMap V.parse, shares V s u) ∨
    (∃ k pub s, (z.2[k]? = some (.verdict pub true) ∧
      V.parse (RP.base.publicationStatement pub) = some s ∧
      s ∉ z.1.filterMap V.parse ∧
      ∃ u ∈ z.1.filterMap V.parse, shares V s u) ∧
      s ∈ seenOwnBook RP.base V (z.2.take k)))
  change law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d) ∨
      RedirectOwn RP.base V (realLog RP E ctx C d)) ≤
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d) ∨
      RedirectOwn RP.base V (simLog RP E ctx C d)) + eps at ht
  have hsplit := mass_or_le law
    (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d))
    (fun d => RedirectOwn RP.base V (simLog RP E ctx C d))
  have hhc := honest_contact_sim_boundC RP E V ctx Rel law x0 C extract
  have hown := redirect_own_sim_bound_anyX RP E V ctx x0 law C hAl
  linarith

end Core

/-! ## Counterexample without `OwnProveAligned` -/
section Counterexample

private def ceV : PublicParser (Fin 3) (Fin 3) (Fin 2) where
  parse := fun x => some x
  nullifiers := fun
    | ⟨0, _⟩ => [0]
    | ⟨1, _⟩ => [1]
    | ⟨2, _⟩ => [1]

private def ceBase : Provider Unit (Fin 3) Unit Unit (Fin 3) Unit Unit Unit Unit Unit Unit Unit Unit where
  publicOf := fun _ _ _ => 1
  allowed := fun _ _ => True
  allowedDecidable := fun _ _ => isTrue trivial
  wellFormed := fun _ => True
  relation := fun x _ => x ≠ 2
  relationDecidable := fun x _ => inferInstanceAs (Decidable (x ≠ 2))
  fixedFamily := fun _ _ => True
  witnessFor := fun _ _ _ => ()
  witnessFromFamily := fun _ _ _ _ => trivial
  allowedWellFormed := fun _ _ _ _ => trivial
  allowedWitness := fun _ _ _ _ => by decide
  witnessValid := fun _ _ => True
  allocationTotal := fun _ _ => True
  witnessValid_added := fun _ _ _ _ => trivial
  allocation_total_added := fun _ _ _ => trivial
  observeRead := fun _ _ _ => ()
  simObserveRead := fun _ _ _ => ()
  initial := ()
  simInitial := ()
  sampler := fun _ _ _ _ _ _ => .done ((), ())
  code := fun _ _ _ _ _ _ _ _ => .done (none, ())
  simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done (none, ())⟩
  publicationStatement := fun p => p
  cost := fun _ => ⟨0, 0⟩
  charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def ceRP : ProgProvider Unit (Fin 3) Unit Unit (Fin 3) Unit Unit Unit Unit Unit Unit Unit Unit where
  base := ceBase
  simulateP := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done ((none, []), ())⟩
  exposed := fun _ => []

private def ceE : Environment (Fin 3) Unit (Fin 3) Unit Unit Unit Unit where
  verify := fun _ => .done true
  ownProve := fun _ _ _ _ => .done (some 2)
  contextStep := fun _ _ => ()

private def ceC : Campaign (Fin 3) Unit Unit (Fin 3) Unit Unit Unit :=
  .call () true fun _ => .prove 0 () fun _ => .submit (.done 2) fun _ => .stop true

private def ceDraw : Draw Unit Unit Unit Unit where
  family := ()
  oracle := fun _ => ()
  samplerCoins := fun _ => ()
  codeCoins := fun _ => ()
  simSamplerCoins := fun _ => ()
  simCodeCoins := fun _ => ()
  ownCoins := fun _ => ()

private def ceLaw : HonestCall.Law (Draw Unit Unit Unit Unit) where
  weights := [(ceDraw, 1)]
  nonnegative := by intro z hz; simp at hz; subst hz; norm_num
  normalized := by simp

private theorem ce_pubOracle_val (c r : Unit) : pubOracle ceRP.base () c r = some 1 := rfl

private theorem ce_qeval_handed_eq {R : Type} (p : Program (Unit × Unit) (Option (Fin 3)) R) :
    ∀ x ∈ (qeval (pubOracle ceRP.base ()) p).2, x = 1 := by
  induction p with
  | done _ => intro x hx; cases hx
  | ask q next ih =>
    intro x hx
    simp only [qeval, ce_pubOracle_val, Option.toList_some, List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · rfl
    · exact ih (some 1) x hx'

/-- Without `OwnProveAligned`, `RedirectOwn` can have mass 1 with zero privacy loss,
while every witness-game adversary has `WitnessGame` advantage 0 and
`ownWitnessAdversary` has `WitnessGameAnyX` advantage 0. -/
theorem own_proof_unaligned_counterexample :
    FamilyVisibleTransportFor ceRP ceE () ceLaw ceC 0 ∧
    ceLaw.mass (fun d => RedirectOwn ceRP.base ceV (realLog ceRP ceE () ceC d)) = 1 ∧
    (∀ adv, witnessAdvantage ceRP.base ceV ceLaw adv = 0) ∧
    witnessAdvantageAnyX ceRP.base ceV ceRP.base.relation ceLaw
      (ownWitnessAdversary ceRP ceE () 0 ceC) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro test
    have hobs : observation (execution ceRP.base ceE .real () ceC ceDraw) =
        pobservation (pexecution ceRP ceE .simulated () ceC ceDraw) := by
      rfl
    have hle : ceLaw.mass (fun d => test d.family (observation (execution ceRP.base ceE .real () ceC d))) ≤
        ceLaw.mass (fun d => test d.family (pobservation (pexecution ceRP ceE .simulated () ceC d))) := by
      apply mass_mono_support ceLaw
      intro d hd
      simp [ceLaw] at hd
      subst hd
      rw [hobs]
      exact id
    linarith
  · have hown : RedirectOwn ceRP.base ceV (realLog ceRP ceE () ceC ceDraw) := by
      refine ⟨3, 2, 2, ⟨rfl, rfl, ?_, ⟨1, ?_, ⟨1, ?_, ?_⟩⟩⟩, ?_⟩ <;> decide
    simp [Law.mass, ceLaw, hown]
  · intro adv
    have hnot : ¬ WitnessGame ceRP.base ceV adv ceDraw := by
      rintro ⟨x, w, s, _, hparse, hfresh, ⟨u, hu, ⟨nf, hnf_s, hnf_u⟩⟩, hrel⟩
      simp only [ceV, Option.some.injEq] at hparse
      subst hparse
      rcases List.mem_filterMap.mp hu with ⟨y, hy, hy_parse⟩
      simp only [ceV, Option.some.injEq] at hy_parse
      subst hy_parse
      have hy1 : y = 1 := ce_qeval_handed_eq (adv (wview ceDraw)) y hy
      subst hy1
      have hne1 : x ≠ 1 := by
        intro hx1
        subst hx1
        exact hfresh (List.mem_filterMap.mpr ⟨1, hy, rfl⟩)
      have hne2 : x ≠ 2 := hrel
      fin_cases x
      · simp [ceV] at hnf_s hnf_u
        omega
      · exact hne1 rfl
      · exact hne2 rfl
    simp [witnessAdvantage, Law.mass, ceLaw, hnot]
  · have hnot : ¬ WitnessGameAnyX ceRP.base ceV ceRP.base.relation
        (ownWitnessAdversary ceRP ceE () 0 ceC) ceDraw := by
      rintro ⟨x, w, s, hc, hparse, ⟨u, hu, ⟨nf, hnf_s, hnf_u⟩⟩, _⟩
      have hval : qeval (pubOracle ceRP.base ()) (ownWitnessAdversary ceRP ceE () 0 ceC (wview ceDraw)) =
          ([(0, ())], [1]) := by
        rfl
      simp only [hval, List.mem_singleton, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, _⟩
      simp only [hval, List.filterMap_cons, ceV, List.filterMap_nil, List.mem_singleton] at hu
      subst hu
      simp only [ceV, Option.some.injEq] at hparse
      subst hparse
      simp [ceV] at hnf_s hnf_u
      omega
    simp [witnessAdvantageAnyX, Law.mass, ceLaw, hnot]

end Counterexample

end AspisRR.BlitzAll6

set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.OwnProveAligned
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.ownWitnessAdversary
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.qrunOwn_sim
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.redirect_own_sim_bound
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.redirect_own_sim_bound_anyX
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.redirect_own_real_bound
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.redirect_own_real_bound_family
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.contract_real_bound_own_family
set_option pp.maxSteps 10 in
#check @AspisRR.BlitzAll6.own_proof_unaligned_counterexample
#print axioms AspisRR.BlitzAll6.redirect_own_sim_bound
#print axioms AspisRR.BlitzAll6.redirect_own_sim_bound_anyX
#print axioms AspisRR.BlitzAll6.redirect_own_real_bound
#print axioms AspisRR.BlitzAll6.redirect_own_real_bound_family
#print axioms AspisRR.BlitzAll6.contract_real_bound_own_family
#print axioms AspisRR.BlitzAll6.own_proof_unaligned_counterexample
