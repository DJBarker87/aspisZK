import AspisRRRustGameModel
import AspisRRBlitzEventPartition

/-! Deterministic per-draw coupling between `ctxGame` (Rust verdict) and
`game .real (toModel pubOf adm C)` (model verifier), with `Disagree` stated
solely on the model run's submitted `Sub` list `modelSubs`. -/
set_option autoImplicit false

namespace AspisRR.RustGame

open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent

section Couple

variable {Secrets Public Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Runs the real execution of `toModel pubOf adm C` on draw `d` (independent of `verdict`)
and returns the list of `(s, modelVerdict)` pairs submitted along the run. -/
def modelSubs
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (d : Draw Secrets Q A Seed) :
    CtxCampaign Public Request Publication Sub Q A Ctx →
    Ctx → Store → Nat → List (Sub × Bool)
  | .stop _, _, _, _ => []
  | .ask q next, c, st, i =>
      let a := d.oracle q
      modelSubs E pubOf adm d (next a) c (P.observeRead q a st) i
  | .call r deliver next, c, st, i =>
      let z := (checkedCallReal P d i c r st).run d.oracle
      modelSubs E pubOf adm d (next (if deliver then some z.1.1 else none)) c z.1.2 (i + 1)
  | .submit code next, c, st, i =>
      let z := (externalReal P .requester code st).run d.oracle
      let v := (externalReal P (.verifier 0) (E.verify (pubOf z.1.1)) z.1.2).run d.oracle
      (z.1.1, v.1.1) :: modelSubs E pubOf adm d (next (v.1.1 && adm z.1.1)) c v.1.2 i
  | .advance proposed next, c, st, i =>
      modelSubs E pubOf adm d next (E.contextStep c proposed) st i

/-- Disagreement event from an arbitrary state `(c, st, i)` of the model run. -/
def DisagreeAt (E : Environment Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (verdict : (Q → A) → Sub → Bool) (d : Draw Secrets Q A Seed)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx)
    (c : Ctx) (st : Store) (i : Nat) : Prop :=
  ∃ s, (s, true) ∈ modelSubs P E pubOf adm d C c st i ∧
    adm s = true ∧ verdict d.oracle s = false

/-- Disagreement event on the real run of `toModel pubOf adm C`: some submission `s`
has model verdict `true`, `adm s = true`, and `verdict d.oracle s = false`. -/
def Disagree (E : Environment Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (verdict : (Q → A) → Sub → Bool) (c : Ctx)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) : Prop :=
  DisagreeAt P E pubOf adm verdict d C c P.initial 0

/-- Log relation preserved by the lockstep coupling when no disagreement occurs. -/
def LogCoupled (L1 L2 : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  honestStatements L1 = honestStatements L2 ∧
  (visible L1).length = (visible L2).length ∧
  ∀ (k : Nat) (pub : Publication), (visible L1)[k]? = some (Seen.verdict pub true) →
           (visible L2)[k]? = some (Seen.verdict pub true)

private theorem logCoupled_nil :
    LogCoupled (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) [] [] :=
  ⟨rfl, rfl, fun _ _ h => h⟩

private theorem honestStatements_append
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (L1 ++ L2) = honestStatements L1 ++ honestStatements L2 :=
  List.filterMap_append

private theorem visible_append
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) :
    visible (L1 ++ L2) = visible L1 ++ visible L2 :=
  List.filterMap_append

private theorem logCoupled_append_same
    (pref : List (Entry Public Request Publication Q A Ctx))
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogCoupled L1 L2) :
    LogCoupled (pref ++ L1) (pref ++ L2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [honestStatements_append, honestStatements_append, h.1]
  · rw [visible_append, visible_append, List.length_append, List.length_append, h.2.1]
  · intro k pub hk
    rw [visible_append] at hk ⊢
    by_cases hlt : k < (visible pref).length
    · rw [List.getElem?_append_left hlt] at hk ⊢
      exact hk
    · have hge : (visible pref).length ≤ k := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hk ⊢
      exact h.2.2 (k - (visible pref).length) pub hk

private theorem logCoupled_append_invisible_right
    {L1 L2 inv : List (Entry Public Request Publication Q A Ctx)}
    (hvis : visible inv = []) (hhon : honestStatements inv = [])
    (h : LogCoupled L1 L2) :
    LogCoupled L1 (inv ++ L2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [honestStatements_append, hhon, List.nil_append, h.1]
  · rw [visible_append, hvis, List.nil_append, h.2.1]
  · intro k pub hk
    rw [visible_append, hvis, List.nil_append]
    exact h.2.2 k pub hk

private theorem logCoupled_cons_submitted
    {j : Nat} {pub : Publication} {b1 b2 : Bool}
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (hb : b1 = true → b2 = true) (h : LogCoupled L1 L2) :
    LogCoupled (Public := Public) (Request := Request) (Q := Q) (A := A) (Ctx := Ctx)
      (.event (.submitted j pub b1) :: L1) (.event (.submitted j pub b2) :: L2) := by
  have hvis1 : visible (.event (.submitted j pub b1) :: L1) = Seen.verdict pub b1 :: visible L1 := rfl
  have hvis2 : visible (.event (.submitted j pub b2) :: L2) = Seen.verdict pub b2 :: visible L2 := rfl
  refine ⟨h.1, ?_, ?_⟩
  · rw [hvis1, hvis2, List.length_cons, List.length_cons, h.2.1]
  · intro k pub' hk
    rw [hvis1] at hk
    rw [hvis2]
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Seen.verdict.injEq] at hk ⊢
        exact ⟨hk.1, hb hk.2⟩
    | succ k' =>
        simp only [List.getElem?_cons_succ] at hk ⊢
        exact h.2.2 k' pub' hk

theorem logCoupled_redirectContract {Statement Nullifier : Type}
    (V : PublicParser Public Statement Nullifier)
    {L1 L2 : List (Entry Public Request Publication Q A Ctx)}
    (h : LogCoupled L1 L2) :
    RedirectContract P V L1 → RedirectContract P V L2 := by
  rintro ⟨k, pub, s, hvis, hparse, hnot, u, hu, hsh⟩
  have hbook : honestBook V L1 = honestBook V L2 := by
    simp only [honestBook, h.1]
  exact ⟨k, pub, s, h.2.2 k pub hvis, hparse, hbook ▸ hnot, u, hbook ▸ hu, hsh⟩

private theorem external_run_eq_externalReal {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore),
      let z := (external P origin p st ss).run H
      let w := (externalReal P origin p st).run H
      z.1.1 = w.1.1 ∧ z.1.2.1 = w.1.2 ∧ z.2 = w.2 := by
  induction p with
  | done r =>
      intro st ss; exact ⟨rfl, rfl, rfl⟩
  | ask q next ih =>
      intro st ss
      have h := ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)
      simp only [external, externalReal, Trace.run]
      exact ⟨h.1, h.2.1, congrArg (List.cons _) h.2.2⟩

private theorem externalReal_run_fst {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store), ((externalReal P origin p st).run H).1.1 = (progRun H p).1 := by
  induction p with
  | done r => intro _; rfl
  | ask q next ih =>
      intro st
      simp only [externalReal, Trace.run, progRun]
      exact ih (H q) (P.observeRead q (H q) st)

private theorem externalReal_run_fst_origin {R : Type} (o1 o2 : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store), ((externalReal P o1 p st).run H).1 = ((externalReal P o2 p st).run H).1 := by
  induction p with
  | done r => intro _; rfl
  | ask q next ih =>
      intro st
      simp only [externalReal, Trace.run]
      exact ih (H q) (P.observeRead q (H q) st)

private theorem external_run_verifier_logs {R : Type} (j : Nat) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore),
      visible ((external P (.verifier j) p st ss).run H).2 = [] ∧
      honestStatements ((external P (.verifier j) p st ss).run H).2 = [] := by
  induction p with
  | done r =>
      intro _ _; exact ⟨rfl, rfl⟩
  | ask q next ih =>
      intro st ss
      have h := ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)
      simp only [external, Trace.run, visible, honestStatements, List.filterMap_cons, visibleEntry]
      exact h

private theorem externalReal_rel_right {R : Type} {Rel : Store → Store → Prop}
    (hInert : ObserveInert P Rel) (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ st1 st2, Rel st1 st2 → Rel st1 ((externalReal P origin p st2).run H).1.2 := by
  induction p with
  | done r => intro _ _ h; exact h
  | ask q next ih =>
      intro st1 st2 h
      simp only [externalReal, Trace.run]
      exact ih (H q) st1 (P.observeRead q (H q) st2) (hInert.observe_right q (H q) st1 st2 h)

private theorem externalReal_rel_both {R : Type} {Rel : Store → Store → Prop}
    (hInert : ObserveInert P Rel) (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ st1 st2, Rel st1 st2 →
      let z1 := (externalReal P origin p st1).run H
      let z2 := (externalReal P origin p st2).run H
      z1.1.1 = z2.1.1 ∧ z1.2 = z2.2 ∧ Rel z1.1.2 z2.1.2 := by
  induction p with
  | done r => intro _ _ h; exact ⟨rfl, rfl, h⟩
  | ask q next ih =>
      intro st1 st2 h
      have h' := hInert.observe_right q (H q) _ _ (hInert.observe_left q (H q) st1 st2 h)
      have hr := ih (H q) (P.observeRead q (H q) st1) (P.observeRead q (H q) st2) h'
      simp only [externalReal, Trace.run]
      exact ⟨hr.1, congrArg (List.cons _) hr.2.1, hr.2.2⟩

private theorem game_askProg_run {R : Type}
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (p : Program Q A R)
    (cont : R → Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      (HonestCall.game P E .real d (askProg p cont) c st ss i j o).run d.oracle =
        let z := (external P .requester p st ss).run d.oracle
        let w := (HonestCall.game P E .real d (cont z.1.1) c z.1.2.1 z.1.2.2 i j o).run d.oracle
        (w.1, z.2 ++ w.2) := by
  induction p with
  | done r =>
      intro c st ss i j o
      simp only [askProg, external, Trace.run, List.nil_append]
  | ask q next ih =>
      intro c st ss i j o
      simp only [askProg, HonestCall.game, external, Trace.run,
        ih (d.oracle q) c (P.observeRead q (d.oracle q) st) (P.simObserveRead q (d.oracle q) ss) i j o,
        List.cons_append]

private theorem checkedCallReal_rel_checkedCall {Rel : Store → Store → Prop}
    (hInert : ObserveInert P Rel) (d : Draw Secrets Q A Seed)
    (i : Nat) (c : Ctx) (r : Request) (st1 st2 : Store) (ss : SimStore)
    (hRel : Rel st1 st2) :
    let z1 := (checkedCallReal P d i c r st1).run d.oracle
    let z2 := (checkedCall P .real d i c r st2 ss).run d.oracle
    z1.1.1 = z2.1.1 ∧ z1.2 = z2.2 ∧ Rel z1.1.2 z2.1.2.1 := by
  dsimp only
  simp only [checkedCallReal, checkedCall]
  by_cases hallow : @decide (P.allowed c r) (P.allowedDecidable c r) = true
  · simp only [hallow, ↓reduceIte, Trace.run, phaseCall, Provider.honest, run_bind,
      lift_run_eq_progRun]
    have hs := hInert.sampler i c r (P.publicOf d.family c r) st1 st2 (d.samplerCoins i) d.oracle hRel
    rcases hs with ⟨hs1, hs2, hsRel⟩
    have hc := hInert.code i c r (P.publicOf d.family c r) (P.witnessFor d.family c r)
      (progRun d.oracle (P.sampler i c r (P.publicOf d.family c r) st1 (d.samplerCoins i))).1.1
      (progRun d.oracle (P.sampler i c r (P.publicOf d.family c r) st1 (d.samplerCoins i))).1.2
      (progRun d.oracle (P.sampler i c r (P.publicOf d.family c r) st2 (d.samplerCoins i))).1.2
      (d.codeCoins i) d.oracle hsRel
    rw [← hs1]
    simp only [hs2, hc.1, hc.2.1, List.append_nil, true_and]
    exact hc.2.2
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, Trace.run, true_and]
    exact hRel

private theorem checkedCall_real_eq_checkedCallReal
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    let z1 := (checkedCallReal P d i c r st).run d.oracle
    let z2 := (checkedCall P .real d i c r st ss).run d.oracle
    z1.1.1 = z2.1.1 ∧ z1.1.2 = z2.1.2.1 ∧ z1.2 = z2.2 := by
  dsimp only
  simp only [checkedCallReal, checkedCall]
  by_cases hallow : @decide (P.allowed c r) (P.allowedDecidable c r) = true
  · simp only [hallow, ↓reduceIte, Trace.run, run_bind, List.append_nil, and_self]
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, Trace.run, and_self]

/-- Core deterministic lockstep coupling by structural induction on `C : CtxCampaign`. -/
theorem coupling_core {Rel : Store → Store → Prop}
    (hInert : ObserveInert P Rel)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (verdict : (Q → A) → Sub → Bool)
    (hA : ∀ H s, verdict H s = true →
      adm s = true ∧ (progRun H (E.verify (pubOf s))).1 = true)
    (d : Draw Secrets Q A Seed)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) :
    ∀ (c : Ctx) (st1 st2 : Store) (ss : SimStore) (i j o : Nat),
      Rel st1 st2 →
      DisagreeAt P E pubOf adm verdict d C c st2 i ∨
      LogCoupled
        ((ctxGame P E.contextStep pubOf verdict d C c st1 i j).run d.oracle).2
        ((HonestCall.game P E .real d (toModel (Witness := Witness) pubOf adm C) c st2 ss i j o).run d.oracle).2 := by
  induction C with
  | stop b =>
      intro c st1 st2 ss i j o _
      exact Or.inr (logCoupled_nil)
  | ask q next ih =>
      intro c st1 st2 ss i j o hRel
      have hRel' := hInert.observe_right q (d.oracle q) _ _
        (hInert.observe_left q (d.oracle q) st1 st2 hRel)
      rcases ih (d.oracle q) c (P.observeRead q (d.oracle q) st1)
          (P.observeRead q (d.oracle q) st2) (P.simObserveRead q (d.oracle q) ss) i j o hRel'
        with hDis | hCoup
      · exact Or.inl hDis
      · exact Or.inr (logCoupled_append_same [.read .requester q (d.oracle q)] hCoup)
  | call r deliver next ih =>
      intro c st1 st2 ss i j o hRel
      have hcc := checkedCallReal_rel_checkedCall P hInert d i c r st1 st2 ss hRel
      have hcm := checkedCall_real_eq_checkedCallReal P d i c r st2 ss
      simp only [ctxGame, toModel, HonestCall.game, run_bind, Trace.run]
      rcases hcc with ⟨hrep, hlog, hstRel⟩
      rcases hcm with ⟨hrepM, hstM, _⟩
      have hrep_eq : ((checkedCallReal P d i c r st1).run d.oracle).1.1 =
          ((checkedCallReal P d i c r st2).run d.oracle).1.1 := hrep.trans hrepM.symm
      rw [hrep, hlog]
      rcases ih (if deliver then some ((checkedCall P .real d i c r st2 ss).run d.oracle).1.1 else none)
          c ((checkedCallReal P d i c r st1).run d.oracle).1.2
          ((checkedCall P .real d i c r st2 ss).run d.oracle).1.2.1
          ((checkedCall P .real d i c r st2 ss).run d.oracle).1.2.2 (i + 1) j o hstRel
        with hDis | hCoup
      · left
        unfold DisagreeAt at hDis ⊢
        simp only [modelSubs]
        rw [hrepM, hstM]
        exact hDis
      · right
        have hstep := logCoupled_append_same
          [.event (.replyReturned i ((checkedCall P .real d i c r st2 ss).run d.oracle).1.1 deliver)] hCoup
        exact logCoupled_append_same ((checkedCall P .real d i c r st2 ss).run d.oracle).2 hstep
  | submit code next ih =>
      intro c st1 st2 ss i j o hRel
      have hreq := externalReal_rel_both P hInert .requester d.oracle code st1 st2 hRel
      have hreqE := external_run_eq_externalReal P .requester d.oracle code st2 ss
      rcases hreq with ⟨hsEq, hreqLog, hst1Rel⟩
      rcases hreqE with ⟨hsE, hstE, hlogE⟩
      let s := ((externalReal P .requester code st2).run d.oracle).1.1
      let st1' := ((externalReal P .requester code st1).run d.oracle).1.2
      let st2' := ((externalReal P .requester code st2).run d.oracle).1.2
      let ss' := ((external P .requester code st2 ss).run d.oracle).1.2.2
      have hverE := external_run_eq_externalReal P (.verifier j) d.oracle (E.verify (pubOf s)) st2' ss'
      have hverOrig := externalReal_run_fst_origin P (.verifier j) (.verifier 0) d.oracle (E.verify (pubOf s)) st2'
      have hverLogs := external_run_verifier_logs P j d.oracle (E.verify (pubOf s)) st2' ss'
      have hverFst := externalReal_run_fst P (.verifier 0) d.oracle (E.verify (pubOf s)) st2'
      have hst2Rel : Rel st1' ((externalReal P (.verifier 0) (E.verify (pubOf s)) st2').run d.oracle).1.2 :=
        externalReal_rel_right P hInert (.verifier 0) d.oracle (E.verify (pubOf s)) st1' st2' hst1Rel
      let vM := ((externalReal P (.verifier 0) (E.verify (pubOf s)) st2').run d.oracle).1.1
      let st2'' := ((externalReal P (.verifier 0) (E.verify (pubOf s)) st2').run d.oracle).1.2
      let ss'' := ((external P (.verifier j) (E.verify (pubOf s)) st2' ss').run d.oracle).1.2.2
      have hvM_eq : vM = (progRun d.oracle (E.verify (pubOf s))).1 := hverFst
      have hver1_eq : ((external P (.verifier j) (E.verify (pubOf s)) st2' ss').run d.oracle).1.1 = vM :=
        hverE.1.trans (congrArg Prod.fst hverOrig)
      have hverSt_eq : ((external P (.verifier j) (E.verify (pubOf s)) st2' ss').run d.oracle).1.2.1 = st2'' :=
        hverE.2.1.trans (congrArg Prod.snd hverOrig)
      by_cases hdisNow : vM = true ∧ adm s = true ∧ verdict d.oracle s = false
      · left
        refine ⟨s, ?_, hdisNow.2.1, hdisNow.2.2⟩
        simp only [modelSubs]
        rw [← hdisNow.1]
        exact List.mem_cons_self
      · have hbit : verdict d.oracle s = (vM && adm s) := by
          cases hR : verdict d.oracle s
          · cases hv : vM
            · rfl
            · cases ha : adm s
              · rfl
              · exact False.elim (hdisNow ⟨hv, ha, hR⟩)
          · have ⟨ha, hv⟩ := hA d.oracle s hR
            rw [hvM_eq, hv, ha]; rfl
        have hmark : verdict d.oracle s = true → vM = true := by
          intro hR
          rw [hvM_eq]
          exact (hA d.oracle s hR).2
        rcases ih (vM && adm s) c st1' st2'' ss'' i (j + 1) o hst2Rel with hDis | hCoup
        · left
          rcases hDis with ⟨s', hs', hadm', hverd'⟩
          refine ⟨s', ?_, hadm', hverd'⟩
          simp only [modelSubs]
          exact List.mem_cons_of_mem _ hs'
        · right
          simp only [ctxGame, toModel, game_askProg_run, HonestCall.game, run_bind, Trace.run, external,
            List.nil_append]
          change LogCoupled
            (((externalReal P .requester code st1).run d.oracle).2 ++
              (.event (.submitted j (pubOf ((externalReal P .requester code st1).run d.oracle).1.1)
                (verdict d.oracle ((externalReal P .requester code st1).run d.oracle).1.1)) ::
                ((ctxGame P E.contextStep pubOf verdict d
                  (next (verdict d.oracle ((externalReal P .requester code st1).run d.oracle).1.1))
                  c st1' i (j + 1)).run d.oracle).2))
            (((external P .requester code st2 ss).run d.oracle).2 ++
              (((external P (.verifier j)
                  (E.verify (pubOf ((external P .requester code st2 ss).run d.oracle).1.1))
                  ((external P .requester code st2 ss).run d.oracle).1.2.1 ss').run d.oracle).2 ++
                (.event (.submitted j
                  (pubOf ((external P .requester code st2 ss).run d.oracle).1.1)
                  ((external P (.verifier j)
                    (E.verify (pubOf ((external P .requester code st2 ss).run d.oracle).1.1))
                    ((external P .requester code st2 ss).run d.oracle).1.2.1 ss').run d.oracle).1.1) ::
                  ((HonestCall.game P E .real d
                    (toModel (Witness := Witness) pubOf adm
                      (next (((external P (.verifier j)
                        (E.verify (pubOf ((external P .requester code st2 ss).run d.oracle).1.1))
                        ((external P .requester code st2 ss).run d.oracle).1.2.1 ss').run d.oracle).1.1 &&
                        adm ((external P .requester code st2 ss).run d.oracle).1.1)))
                    c
                    ((external P (.verifier j)
                      (E.verify (pubOf ((external P .requester code st2 ss).run d.oracle).1.1))
                      ((external P .requester code st2 ss).run d.oracle).1.2.1 ss').run d.oracle).1.2.1
                    ((external P (.verifier j)
                      (E.verify (pubOf ((external P .requester code st2 ss).run d.oracle).1.1))
                      ((external P .requester code st2 ss).run d.oracle).1.2.1 ss').run d.oracle).1.2.2
                    i (j + 1) o).run d.oracle).2)))
          rw [hreqLog, hlogE, hsEq, hsE, hstE, hver1_eq, hverSt_eq]
          have hsub : LogCoupled
              (.event (.submitted j (pubOf s) (verdict d.oracle s)) ::
                ((ctxGame P E.contextStep pubOf verdict d (next (verdict d.oracle s))
                  c st1' i (j + 1)).run d.oracle).2)
              (.event (.submitted j (pubOf s) vM) ::
                ((HonestCall.game P E .real d (toModel (Witness := Witness) pubOf adm (next (vM && adm s)))
                  c st2'' ss'' i (j + 1) o).run d.oracle).2) := by
            rw [hbit]
            exact logCoupled_cons_submitted (by rw [← hbit]; exact hmark) hCoup
          have hinv := logCoupled_append_invisible_right hverLogs.1 hverLogs.2 hsub
          exact logCoupled_append_same ((externalReal P .requester code st2).run d.oracle).2 hinv
  | advance proposed next ih =>
      intro c st1 st2 ss i j o hRel
      rcases ih (E.contextStep c proposed) st1 st2 ss i j o hRel with hDis | hCoup
      · exact Or.inl hDis
      · exact Or.inr (logCoupled_append_same [.event (.contextChanged (E.contextStep c proposed))] hCoup)

/-- Per-draw coupling theorem: under `ObserveInert P Rel` and soundness hypothesis `(A)`,
a Rust-verdict redirect implies either a model-verdict redirect of `toModel pubOf adm C`
or a disagreement `Disagree` on the model run. -/
theorem redirectContract_ctx_imp_model_or_disagree {Rel : Store → Store → Prop}
    {Statement Nullifier : Type}
    (hInert : ObserveInert P Rel)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (verdict : (Q → A) → Sub → Bool)
    (hA : ∀ H s, verdict H s = true →
      adm s = true ∧ (progRun H (E.verify (pubOf s))).1 = true)
    (c : Ctx) (C : CtxCampaign Public Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    RedirectContract P V (ctxRealLog P E.contextStep pubOf verdict c C d) →
      RedirectContract P V
        ((execution P E .real c (toModel (Witness := Witness) pubOf adm C) d).2) ∨
      Disagree P E pubOf adm verdict c C d := by
  intro hRed
  rcases coupling_core P hInert E pubOf adm verdict hA d C c P.initial P.initial P.simInitial
      0 0 0 (hInert.refl P.initial) with hDis | hCoup
  · exact Or.inr hDis
  · exact Or.inl (logCoupled_redirectContract P V hCoup hRed)

end Couple

end AspisRR.RustGame
