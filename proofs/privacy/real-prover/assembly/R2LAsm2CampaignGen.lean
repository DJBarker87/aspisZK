import HonestCallProgrammedComposition

/-! # R2LAsm2CampaignGen — Generic Real-World `pobservation (pexecution ...)` Reduction

Imports ONLY `HonestCallProgrammedComposition` (lightweight, no `ProverAspis`, no `MfFixAvail`).
Proves that for ANY `RP : ProgProvider` whose real-world `code` agrees with a pure call function
`callFn` on reply and projected persistent store `proj : Store → PStore` (while `observeRead`
preserves `proj`), running `campaignObsGen` with `callFn` produces the EXACT same observation
as `pobservation (pexecution RP env .real c C d)` for every draw `d` and every campaign `C`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Asm2

open Classical
open HonestCall HonestCall.Rev2

/-- Evaluate an `HonestCall.Program` against oracle `H`, returning its result and the
visible oracle answers (recording `.answer q (H q)` when `emit = true`). -/
def runProgObsGen {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) (emit : Bool) :
    HonestCall.Program Q A R → R × List (Seen Public Request Publication Q A Ctx)
  | .done r => (r, [])
  | .ask q next =>
      let z := runProgObsGen H emit (next (H q))
      (z.1, if emit then .answer q (H q) :: z.2 else z.2)

/-- Generic campaign execution loop where every allowed honest call is answered by `callFn`,
threading ONLY the persistent store `PStore`. -/
def campaignLoopGen
    {Secrets Public Witness Request Publication Q A Ctx PStore Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Publication × PStore)
    (env : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) :
    Campaign Public Witness Request Publication Q A Ctx →
    Ctx → PStore → Nat → Nat → Nat →
    Bool × List (Seen Public Request Publication Q A Ctx)
  | .stop b, _, _, _, _, _ => (b, [])
  | .ask q next, c, store, i, j, o =>
      let z := campaignLoopGen publicOf allowed relation callFn env d (next (d.oracle q)) c store i j o
      (z.1, .answer q (d.oracle q) :: z.2)
  | .call r deliver next, c, store, i, j, o =>
      let x := publicOf d.family c r
      let (reply, nextStore) :=
        if @decide (allowed c r) (Classical.propDecidable _) then
          callFn i c r x d.oracle (d.samplerCoins i) store
        else (none, store)
      let tail := campaignLoopGen publicOf allowed relation callFn env d
        (next (if deliver then some reply else none)) c nextStore (i + 1) j o
      (tail.1, .called r :: (if deliver then [.reply reply] else []) ++ tail.2)
  | .prove x w next, c, store, i, j, o =>
      let prog :=
        if @decide (relation x w) (Classical.propDecidable _) then
          env.ownProve c x w (d.ownCoins o)
        else .done none
      let z := runProgObsGen d.oracle true prog
      let tail := campaignLoopGen publicOf allowed relation callFn env d (next z.1) c store i j (o + 1)
      (tail.1, z.2 ++ .proved x z.1 :: tail.2)
  | .submit code next, c, store, i, j, o =>
      let z := runProgObsGen d.oracle true code
      let v := runProgObsGen d.oracle false (env.verify z.1)
      let tail := campaignLoopGen publicOf allowed relation callFn env d (next v.1) c store i (j + 1) o
      (tail.1, z.2 ++ v.2 ++ .verdict z.1 v.1 :: tail.2)
  | .advance proposed next, c, store, i, j, o =>
      let c' := env.contextStep c proposed
      let tail := campaignLoopGen publicOf allowed relation callFn env d next c' store i j o
      (tail.1, .context c' :: tail.2)

private theorem trace_run_bind {Public Request Publication Q A Ctx R S : Type}
    (H : Q → A) (t : Trace Public Request Publication Q A Ctx R)
    (f : R → Trace Public Request Publication Q A Ctx S) :
    ((t.bind f).run H).1 = ((f (t.run H).1).run H).1 ∧
    ((t.bind f).run H).2 = (t.run H).2 ++ ((f (t.run H).1).run H).2 := by
  induction t with
  | done r => simp [Trace.bind, Trace.run]
  | read o q next ih =>
    obtain ⟨h1, h2⟩ := ih (H q)
    simp [Trace.bind, Trace.run, h1, h2]
  | mark e next ih =>
    obtain ⟨h1, h2⟩ := ih
    simp [Trace.bind, Trace.run, h1, h2]

private theorem visible_append {Public Request Publication Q A Ctx : Type}
    (l₁ l₂ : List (Entry Public Request Publication Q A Ctx)) :
    visible (l₁ ++ l₂) = visible l₁ ++ visible l₂ :=
  List.filterMap_append

private theorem visible_lift_silent {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) (origin : Origin)
    (hsilent : ∀ (q : Q) (a : A), visibleEntry (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) (.read origin q a) = none)
    (p : HonestCall.Program Q A R) :
    visible ((HonestCall.lift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) origin p).run H).2 = [] := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.lift, Trace.run, visible, List.filterMap_cons, hsilent q (H q)]
    exact ih (H q)

private theorem external_run_obs_gen
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore PStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (proj : Store → PStore)
    (hobs : ∀ q a st, proj (P.observeRead q a st) = proj st)
    (H : Q → A) (origin : Origin) (emit : Bool)
    (horig : ∀ (q : Q) (a : A),
      visibleEntry (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) (.read origin q a) =
      if emit then some (.answer q a) else none)
    (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore),
      let z := (external P origin p st ss).run H
      let z' := runProgObsGen H emit p
      z.1.1 = z'.1 ∧
      proj z.1.2.1 = proj st ∧
      visible z.2 = z'.2 := by
  induction p with
  | done r =>
    intro st ss
    exact ⟨rfl, rfl, rfl⟩
  | ask q next ih =>
    intro st ss
    obtain ⟨h1, h2, h3⟩ := ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)
    refine ⟨h1, h2.trans (hobs q (H q) st), ?_⟩
    simp only [external, Trace.run, visible, List.filterMap_cons, horig q (H q), runProgObsGen]
    cases emit <;> simpa [visible] using h3

/-- Generic campaign induction comparing `campaignLoopGen` against `game P env .real`. -/
theorem campaignLoopGen_eq_real_game
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore PStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (proj : Store → PStore)
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (sampOf : Seed → Sample)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Publication × PStore)
    (hpub : ∀ fam c r, P.publicOf fam c r = publicOf fam c r)
    (hallowEq : ∀ c r, P.allowed c r = allowed c r)
    (hrelEq : ∀ x w, P.relation x w = relation x w)
    (hobs : ∀ q a st, proj (P.observeRead q a st) = proj st)
    (hsamp : ∀ i c r x st sc, P.sampler i c r x st sc = .done (sampOf sc, st))
    (hcode : ∀ (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store),
      allowed c r →
      let x := publicOf d.family c r
      let sc := d.samplerCoins i
      let res := ((HonestCall.lift (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) (.code i)
        (P.code i c r x (P.witnessFor d.family c r) (sampOf sc) st (d.codeCoins i))).run d.oracle).1
      res.1 = (callFn i c r x d.oracle sc (proj st)).1 ∧
      proj res.2 = (callFn i c r x d.oracle sc (proj st)).2)
    (env : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      campaignLoopGen publicOf allowed relation callFn env d C c (proj st) i j o =
      observation ((game P env .real d C c st ss i j o).run d.oracle) := by
  induction C with
  | stop b =>
    intro c st ss i j o
    rfl
  | ask q next ih =>
    intro c st ss i j o
    have hrec := ih (d.oracle q) c (P.observeRead q (d.oracle q) st) (P.simObserveRead q (d.oracle q) ss) i j o
    rw [hobs q (d.oracle q) st] at hrec
    simp only [observation, visible] at hrec
    simp only [campaignLoopGen, game, Trace.run, observation, visible, List.filterMap_cons,
      visibleEntry, hrec]
  | advance proposed next ih =>
    intro c st ss i j o
    have hrec := ih (env.contextStep c proposed) st ss i j o
    simp only [observation, visible] at hrec
    simp only [campaignLoopGen, game, Trace.run, observation, visible, List.filterMap_cons,
      visibleEntry, hrec]
  | prove x w next ih =>
    intro c st ss i j o
    have hdec : @decide (P.relation x w) (P.relationDecidable x w) =
        @decide (relation x w) (Classical.propDecidable _) := by
      by_cases h : relation x w
      · have h' : P.relation x w := by rw [hrelEq]; exact h
        simp [h, h']
      · have h' : ¬ P.relation x w := by rw [hrelEq]; exact h
        simp [h, h']
    let prog :=
      if @decide (relation x w) (Classical.propDecidable _) then
        env.ownProve c x w (d.ownCoins o)
      else .done none
    have hext := external_run_obs_gen P proj hobs d.oracle (.ownProver o) true (fun _ _ => rfl) prog st ss
    rcases hext with ⟨hres, hproj, hvis⟩
    have hbind := trace_run_bind d.oracle (external P (.ownProver o) prog st ss)
      (fun z => Trace.mark (.ownReply x z.1) (game P env .real d (next z.1) c z.2.1 z.2.2 i j (o + 1)))
    have hrec := ih ((external P (.ownProver o) prog st ss).run d.oracle).1.1
      c ((external P (.ownProver o) prog st ss).run d.oracle).1.2.1
      ((external P (.ownProver o) prog st ss).run d.oracle).1.2.2 i j (o + 1)
    simp only [observation, visible] at hrec
    simp only [campaignLoopGen, game, hdec, observation]
    change ((campaignLoopGen publicOf allowed relation callFn env d (next (runProgObsGen d.oracle true prog).1) c
        (proj st) i j (o + 1)).1,
        (runProgObsGen d.oracle true prog).2 ++ .proved x (runProgObsGen d.oracle true prog).1 ::
        (campaignLoopGen publicOf allowed relation callFn env d (next (runProgObsGen d.oracle true prog).1) c
        (proj st) i j (o + 1)).2) =
      ((((external P (.ownProver o) prog st ss).bind fun z =>
          Trace.mark (.ownReply x z.1) (game P env .real d (next z.1) c z.2.1 z.2.2 i j (o + 1))).run d.oracle).1.1,
       visible (((external P (.ownProver o) prog st ss).bind fun z =>
          Trace.mark (.ownReply x z.1) (game P env .real d (next z.1) c z.2.1 z.2.2 i j (o + 1))).run d.oracle).2)
    rw [hbind.1, hbind.2, visible_append, ← hproj, ← hres, ← hvis, hrec]
    simp only [Trace.run, visible, List.filterMap_cons, visibleEntry]
  | submit code next ih =>
    intro c st ss i j o
    have hext1 := external_run_obs_gen P proj hobs d.oracle .requester true (fun _ _ => rfl) code st ss
    rcases hext1 with ⟨hres1, hproj1, hvis1⟩
    let z1 := (external P .requester code st ss).run d.oracle
    have hext2 := external_run_obs_gen P proj hobs d.oracle (.verifier j) false (fun _ _ => rfl)
      (env.verify z1.1.1) z1.1.2.1 z1.1.2.2
    rcases hext2 with ⟨hres2, hproj2, hvis2⟩
    let z2 := (external P (.verifier j) (env.verify z1.1.1) z1.1.2.1 z1.1.2.2).run d.oracle
    have hbind1 := trace_run_bind d.oracle (external P .requester code st ss)
      (fun z => (external P (.verifier j) (env.verify z.1) z.2.1 z.2.2).bind fun v =>
        Trace.mark (.submitted j z.1 v.1) (game P env .real d (next v.1) c v.2.1 v.2.2 i (j + 1) o))
    have hbind2 := trace_run_bind d.oracle
      (external P (.verifier j) (env.verify z1.1.1) z1.1.2.1 z1.1.2.2)
      (fun v => Trace.mark (.submitted j z1.1.1 v.1)
        (game P env .real d (next v.1) c v.2.1 v.2.2 i (j + 1) o))
    have hrec := ih z2.1.1 c z2.1.2.1 z2.1.2.2 i (j + 1) o
    simp only [observation, visible] at hrec
    simp only [campaignLoopGen, game, observation, hbind1.1, hbind1.2, visible_append]
    change ((campaignLoopGen publicOf allowed relation callFn env d
        (next (runProgObsGen d.oracle false (env.verify (runProgObsGen d.oracle true code).1)).1) c
        (proj st) i (j + 1) o).1,
        (runProgObsGen d.oracle true code).2 ++
        (runProgObsGen d.oracle false (env.verify (runProgObsGen d.oracle true code).1)).2 ++
        .verdict (runProgObsGen d.oracle true code).1
          (runProgObsGen d.oracle false (env.verify (runProgObsGen d.oracle true code).1)).1 ::
        (campaignLoopGen publicOf allowed relation callFn env d
          (next (runProgObsGen d.oracle false (env.verify (runProgObsGen d.oracle true code).1)).1) c
          (proj st) i (j + 1) o).2) =
      ((((external P (.verifier j) (env.verify z1.1.1) z1.1.2.1 z1.1.2.2).bind fun v =>
          Trace.mark (.submitted j z1.1.1 v.1) (game P env .real d (next v.1) c v.2.1 v.2.2 i (j + 1) o)).run d.oracle).1.1,
       visible z1.2 ++
       visible (((external P (.verifier j) (env.verify z1.1.1) z1.1.2.1 z1.1.2.2).bind fun v =>
          Trace.mark (.submitted j z1.1.1 v.1) (game P env .real d (next v.1) c v.2.1 v.2.2 i (j + 1) o)).run d.oracle).2)
    have hproj12 : proj z2.1.2.1 = proj st := hproj2.trans hproj1
    rw [hbind2.1, hbind2.2, visible_append, ← hproj12, ← hres1, ← hres2, ← hvis1, ← hvis2, hrec]
    simp only [Trace.run, visible, List.filterMap_cons, visibleEntry, List.append_assoc]
    rfl
  | call r deliver next ih =>
    intro c st ss i j o
    have hbind := trace_run_bind d.oracle (checkedCall P .real d i c r st ss)
      (fun z => Trace.mark (.replyReturned i z.1 deliver)
        (game P env .real d (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i + 1) j o))
    by_cases hallow : allowed c r
    · have hallowP : P.allowed c r := by rw [hallowEq]; exact hallow
      have hdecP : @decide (P.allowed c r) (P.allowedDecidable c r) = true :=
        @decide_eq_true (P.allowed c r) (P.allowedDecidable c r) hallowP
      let x := publicOf d.family c r
      let sc := d.samplerCoins i
      let codeTr := HonestCall.lift (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) (.code i)
        (P.code i c r x (P.witnessFor d.family c r) (sampOf sc) st (d.codeCoins i))
      obtain ⟨hcr1, hcr2⟩ := hcode d i c r st hallow
      have hvis_code : visible (codeTr.run d.oracle).2 = [] :=
        visible_lift_silent d.oracle (.code i) (fun _ _ => rfl) _
      have hchk1 : ((checkedCall P .real d i c r st ss).run d.oracle).1 =
          ((codeTr.run d.oracle).1.1, (codeTr.run d.oracle).1.2, ss) := by
        simp only [checkedCall, hpub, hdecP, ↓reduceIte, phaseCall, Provider.honest, hsamp,
          HonestCall.lift, Trace.bind, Trace.run, trace_run_bind, codeTr, x, sc]
      have hchk2 : visible ((checkedCall P .real d i c r st ss).run d.oracle).2 = [.called r] := by
        simp only [checkedCall, hpub, hdecP, ↓reduceIte, phaseCall, Provider.honest, hsamp,
          HonestCall.lift, Trace.bind, Trace.run, trace_run_bind, visible_append, visible,
          List.filterMap_cons, visibleEntry, List.append_nil]
        simpa [visible, codeTr, x, sc] using hvis_code
      have hrec := ih (if deliver then some (codeTr.run d.oracle).1.1 else none)
        c (codeTr.run d.oracle).1.2 ss (i + 1) j o
      rw [hcr2] at hrec
      simp only [observation, visible] at hrec
      simp only [campaignLoopGen, hallow, decide_true, ↓reduceIte, game, observation,
        hbind.1, hbind.2, visible_append, Trace.run, hchk1, hchk2, ← hcr1]
      cases deliver
      · simp only [Bool.false_eq_true, ↓reduceIte, visible, List.filterMap_cons, visibleEntry,
          List.nil_append, List.singleton_append] at hrec ⊢
        rw [hrec]
      · simp only [↓reduceIte, visible, List.filterMap_cons, visibleEntry,
          List.singleton_append] at hrec ⊢
        rw [hrec]
        rfl
    · have hallowP : ¬ P.allowed c r := by rw [hallowEq]; exact hallow
      have hdecP : @decide (P.allowed c r) (P.allowedDecidable c r) = false :=
        @decide_eq_false (P.allowed c r) (P.allowedDecidable c r) hallowP
      have hchk1 : ((checkedCall P .real d i c r st ss).run d.oracle).1 = (none, st, ss) := by
        simp only [checkedCall, hdecP, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hchk2 : visible ((checkedCall P .real d i c r st ss).run d.oracle).2 = [.called r] := by
        simp only [checkedCall, hdecP, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hrec := ih (if deliver then some none else none) c st ss (i + 1) j o
      simp only [observation, visible] at hrec
      simp only [campaignLoopGen, hallow, decide_false, Bool.false_eq_true, ↓reduceIte, game,
        observation, hbind.1, hbind.2, visible_append, Trace.run, hchk1, hchk2]
      cases deliver
      · simp only [Bool.false_eq_true, ↓reduceIte, visible, List.filterMap_cons, visibleEntry,
          List.nil_append, List.singleton_append] at hrec ⊢
        rw [hrec]
      · simp only [↓reduceIte, visible, List.filterMap_cons, visibleEntry,
          List.singleton_append] at hrec ⊢
        rw [hrec]
        rfl

/-- Generic `pobservation (pexecution RP env .real c C d)` equality for any `ProgProvider`. -/
theorem pobservation_pexecution_real_eq_gen
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore PStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (proj : Store → PStore)
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (relation : Public → Witness → Prop)
    (sampOf : Seed → Sample)
    (callFn : Nat → Ctx → Request → Public → (Q → A) → Seed → PStore → Reply Publication × PStore)
    (hpub : ∀ fam c r, RP.base.publicOf fam c r = publicOf fam c r)
    (hallowEq : ∀ c r, RP.base.allowed c r = allowed c r)
    (hrelEq : ∀ x w, RP.base.relation x w = relation x w)
    (hobs : ∀ q a st, proj (RP.base.observeRead q a st) = proj st)
    (hsamp : ∀ i c r x st sc, RP.base.sampler i c r x st sc = .done (sampOf sc, st))
    (hcode : ∀ (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store),
      allowed c r →
      let x := publicOf d.family c r
      let sc := d.samplerCoins i
      let res := ((HonestCall.lift (Public := Public) (Request := Request)
        (Publication := Publication) (Ctx := Ctx) (.code i)
        (RP.base.code i c r x (RP.base.witnessFor d.family c r) (sampOf sc) st (d.codeCoins i))).run d.oracle).1
      res.1 = (callFn i c r x d.oracle sc (proj st)).1 ∧
      proj res.2 = (callFn i c r x d.oracle sc (proj st)).2)
    (env : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    campaignLoopGen publicOf allowed relation callFn env d C c (proj RP.base.initial) 0 0 0 =
    pobservation (pexecution RP env .real c C d) := by
  unfold pobservation pexecution pscheduledExecution
  rw [pscheduled_real]
  obtain ⟨hres, _, _⟩ := runFrom_embed d.oracle
    (game RP.base env .real d C c RP.base.initial RP.base.simInitial 0 0 0)
    OracleState.empty rfl
  obtain ⟨hent, _⟩ := embed_facts d.oracle
    (game RP.base env .real d C c RP.base.initial RP.base.simInitial 0 0 0)
    OracleState.empty rfl
  rw [hres, hent]
  exact campaignLoopGen_eq_real_game RP.base proj publicOf allowed relation sampOf callFn
    hpub hallowEq hrelEq hobs hsamp hcode env d C c RP.base.initial RP.base.simInitial 0 0 0

#print axioms campaignLoopGen_eq_real_game
#print axioms pobservation_pexecution_real_eq_gen

end PTOP.R2L.Asm2
end
