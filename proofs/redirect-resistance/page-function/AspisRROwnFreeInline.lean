import AspisRROwnFreeDefs
import AspisRROwnRun

/-! Step (2): Gate-free inlining `inlineFree : OwnCampaign → CtxCampaign` (no relation test,
no provider in its arguments), budget preservation (`OwnCampBounded → CtxCampBounded`),
and pointwise `RedirectContract` equivalence for every draw and every verdict function. -/

set_option autoImplicit false

namespace AspisRROwnFree

open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent AspisRREnv AspisRR.RustGame AspisRROwn

section Inline

variable {Public W Request Publication Sub Q A Ctx : Type}

/-- Inline a `Program`'s oracle reads as requester `.ask` steps of a `CtxCampaign`. -/
def inlineCtxProg {R : Type} : Program Q A R →
    (R → CtxCampaign Public Request Publication Sub Q A Ctx) →
    CtxCampaign Public Request Publication Sub Q A Ctx
  | .done r, cont => cont r
  | .ask q next, cont => .ask q (fun a => inlineCtxProg (next a) cont)

/-- Inline every `.prove` step of an `OwnCampaign` into requester `.ask` steps of a
`CtxCampaign`. Takes no provider and performs no relation test. -/
def inlineFree (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication)) :
    OwnCampaign Public W Request Publication Sub Q A Ctx →
    Ctx → Nat → CtxCampaign Public Request Publication Sub Q A Ctx
  | .stop b, _, _ => .stop b
  | .ask q next, c, o => .ask q (fun a => inlineFree contextStep own (next a) c o)
  | .call r deliver next, c, o => .call r deliver (fun y => inlineFree contextStep own (next y) c o)
  | .prove x w next, c, o =>
      inlineCtxProg (own o c x w) (fun y => inlineFree contextStep own (next y) c (o + 1))
  | .submit code next, c, o => .submit code (fun v => inlineFree contextStep own (next v) c o)
  | .advance proposed next, c, o =>
      .advance proposed (inlineFree contextStep own next (contextStep c proposed) o)

theorem ctxCampBounded_mono_q :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) {q1 q2 k n : Nat},
      q1 ≤ q2 → CtxCampBounded q1 k n C → CtxCampBounded q2 k n C
  | .stop _, _, _, _, _, _, _ => trivial
  | .ask _ next, q1, q2, k, n, hle, h => by
      cases q1 with
      | zero => exact False.elim h
      | succ q1' =>
          cases q2 with
          | zero => omega
          | succ q2' =>
              intro a
              exact ctxCampBounded_mono_q (next a) (Nat.le_of_succ_le_succ hle) (h a)
  | .call _ _ next, q1, q2, k, n, hle, h => by
      cases n with
      | zero => exact False.elim h
      | succ n' =>
          intro y
          exact ctxCampBounded_mono_q (next y) hle (h y)
  | .submit _ _, q1, q2, k, n, hle, h => by
      cases k with
      | zero => exact False.elim h
      | succ k' =>
          rcases h with ⟨r1, r2, hsum, hprog, hnext⟩
          exact ⟨r1, r2, Nat.le_trans hsum hle, hprog, hnext⟩
  | .advance _ next, q1, q2, k, n, hle, h =>
      ctxCampBounded_mono_q next hle h

theorem ctxCampBounded_inlineCtxProg {R : Type} (p : Program Q A R)
    (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx) :
    ∀ (q q1 q2 k n : Nat), q1 + q2 ≤ q → ProgReadsBounded q1 p →
      (∀ r, CtxCampBounded q2 k n (cont r)) →
      CtxCampBounded q k n (inlineCtxProg p cont) := by
  induction p with
  | done r =>
      intro q q1 q2 k n hsum _ hcont
      exact ctxCampBounded_mono_q (cont r) (by omega) (hcont r)
  | ask q0 next ih =>
      intro q q1 q2 k n hsum hp hcont
      cases q1 with
      | zero => exact False.elim hp
      | succ q1' =>
          cases q with
          | zero => omega
          | succ q' =>
              intro a
              exact ih a q' q1' q2 k n (by omega) (hp a) hcont

theorem ctxCampBounded_inlineFree (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx) :
    ∀ (q k n : Nat) (c : Ctx) (o : Nat),
      OwnCampBounded own q k n C →
      CtxCampBounded q k n (inlineFree contextStep own C c o) := by
  induction C with
  | stop _ =>
      intro _ _ _ _ _ _; trivial
  | ask q0 next ih =>
      intro q k n c o h
      cases q with
      | zero => exact False.elim h
      | succ q' => intro a; exact ih a q' k n c o (h a)
  | call r deliver next ih =>
      intro q k n c o h
      cases n with
      | zero => exact False.elim h
      | succ n' => intro y; exact ih y q k n' c o (h y)
  | prove x w next ih =>
      intro q k n c o h
      rcases h with ⟨q1, q2, hsum, hown, hnext⟩
      exact ctxCampBounded_inlineCtxProg (own o c x w) _ q q1 q2 k n hsum (hown o c)
        (fun y => ih y q2 k n c (o + 1) (hnext y))
  | submit code next ih =>
      intro q k n c o h
      cases k with
      | zero => exact False.elim h
      | succ k' =>
          rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
          exact ⟨q1, q2, hsum, hcode, fun v => ih v q2 k' n c o (hnext v)⟩
  | advance proposed next ih =>
      intro q k n c o h
      exact ih q k n (contextStep c proposed) o h

theorem ctxInClass_inlineFree (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (b : HonestCall.Budget) (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (c : Ctx) (o : Nat) (hC : OwnInClass own b C) :
    CtxInClass b (inlineFree contextStep own C c o) :=
  ctxCampBounded_inlineFree contextStep own C b.work b.submissions b.calls c o hC

end Inline

section RunEquiv

variable {Secrets Public Witness W Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem stripOwnLog_externalReal_nonOwn {R : Type} (H : Q → A)
    (o : Origin) (ho : ∀ m, o ≠ .ownProver m) (p : Program Q A R) :
    ∀ (st : Store),
      stripOwnLog ((externalReal P o p st).run H).2 = ((externalReal P o p st).run H).2 := by
  induction p with
  | done r =>
      intro st; rfl
  | ask q next ih =>
      intro st
      simp only [externalReal, Trace.run, stripOwnLog, List.filterMap_cons,
        stripOwnEntry_read_nonOwn o ho]
      exact congrArg (Entry.read o q (H q) :: ·) (ih (H q) (P.observeRead q (H q) st))

theorem stripOwnLog_checkedCallReal (d : Draw Secrets Q A Seed)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) :
    stripOwnLog ((checkedCallReal P d i c r st).run d.oracle).2 =
      ((checkedCallReal P d i c r st).run d.oracle).2 := by
  unfold checkedCallReal
  dsimp only
  split_ifs with h
  · simp only [Trace.run, stripOwnLog, List.filterMap_cons, stripOwnEntry]
    exact congrArg _ (congrArg _
      (stripOwnLog_phaseCall d.oracle (P.honest d.family) (.sampler i) (.code i)
        (fun _ h => Origin.noConfusion h) (fun _ h => Origin.noConfusion h)
        i c r (P.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i)))
  · simp only [Trace.run, stripOwnLog, List.filterMap_cons, List.filterMap_nil, stripOwnEntry]

theorem ctxGame_inlineCtxProg_run {R : Type}
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool) (d : Draw Secrets Q A Seed)
    (p : Program Q A R) (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx) :
    ∀ (o : Nat) (c : Ctx) (st : Store) (i j : Nat),
      (ctxGame P contextStep pubOf verdict d (inlineCtxProg p cont) c st i j).run d.oracle =
        let z := (externalReal P (.ownProver o) p st).run d.oracle
        let w := (ctxGame P contextStep pubOf verdict d (cont z.1.1) c z.1.2 i j).run d.oracle
        (w.1, stripOwnLog z.2 ++ w.2) := by
  induction p with
  | done r =>
      intro o c st i j
      simp only [inlineCtxProg, externalReal, Trace.run, stripOwnLog, List.filterMap_nil,
        List.nil_append]
  | ask q next ih =>
      intro o c st i j
      simp only [inlineCtxProg, ctxGame, externalReal, Trace.run, stripOwnLog,
        List.filterMap_cons, stripOwnEntry, List.cons_append]
      rw [ih (d.oracle q) o c (P.observeRead q (d.oracle q) st) i j]
      rfl

theorem ownGame_inlineFree_run
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (d : Draw Secrets Q A Seed)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (i j o : Nat),
      let res := (ownGame P contextStep pubOf verdict own d C c st i j o).run d.oracle
      (ctxGame P contextStep pubOf verdict d (inlineFree contextStep own C c o) c st i j).run d.oracle =
        (res.1, stripOwnLog res.2) := by
  induction C with
  | stop b =>
      intro c st i j o
      simp only [inlineFree, ownGame, ctxGame, Trace.run, stripOwnLog, List.filterMap_nil]
  | ask q next ih =>
      intro c st i j o
      simp only [inlineFree, ownGame, ctxGame, Trace.run, stripOwnLog,
        List.filterMap_cons, stripOwnEntry]
      have h := ih (d.oracle q) c (P.observeRead q (d.oracle q) st) i j o
      dsimp only at h
      exact congrArg (fun r => (r.1, Entry.read .requester q (d.oracle q) :: r.2)) h
  | call r deliver next ih =>
      intro c st i j o
      simp only [inlineFree, ownGame, ctxGame, trace_run_bind, Trace.run,
        stripOwnLog_append, stripOwnLog_checkedCallReal]
      let z := (checkedCallReal P d i c r st).run d.oracle
      have h := ih (if deliver then some z.1.1 else none) c z.1.2 (i + 1) j o
      dsimp only at h
      change
        let w := (ctxGame P contextStep pubOf verdict d
          (inlineFree contextStep own (next (if deliver then some z.1.1 else none)) c o)
          c z.1.2 (i + 1) j).run d.oracle
        (w.1, z.2 ++ Entry.event (.replyReturned i z.1.1 deliver) :: w.2) =
        let res := (ownGame P contextStep pubOf verdict own d
          (next (if deliver then some z.1.1 else none)) c z.1.2 (i + 1) j o).run d.oracle
        (res.1, z.2 ++ stripOwnLog (Entry.event (.replyReturned i z.1.1 deliver) :: res.2))
      rw [h]
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
  | prove x w next ih =>
      intro c st i j o
      simp only [inlineFree, ownGame, trace_run_bind, Trace.run, stripOwnLog_append]
      rw [ctxGame_inlineCtxProg_run P contextStep pubOf verdict d (own o c x w) _ o c st i j]
      let z := (externalReal P (.ownProver o) (own o c x w) st).run d.oracle
      have h := ih z.1.1 c z.1.2 i j (o + 1)
      dsimp only at h
      change
        let w' := (ctxGame P contextStep pubOf verdict d
          (inlineFree contextStep own (next z.1.1) c (o + 1)) c z.1.2 i j).run d.oracle
        (w'.1, stripOwnLog z.2 ++ w'.2) =
        let res := (ownGame P contextStep pubOf verdict own d
          (next z.1.1) c z.1.2 i j (o + 1)).run d.oracle
        (res.1, stripOwnLog z.2 ++ stripOwnLog (Entry.event (.ownReply x z.1.1) :: res.2))
      rw [h]
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
  | submit code next ih =>
      intro c st i j o
      simp only [inlineFree, ownGame, ctxGame, trace_run_bind, Trace.run,
        stripOwnLog_append,
        stripOwnLog_externalReal_nonOwn P d.oracle .requester (fun _ h => Origin.noConfusion h)]
      let z := (externalReal P .requester code st).run d.oracle
      let b := verdict d.oracle z.1.1
      have h := ih b c z.1.2 i (j + 1) o
      dsimp only at h
      change
        let w := (ctxGame P contextStep pubOf verdict d
          (inlineFree contextStep own (next b) c o) c z.1.2 i (j + 1)).run d.oracle
        (w.1, z.2 ++ Entry.event (.submitted j (pubOf z.1.1) b) :: w.2) =
        let res := (ownGame P contextStep pubOf verdict own d
          (next b) c z.1.2 i (j + 1) o).run d.oracle
        (res.1, z.2 ++ stripOwnLog (Entry.event (.submitted j (pubOf z.1.1) b) :: res.2))
      rw [h]
      simp only [stripOwnLog, List.filterMap_cons, stripOwnEntry]
  | advance proposed next ih =>
      intro c st i j o
      simp only [inlineFree, ownGame, ctxGame, Trace.run, stripOwnLog,
        List.filterMap_cons, stripOwnEntry]
      have h := ih (contextStep c proposed) st i j o
      dsimp only at h
      exact congrArg (fun r => (r.1, Entry.event (.contextChanged (contextStep c proposed)) :: r.2)) h

theorem ctxRealLog_inlineFree
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (c : Ctx) (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    ctxRealLog P contextStep pubOf verdict c (inlineFree contextStep own C c 0) d =
      stripOwnLog (ownRealLog P contextStep pubOf verdict own c C d) :=
  congrArg Prod.snd (ownGame_inlineFree_run P contextStep pubOf verdict own d C c P.initial 0 0 0)

theorem redirectContract_ownRealLog_iff_ctxRealLog
    (V : PublicParser Public Statement Nullifier)
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (c : Ctx) (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    RedirectContract P V (ownRealLog P contextStep pubOf verdict own c C d) ↔
      RedirectContract P V
        (ctxRealLog P contextStep pubOf verdict c (inlineFree contextStep own C c 0) d) := by
  rw [ctxRealLog_inlineFree]
  exact (redirectContract_stripOwnLog_iff P V _).symm

end RunEquiv

#check @inlineFree
#check @ctxCampBounded_inlineFree
#check @ctxInClass_inlineFree
#check @ctxRealLog_inlineFree
#check @redirectContract_ownRealLog_iff_ctxRealLog
#print axioms ctxCampBounded_inlineFree
#print axioms redirectContract_ownRealLog_iff_ctxRealLog

end AspisRROwnFree
