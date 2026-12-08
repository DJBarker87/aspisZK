import HonestCallInterface
import HonestCallExecutionLemmas
import AspisRRRealCoupling

/-! Generic Rust-verdict game definitions (`CtxCampaign`, `ctxGame`, `ObserveInert`).
`ctxGame` runs the real world without model-verifier reads; store-hook independence
is captured by `ObserveInert`. -/
set_option autoImplicit false

namespace AspisRR.RustGame

open HonestCall AspisRR.RealCoupling

/-- Campaign without `.prove` whose `.submit` takes a submission-preparation program
returning a generic submission `Sub` (e.g. a transaction context). -/
inductive CtxCampaign (Public Request Publication Sub Q A Ctx : Type) where
  | stop : Bool → CtxCampaign Public Request Publication Sub Q A Ctx
  | ask : Q → (A → CtxCampaign Public Request Publication Sub Q A Ctx) →
      CtxCampaign Public Request Publication Sub Q A Ctx
  | call : Request → (deliver : Bool) →
      (Option (Reply Publication) → CtxCampaign Public Request Publication Sub Q A Ctx) →
      CtxCampaign Public Request Publication Sub Q A Ctx
  | submit : Program Q A Sub → (Bool → CtxCampaign Public Request Publication Sub Q A Ctx) →
      CtxCampaign Public Request Publication Sub Q A Ctx
  | advance : Ctx → CtxCampaign Public Request Publication Sub Q A Ctx →
      CtxCampaign Public Request Publication Sub Q A Ctx

section Defs

variable {Secrets Public Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Run a standalone program in the real world, updating `Store` via `P.observeRead`. -/
def externalReal {R : Type} (origin : Origin) : Program Q A R → Store →
    Trace Public Request Publication Q A Ctx (R × Store)
  | .done r, st => .done (r, st)
  | .ask q next, st => .read origin q (fun a => externalReal origin (next a) (P.observeRead q a st))

/-- Real-world checked call (identical to `checkedCall P .real`, without carrying `SimStore`). -/
def checkedCallReal (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) :
    Trace Public Request Publication Q A Ctx (Reply Publication × Store) :=
  let x := P.publicOf d.family c r
  .mark (.request i r x) (if @decide (P.allowed c r) (P.allowedDecidable c r) then
    .mark (.checked i x true)
      (phaseCall (P.honest d.family) (.sampler i) (.code i) i c r x st
        (d.samplerCoins i) (d.codeCoins i))
    else .mark (.checked i x false) (.done (none, st)))

/-- Real-world game with an oracle-dependent verdict function `verdict : (Q → A) → Sub → Bool`
(e.g. the Rust verifier) and no model-verifier reads. -/
def ctxGame (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool) (d : Draw Secrets Q A Seed) :
    CtxCampaign Public Request Publication Sub Q A Ctx →
    Ctx → Store → Nat → Nat →
    Trace Public Request Publication Q A Ctx (Bool × Store)
  | .stop b, _, st, _, _ => .done (b, st)
  | .ask q next, c, st, i, j => .read .requester q (fun a =>
      ctxGame contextStep pubOf verdict d (next a) c (P.observeRead q a st) i j)
  | .call r deliver next, c, st, i, j =>
      (checkedCallReal P d i c r st).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (ctxGame contextStep pubOf verdict d
            (next (if deliver then some z.1 else none)) c z.2 (i + 1) j)
  | .submit code next, c, st, i, j =>
      (externalReal P .requester code st).bind fun z =>
        let b := verdict d.oracle z.1
        .mark (.submitted j (pubOf z.1) b)
          (ctxGame contextStep pubOf verdict d (next b) c z.2 i (j + 1))
  | .advance proposed next, c, st, i, j =>
      let c' := contextStep c proposed
      .mark (.contextChanged c') (ctxGame contextStep pubOf verdict d next c' st i j)

def ctxExecution (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool) (c : Ctx)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) (d : Draw Secrets Q A Seed) :=
  (ctxGame P contextStep pubOf verdict d C c P.initial 0 0).run d.oracle

def ctxRealLog (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool) (c : Ctx)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) (d : Draw Secrets Q A Seed) :
    List (Entry Public Request Publication Q A Ctx) :=
  (ctxExecution P contextStep pubOf verdict c C d).2

/-- Store-hook independence: `Rel` is preserved by `P.observeRead` on either side, and
the honest sampler and code produce identical outputs and oracle reads on `Rel`-related stores
while preserving `Rel`. -/
structure ObserveInert (Rel : Store → Store → Prop) : Prop where
  refl : ∀ st, Rel st st
  observe_left : ∀ q a st1 st2, Rel st1 st2 → Rel (P.observeRead q a st1) st2
  observe_right : ∀ q a st1 st2, Rel st1 st2 → Rel st1 (P.observeRead q a st2)
  sampler : ∀ i c r x st1 st2 seed H, Rel st1 st2 →
    let z1 := progRun H (P.sampler i c r x st1 seed)
    let z2 := progRun H (P.sampler i c r x st2 seed)
    z1.1.1 = z2.1.1 ∧ z1.2 = z2.2 ∧ Rel z1.1.2 z2.1.2
  code : ∀ i c r x w s st1 st2 seed H, Rel st1 st2 →
    let z1 := progRun H (P.code i c r x w s st1 seed)
    let z2 := progRun H (P.code i c r x w s st2 seed)
    z1.1.1 = z2.1.1 ∧ z1.2 = z2.2 ∧ Rel z1.1.2 z2.1.2

theorem progRun_bind {R S : Type} (H : Q → A) (p : Program Q A R) (f : R → Program Q A S) :
    progRun H (p.bind f) =
      let z := progRun H p
      let w := progRun H (f z.1)
      (w.1, z.2 ++ w.2) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
      simp only [Program.bind, progRun, ih (H q), List.cons_append]

theorem lift_run_eq_progRun {R : Type} (origin : Origin) (H : Q → A) (p : Program Q A R) :
    (lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      origin p).run H =
      ((progRun H p).1, (progRun H p).2.map (fun qa => Entry.read origin qa.1 qa.2)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
      simp only [lift, Trace.run, progRun, ih (H q), List.map_cons]

end Defs

end AspisRR.RustGame
