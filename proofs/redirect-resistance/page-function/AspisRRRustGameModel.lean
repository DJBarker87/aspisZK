import AspisRRRustGameDefs
import AspisRREnvCore

/-! Translation `toModel : CtxCampaign → Campaign` and budget preservation
(`CtxCampBounded q k n C → CampBounded q k n (toModel pubOf adm C)`). -/
set_option autoImplicit false

namespace AspisRR.RustGame

open HonestCall AspisRREnv

section Model

variable {Public Witness Request Publication Sub Q A Ctx : Type}

/-- Structural all-path fuel bound on `CtxCampaign`, matching `AspisRREnv.CampBounded`. -/
def CtxCampBounded : Nat → Nat → Nat →
    CtxCampaign Public Request Publication Sub Q A Ctx → Prop
  | _, _, _, .stop _ => True
  | 0, _, _, .ask _ _ => False
  | q + 1, k, n, .ask _ next => ∀ a, CtxCampBounded q k n (next a)
  | _, _, 0, .call _ _ _ => False
  | q, k, n + 1, .call _ _ next => ∀ y, CtxCampBounded q k n (next y)
  | _, 0, _, .submit _ _ => False
  | q, k + 1, n, .submit code next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧ ProgReadsBounded q1 code ∧ ∀ v, CtxCampBounded q2 k n (next v)
  | q, k, n, .advance _ next => CtxCampBounded q k n next

/-- Convenience alias parameterized by an `HonestCall.Budget`. -/
def CtxInClass (b : HonestCall.Budget)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) : Prop :=
  CtxCampBounded b.work b.submissions b.calls C

/-- Run a `Program`'s oracle queries as `.ask` steps of a `Campaign`, then pass its result
to a continuation campaign. -/
def askProg {R : Type} : Program Q A R →
    (R → Campaign Public Witness Request Publication Q A Ctx) →
    Campaign Public Witness Request Publication Q A Ctx
  | .done r, cont => cont r
  | .ask q next, cont => .ask q (fun a => askProg (next a) cont)

/-- Compile a `CtxCampaign` into a model-verifier `Campaign`: on `.submit code next`,
first execute `code`'s reads as requester `.ask`s, then submit `pubOf s` to the model
verifier and feed `b && adm s` to `next`. -/
def toModel (pubOf : Sub → Publication) (adm : Sub → Bool) :
    CtxCampaign Public Request Publication Sub Q A Ctx →
    Campaign Public Witness Request Publication Q A Ctx
  | .stop b => .stop b
  | .ask q next => .ask q (fun a => toModel pubOf adm (next a))
  | .call r deliver next => .call r deliver (fun y => toModel pubOf adm (next y))
  | .submit code next =>
      askProg code (fun s =>
        .submit (.done (pubOf s)) (fun b => toModel pubOf adm (next (b && adm s))))
  | .advance proposed next => .advance proposed (toModel pubOf adm next)

theorem campBounded_mono_q :
    ∀ (C : Campaign Public Witness Request Publication Q A Ctx) {q1 q2 k n : Nat},
      q1 ≤ q2 → CampBounded q1 k n C → CampBounded q2 k n C
  | .stop _, _, _, _, _, _, _ => trivial
  | .ask _ next, q1, q2, k, n, hle, h => by
      cases q1 with
      | zero => exact False.elim h
      | succ q1' =>
          cases q2 with
          | zero => omega
          | succ q2' =>
              intro a
              exact campBounded_mono_q (next a) (Nat.le_of_succ_le_succ hle) (h a)
  | .call _ _ next, q1, q2, k, n, hle, h => by
      cases n with
      | zero => exact False.elim h
      | succ n' =>
          intro y
          exact campBounded_mono_q (next y) hle (h y)
  | .prove _ _ _, _, _, _, _, _, h => False.elim h
  | .submit _ _, q1, q2, k, n, hle, h => by
      cases k with
      | zero => exact False.elim h
      | succ k' =>
          rcases h with ⟨r1, r2, hsum, hprog, hnext⟩
          exact ⟨r1, r2, Nat.le_trans hsum hle, hprog, hnext⟩
  | .advance _ next, q1, q2, k, n, hle, h =>
      campBounded_mono_q next hle h

theorem campBounded_askProg {R : Type} (p : Program Q A R)
    (cont : R → Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (q q1 q2 k n : Nat), q1 + q2 ≤ q → ProgReadsBounded q1 p →
      (∀ r, CampBounded q2 k n (cont r)) →
      CampBounded q k n (askProg p cont) := by
  induction p with
  | done r =>
      intro q q1 q2 k n hsum _ hcont
      exact campBounded_mono_q (cont r) (by omega) (hcont r)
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

theorem campBounded_toModel (pubOf : Sub → Publication) (adm : Sub → Bool)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) :
    ∀ (q k n : Nat), CtxCampBounded q k n C →
      CampBounded q k n (toModel (Witness := Witness) pubOf adm C) := by
  induction C with
  | stop _ =>
      intro _ _ _ _; trivial
  | ask q0 next ih =>
      intro q k n h
      cases q with
      | zero => exact False.elim h
      | succ q' => intro a; exact ih a q' k n (h a)
  | call r deliver next ih =>
      intro q k n h
      cases n with
      | zero => exact False.elim h
      | succ n' => intro y; exact ih y q k n' (h y)
  | submit code next ih =>
      intro q k n h
      cases k with
      | zero => exact False.elim h
      | succ k' =>
          rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
          refine campBounded_askProg code _ q q1 q2 (k' + 1) n hsum hcode (fun s => ?_)
          exact ⟨0, q2, by omega, trivial, fun b => ih (b && adm s) q2 k' n (hnext (b && adm s))⟩
  | advance proposed next ih =>
      intro q k n h
      exact ih q k n h

theorem inClass_toModel (pubOf : Sub → Publication) (adm : Sub → Bool)
    (b : HonestCall.Budget) (C : CtxCampaign Public Request Publication Sub Q A Ctx)
    (hC : CtxInClass b C) :
    InClass b (toModel (Witness := Witness) pubOf adm C) :=
  campBounded_toModel pubOf adm C b.work b.submissions b.calls hC

end Model

end AspisRR.RustGame
