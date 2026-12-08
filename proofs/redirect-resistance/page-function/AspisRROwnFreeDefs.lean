import AspisRRRustGameModel

/-! Step (1): Gate-free own-prover game definitions (`OwnCampaign`, `ownGame`, `ownRealLog`,
`OwnCampBounded`, `OwnInClass`) built on `AspisRRRustGameDefs`. No `P.relation` gate is
imposed on `.prove`; the own-prover family `own o c x w` decides for itself and may return
`none`. The attacker's witness type `W` is arbitrary. -/

set_option autoImplicit false

namespace AspisRROwnFree

open HonestCall AspisRR.RealCoupling AspisRREnv AspisRR.RustGame

/-- Campaign with an ungated `.prove` step over an arbitrary attacker witness type `W`,
extending `CtxCampaign`. -/
inductive OwnCampaign (Public W Request Publication Sub Q A Ctx : Type) where
  | stop : Bool → OwnCampaign Public W Request Publication Sub Q A Ctx
  | ask : Q → (A → OwnCampaign Public W Request Publication Sub Q A Ctx) →
      OwnCampaign Public W Request Publication Sub Q A Ctx
  | call : Request → (deliver : Bool) →
      (Option (Reply Publication) → OwnCampaign Public W Request Publication Sub Q A Ctx) →
      OwnCampaign Public W Request Publication Sub Q A Ctx
  | prove : Public → W →
      (Reply Publication → OwnCampaign Public W Request Publication Sub Q A Ctx) →
      OwnCampaign Public W Request Publication Sub Q A Ctx
  | submit : Program Q A Sub →
      (Bool → OwnCampaign Public W Request Publication Sub Q A Ctx) →
      OwnCampaign Public W Request Publication Sub Q A Ctx
  | advance : Ctx → OwnCampaign Public W Request Publication Sub Q A Ctx →
      OwnCampaign Public W Request Publication Sub Q A Ctx

section Defs

variable {Secrets Public Witness W Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Real-world game extending `ctxGame` with an ungated `.prove` step: on `.prove x w next`,
it runs `own o c x w` with origin `.ownProver o` and store hook `P.observeRead`, marks
`.ownReply x reply`, and continues with `reply` and ordinal `o + 1`. -/
def ownGame (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (d : Draw Secrets Q A Seed) :
    OwnCampaign Public W Request Publication Sub Q A Ctx →
    Ctx → Store → Nat → Nat → Nat →
    Trace Public Request Publication Q A Ctx (Bool × Store)
  | .stop b, _, st, _, _, _ => .done (b, st)
  | .ask q next, c, st, i, j, o => .read .requester q (fun a =>
      ownGame contextStep pubOf verdict own d (next a) c (P.observeRead q a st) i j o)
  | .call r deliver next, c, st, i, j, o =>
      (checkedCallReal P d i c r st).bind fun z =>
        .mark (.replyReturned i z.1 deliver)
          (ownGame contextStep pubOf verdict own d
            (next (if deliver then some z.1 else none)) c z.2 (i + 1) j o)
  | .prove x w next, c, st, i, j, o =>
      (externalReal P (.ownProver o) (own o c x w) st).bind fun z =>
        .mark (.ownReply x z.1)
          (ownGame contextStep pubOf verdict own d (next z.1) c z.2 i j (o + 1))
  | .submit code next, c, st, i, j, o =>
      (externalReal P .requester code st).bind fun z =>
        let b := verdict d.oracle z.1
        .mark (.submitted j (pubOf z.1) b)
          (ownGame contextStep pubOf verdict own d (next b) c z.2 i (j + 1) o)
  | .advance proposed next, c, st, i, j, o =>
      let c' := contextStep c proposed
      .mark (.contextChanged c') (ownGame contextStep pubOf verdict own d next c' st i j o)

def ownExecution (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (c : Ctx) (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :=
  (ownGame P contextStep pubOf verdict own d C c P.initial 0 0 0).run d.oracle

def ownRealLog (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (c : Ctx) (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    List (Entry Public Request Publication Q A Ctx) :=
  (ownExecution P contextStep pubOf verdict own c C d).2

end Defs

section Class

variable {Public W Request Publication Sub Q A Ctx : Type}

/-- Structural all-path fuel bound on `OwnCampaign`: own-prover oracle reads are charged
to the work budget `q` uniformly over every ordinal `o` and context `c`. -/
def OwnCampBounded
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication)) :
    Nat → Nat → Nat → OwnCampaign Public W Request Publication Sub Q A Ctx → Prop
  | _, _, _, .stop _ => True
  | 0, _, _, .ask _ _ => False
  | q + 1, k, n, .ask _ next => ∀ a, OwnCampBounded own q k n (next a)
  | _, _, 0, .call _ _ _ => False
  | q, k, n + 1, .call _ _ next => ∀ y, OwnCampBounded own q k n (next y)
  | q, k, n, .prove x w next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧ (∀ o c, ProgReadsBounded q1 (own o c x w)) ∧
        ∀ y, OwnCampBounded own q2 k n (next y)
  | _, 0, _, .submit _ _ => False
  | q, k + 1, n, .submit code next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧ ProgReadsBounded q1 code ∧
        ∀ v, OwnCampBounded own q2 k n (next v)
  | q, k, n, .advance _ next => OwnCampBounded own q k n next

/-- Convenience alias parameterized by an `HonestCall.Budget`. -/
def OwnInClass
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (b : HonestCall.Budget)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx) : Prop :=
  OwnCampBounded own b.work b.submissions b.calls C

end Class

#check @OwnCampaign
#check @ownGame
#check @ownRealLog
#check @OwnCampBounded
#check @OwnInClass

end AspisRROwnFree
