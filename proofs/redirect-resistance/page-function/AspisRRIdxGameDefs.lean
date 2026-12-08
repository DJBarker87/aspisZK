import AspisRROwnFreeDefs
import AspisRRBlitzEventPartition
import AttSimAdapter

/-! Step (1): Functional-call own-prover game (`fnGame`, `fnLog`, `FnRedirectContract`,
`IdxRedirectContract`) with publication type `WireI := ManySpend.AttSampler.Wire` and
nonce store `NonceStore := PVSim.Prelude.Store`. Honest calls are replaced by a pure
function `F : Request → (Q → A) → Coins → Store → Reply Publication × Store` applied
to the call's real coins, with no honest reads logged. -/

set_option autoImplicit false

namespace AspisRRIdxGame

open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent
open AspisRROwnFree
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Indexed publication wire from the privacy lane (`Publication × Nat`). -/
abbrev WireI : Type := ManySpend.AttSampler.Wire

/-- Statement projection for `WireI` (first component's statement). -/
def wireIStatement (w : WireI) : AspisRR.Public := w.1.statement

/-- Nonce store carried across honest calls (without read history). -/
abbrev NonceStore : Type := PVSim.Prelude.Store

/-- Functional honest-call signature over `WireI` and `NonceStore`. -/
abbrev IdxHonestFn : Type :=
  ManySpend.Request → (Bytes → State) →
    PTOP.AspisPrivacyCertificate50P.PC50 → NonceStore → Reply WireI × NonceStore

section Defs

variable {Secrets Public W Request Publication Sub Q A Ctx Store Seed Coins : Type}

/-- Real-world game with an ungated own-prover step and a functional honest call `F`.
No honest reads are logged and the store is updated only by allowed honest calls. -/
def fnGame
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (d : Draw Secrets Q A Seed) :
    OwnCampaign Public W Request Publication Sub Q A Ctx →
    Ctx → Store → Nat → Nat → Nat →
    Trace Public Request Publication Q A Ctx (Bool × Store)
  | .stop b, _, st, _, _, _ => .done (b, st)
  | .ask q next, c, st, i, j, o => .read .requester q (fun a =>
      fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
        (next a) c st i j o)
  | .call r deliver next, c, st, i, j, o =>
      let x := publicOf d.family c r
      .mark (.request i r x)
        (if @decide (allowed c r) (allowedDec c r) then
          .mark (.checked i x true)
            (let z := F r d.oracle (realCoins (d.samplerCoins i)) st
             .mark (.replyReturned i z.1 deliver)
               (fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
                 (next (if deliver then some z.1 else none)) c z.2 (i + 1) j o))
        else
          .mark (.checked i x false)
            (.mark (.replyReturned i none deliver)
              (fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
                (next (if deliver then some none else none)) c st (i + 1) j o)))
  | .prove x w next, c, st, i, j, o =>
      (lift (.ownProver o) (own o c x w)).bind fun rep =>
        .mark (.ownReply x rep)
          (fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
            (next rep) c st i j (o + 1))
  | .submit code next, c, st, i, j, o =>
      (lift .requester code).bind fun sub =>
        let b := verdict d.oracle sub
        .mark (.submitted j (pubOf sub) b)
          (fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
            (next b) c st i (j + 1) o)
  | .advance proposed next, c, st, i, j, o =>
      let c' := contextStep c proposed
      .mark (.contextChanged c')
        (fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
          next c' st i j o)

def fnExecution
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (initial : Store) (c : Ctx)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :=
  (fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d
    C c initial 0 0 0).run d.oracle

def fnLog
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (initial : Store) (c : Ctx)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    List (Entry Public Request Publication Q A Ctx) :=
  (fnExecution publicOf allowed allowedDec realCoins F contextStep pubOf verdict own
    initial c C d).2

/-- Contract 12.2 / 12.6 redirect predicate parameterized only by `pubStmt`. -/
def FnContractAt {Statement Nullifier : Type}
    (pubStmt : Publication → Public)
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx))
    (k : Nat) (pub : Publication) (s : Statement) : Prop :=
  (visible L)[k]? = some (.verdict pub true) ∧
  V.parse (pubStmt pub) = some s ∧ s ∉ honestBook V L ∧
  ∃ u ∈ honestBook V L, shares V s u

def FnRedirectContract {Statement Nullifier : Type}
    (pubStmt : Publication → Public)
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, FnContractAt pubStmt V L k pub s

theorem fnRedirectContract_iff_redirectContract
    {Witness SimStore Sample SimSample Statement Nullifier : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    FnRedirectContract P.publicationStatement V L ↔ RedirectContract P V L :=
  Iff.rfl

/-- `RedirectContract` on `WireI` logs, reading the statement from the first component. -/
def IdxRedirectContract {Q A Ctx Statement Nullifier : Type}
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (L : List (Entry AspisRR.Public ManySpend.Request WireI Q A Ctx)) : Prop :=
  FnRedirectContract wireIStatement V L

theorem fnGame_congr_trace
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F F' : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (d : Draw Secrets Q A Seed)
    (hagree : ∀ c r, allowed c r → ∀ H pc st, F r H pc st = F' r H pc st)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx) :
    ∀ c st i j o,
      fnGame publicOf allowed allowedDec realCoins F contextStep pubOf verdict own d C c st i j o =
      fnGame publicOf allowed allowedDec realCoins F' contextStep pubOf verdict own d C c st i j o := by
  induction C with
  | stop b =>
      intro c st i j o
      rfl
  | ask q next ih =>
      intro c st i j o
      simp only [fnGame]
      congr 1
      funext a
      exact ih a c st i j o
  | call r deliver next ih =>
      intro c st i j o
      simp only [fnGame]
      split
      · rename_i hdec
        have hF :
            F r d.oracle (realCoins (d.samplerCoins i)) st =
            F' r d.oracle (realCoins (d.samplerCoins i)) st :=
          hagree c r (of_decide_eq_true hdec) d.oracle (realCoins (d.samplerCoins i)) st
        rw [hF]
        congr 1
        congr 1
        congr 1
        exact ih (if deliver then some (F' r d.oracle (realCoins (d.samplerCoins i)) st).1 else none)
          c (F' r d.oracle (realCoins (d.samplerCoins i)) st).2 (i + 1) j o
      · congr 1
        congr 1
        congr 1
        exact ih (if deliver then some none else none) c st (i + 1) j o
  | prove x w next ih =>
      intro c st i j o
      simp only [fnGame]
      congr 1
      funext rep
      congr 1
      exact ih rep c st i j (o + 1)
  | submit code next ih =>
      intro c st i j o
      simp only [fnGame]
      congr 1
      funext sub
      congr 1
      exact ih (verdict d.oracle sub) c st i (j + 1) o
  | advance proposed next ih =>
      intro c st i j o
      simp only [fnGame]
      congr 1
      exact ih (contextStep c proposed) st i j o

/-- Congruence for `fnLog`: if `F` and `F'` agree on every allowed request, oracle,
coins, and store, then the logs are equal. -/
theorem fnGame_congr
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F F' : Request → (Q → A) → Coins → Store → Reply Publication × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own : Nat → Ctx → Public → W → Program Q A (Reply Publication))
    (initial : Store) (c : Ctx)
    (C : OwnCampaign Public W Request Publication Sub Q A Ctx)
    (d : Draw Secrets Q A Seed)
    (hagree : ∀ c' r, allowed c' r → ∀ H pc st, F r H pc st = F' r H pc st) :
    fnLog publicOf allowed allowedDec realCoins F contextStep pubOf verdict own initial c C d =
    fnLog publicOf allowed allowedDec realCoins F' contextStep pubOf verdict own initial c C d :=
  congrArg (fun t => (t.run d.oracle).2)
    (fnGame_congr_trace publicOf allowed allowedDec realCoins F F' contextStep pubOf verdict own
      d hagree C c initial 0 0 0)

end Defs

/-- Specialization of `fnGame_congr` to `WireI`, `NonceStore`, and `IdxHonestFn`. -/
theorem fnGameIdx_congr
    {Secrets W Sub Ctx Seed : Type}
    (publicOf : Secrets → Ctx → ManySpend.Request → AspisRR.Public)
    (allowed : Ctx → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → PTOP.AspisPrivacyCertificate50P.PC50)
    (F F' : IdxHonestFn)
    (contextStep : Ctx → Ctx → Ctx)
    (pubOf : Sub → WireI)
    (verdict : (Bytes → State) → Sub → Bool)
    (own : Nat → Ctx → AspisRR.Public → W →
      Program Bytes State (Reply WireI))
    (initial : NonceStore) (c : Ctx)
    (C : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub
      Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hagree : ∀ c' r, allowed c' r → ∀ H pc st, F r H pc st = F' r H pc st) :
    fnLog publicOf allowed allowedDec realCoins F contextStep pubOf verdict own initial c C d =
    fnLog publicOf allowed allowedDec realCoins F' contextStep pubOf verdict own initial c C d :=
  fnGame_congr publicOf allowed allowedDec realCoins F F' contextStep pubOf verdict own
    initial c C d hagree

#check @fnGame
#check @fnLog
#check @FnRedirectContract
#check @IdxRedirectContract
#check @fnGame_congr
#check @fnGameIdx_congr
#print axioms fnGame_congr
#print axioms fnGameIdx_congr

end AspisRRIdxGame
