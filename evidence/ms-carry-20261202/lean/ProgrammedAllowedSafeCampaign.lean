import ProgrammedSafeCampaign
/-! Patch safety is required only in the allowed branch at the provider's
actual publicOf request. Malformed requests never run simulator phases. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R S : Type}
variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (shared : Q → Prop)
variable (simSafe : ∀ family i c r ss sc cc, RP.base.allowed c r →
  SafePatches shared (simPhaseCall RP i c r (RP.base.publicOf family c r) ss sc cc))

/-- The interpreter uses the provider's own decidability instance. -/
theorem allowed_of_check (c : Ctx) (r : Request)
    (h : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) :
    RP.base.allowed c r :=
  @of_decide_eq_true (RP.base.allowed c r) (RP.base.allowedDecidable c r) h

include simSafe

theorem safe_allowed_checked (world : World) (d : Draw Secrets Q A Seed) (i : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    SafePatches shared (pcheckedCall RP world d i c r st ss) := by
  cases world with
  | real => exact safe_embed _ _
  | simulated =>
    unfold pcheckedCall
    dsimp only [SafePatches]
    split
    · rename_i allowed
      exact safe_bind _ _ _ (simSafe d.family i c r ss (d.simSamplerCoins i) (d.simCodeCoins i)
        (allowed_of_check RP c r allowed)) (fun _ => trivial)
    · trivial

theorem safe_allowed_campaign (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, SafePatches shared (pscheduled RP E mode d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih => intros; exact fun a => ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intros
    apply safe_bind
    · exact safe_allowed_checked RP shared simSafe _ _ _ _ _ _ _
    · intro z; exact ih _ _ _ _ _ _ _
  | prove x w next ih =>
    intros
    apply safe_bind
    · exact safe_embed _ _
    · intro z; exact ih _ _ _ _ _ _ _
  | submit code next ih =>
    intros
    apply safe_bind
    · exact safe_embed _ _
    · intro z
      apply safe_bind
      · exact safe_embed _ _
      · intro v; exact ih _ _ _ _ _ _ _
  | advance proposed next ih => intros; exact ih _ _ _ _ _ _

variable [DecidableEq Q]
/-- In every hybrid, every public read from every origin has the base answer.
No probability or no-collision premise appears in this transport. -/
theorem allowed_campaign_shared_answers (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    Unpatched shared (pscheduledExecution RP E mode c C d).final ∧
    ∀ o q a, Entry.read o q a ∈ entries (pscheduledExecution RP E mode c C d).journal →
      shared q → a = d.oracle q := by
  apply shared_answers
  · exact safe_allowed_campaign RP shared simSafe E mode d C _ _ _ _ _ _
  · exact empty_unpatched _

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.safe_allowed_checked
#print axioms HonestCall.RevPublic.safe_allowed_campaign
#print axioms HonestCall.RevPublic.allowed_campaign_shared_answers
