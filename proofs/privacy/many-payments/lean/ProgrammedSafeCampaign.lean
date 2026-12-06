import HonestCallProgrammedPublicTransport

/-! Propagate public-point patch safety through the actual campaign tree.
All oracle-answer, reply, verification and schedule branches are retained. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R S : Type}

theorem safe_embed (shared : Q → Prop) (T : Trace Public Request Publication Q A Ctx R) :
    SafePatches shared (embed T) := by
  induction T with
  | done r => trivial
  | read o q next ih => exact ih
  | mark e next ih => exact ih

theorem safe_bind (shared : Q → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (ht : SafePatches shared T) (hf : ∀ r, SafePatches shared (f r)) :
    SafePatches shared (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih => exact fun a => ih a (ht a)
  | mark e next ih => exact ih ht
  | program i p next ih => exact ⟨ht.1,ih ht.2⟩

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (shared : Q → Prop)
variable (simSafe : ∀ i c r x ss sc cc, SafePatches shared (simPhaseCall RP i c r x ss sc cc))

include simSafe

theorem safe_checked (world : World) (d : Draw Secrets Q A Seed) (i : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    SafePatches shared (pcheckedCall RP world d i c r st ss) := by
  cases world with
  | real => exact safe_embed _ _
  | simulated =>
    unfold pcheckedCall
    dsimp only [SafePatches]
    split
    · exact safe_bind _ _ _ (simSafe _ _ _ _ _ _ _) (fun _ => trivial)
    · trivial

theorem safe_campaign (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, SafePatches shared (pscheduled RP E mode d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih => intros; exact fun a => ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intros
    apply safe_bind
    · exact safe_checked RP shared simSafe _ _ _ _ _ _ _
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
theorem campaign_shared_answers (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    Unpatched shared (pscheduledExecution RP E mode c C d).final ∧
    ∀ o q a, Entry.read o q a ∈ entries (pscheduledExecution RP E mode c C d).journal →
      shared q → a = d.oracle q := by
  apply shared_answers
  · exact safe_campaign RP shared simSafe E mode d C _ _ _ _ _ _
  · exact empty_unpatched _

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.safe_embed
#print axioms HonestCall.RevPublic.safe_bind
#print axioms HonestCall.RevPublic.safe_checked
#print axioms HonestCall.RevPublic.safe_campaign
#print axioms HonestCall.RevPublic.campaign_shared_answers
