import CampaignBound
import ProgrammedRequestHorizon
import ProgrammedCoalesceTransport

/-! Item D: logHorizon from the campaign bound. A CBounded campaign with call
counter c, started at ordinal i, marks only request ordinals in [i, i+c), on
every schedule, draw and oracle; hence every canonical-execution request
ordinal is below c. -/
set_option autoImplicit false
namespace ManySpend.CampaignBound
open HonestCall HonestCall.Rev2 ManySpend.RequestHorizon

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}

theorem marks_mono (P P' : Nat → Prop) (h : ∀ a, P a → P' a) (T : PTrace Public Request Publication Q A Ctx R) :
    MarksOnly P T → MarksOnly P' T := by
  induction T with
  | done r => intro _; trivial
  | read o q next ih => intro hT a; exact ih a (hT a)
  | mark e next ih =>
    intro hT
    refine ⟨?_, ih hT.2⟩
    have h1 := hT.1
    cases e with
    | request j r x => exact h j h1
    | _ => trivial
  | program i p next ih => intro hT; exact ih hT

theorem ext_marks (P : Nat → Prop)
    (Pv : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (prog : Program Q A R) :
    ∀ st ss, MarksOnly P (embed (external Pv o prog st ss)) := by
  induction prog with
  | done r => intro st ss; trivial
  | ask q next ih => intro st ss a; exact ih a _ _

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem bounded_marks (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, CBounded C r s c p → ∀ x st ss i j o,
      MarksOnly (fun a => i ≤ a ∧ a < i + c) (pscheduled RP E mode d C x st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    exact fun a => ih a _ _ _ _ (hB.2 a) _ _ _ _ _ _
  | call req del next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    simp only [pscheduled]
    apply bind_marks
    · exact checked_marks RP _ _ _ _ _ _ _ _ ⟨Nat.le_refl i, by omega⟩
    · intro z
      exact ⟨True.intro, marks_mono _ _ (fun a ha => ⟨by omega, by omega⟩) _
        (ih _ _ _ _ _ (hB.2 _) _ _ _ _ _ _)⟩
  | prove pub w next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    simp only [pscheduled]
    apply bind_marks
    · exact ext_marks _ _ _ _ _ _
    · intro z
      exact ⟨True.intro, ih _ _ _ _ _ (hB.2 _) _ _ _ _ _ _⟩
  | submit code next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    obtain ⟨hs, k, hk, hq, hn⟩ := hB
    simp only [pscheduled]
    apply bind_marks
    · exact ext_marks _ _ _ _ _ _
    · intro z
      apply bind_marks
      · exact ext_marks _ _ _ _ _ _
      · intro v
        exact ⟨True.intro, ih _ _ _ _ _ (hn _) _ _ _ _ _ _⟩
  | advance y next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    simp only [pscheduled]
    exact ⟨True.intro, ih _ _ _ _ hB _ _ _ _ _ _⟩

/-- logHorizon for a CBounded campaign: every request ordinal of the
canonical execution, under every schedule and draw, is below the call bound. -/
theorem bounded_horizon [DecidableEq Q] [DecidableEq A] (mode : Nat → World) (c0 : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (r s c p : Nat) (hB : CBounded C r s c p) :
    ∀ j r' x, Entry.event (.request j r' x) ∈
      entries (HonestCall.RevPublic.canonicalExecution RP E mode c0 C d).journal → j < c := by
  intro j r' x hm
  rw [HonestCall.RevPublic.canonical_entries] at hm
  have h := run_marks _ _ (bounded_marks RP E mode d C r s c p hB c0 RP.base.initial RP.base.simInitial 0 0 0)
    d.oracle OracleState.empty j r' x hm
  omega

end ManySpend.CampaignBound
#print axioms ManySpend.CampaignBound.bounded_marks
#print axioms ManySpend.CampaignBound.bounded_horizon
