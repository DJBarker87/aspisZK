import CampTraceBudget
import HonestCallProgrammedComposition

/-! Endpoint budgets from campaign syntax, for every provider, environment,
draw, law and mode schedule. Own proving is absent from this syntactic class.
Verifier programs and both provider programs remain unrestricted. -/
set_option autoImplicit false
namespace ManySpend.Camp
open HonestCall HonestCall.Rev2 ManySpend.CampaignBound
variable {Public Witness Request Publication Q A Ctx Secrets Store SimStore Seed Sample SimSample : Type}

inductive Metric where | work | submissions | calls | proves
  deriving DecidableEq

def unitCost (m target : Metric) : Nat := if m = target then 1 else 0
def rc (m : Metric) : Origin → Nat
  | .requester | .ownProver _ => unitCost m .work
  | _ => 0
def ec (m : Metric) : Event Public Request Publication Ctx → Nat
  | .request _ _ _ => unitCost m .calls
  | .submitted _ _ _ => unitCost m .submissions
  | .ownReply _ _ => unitCost m .proves
  | _ => 0
def limit (m : Metric) (q k n : Nat) : Nat :=
  match m with | .work => q | .submissions => k | .calls => n | .proves => 0

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem checked_fuel (m : Metric) (world : World) (d : Draw Secrets Q A Seed)
    (i : Nat) (x : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    Fuel (rc m) (ec m) (pcheckedCall RP world d i x r st ss) (unitCost m .calls) := by
  cases world with
  | real =>
    unfold pcheckedCall checkedCall
    dsimp only
    refine ⟨le_rfl, ?_⟩
    change Fuel (rc m) (ec m) _ (unitCost m .calls - unitCost m .calls)
    rw [Nat.sub_self]
    split
    · refine ⟨le_rfl, ?_⟩
      simp only [Nat.sub_zero, embed_bind, phaseCall, embed, Fuel, ec]
      refine fuel_bind _ _ _ _ 0 0 0 ?_ (fun _ => trivial) rfl
      refine ⟨le_rfl, ?_⟩
      refine fuel_bind _ _ _ _ 0 0 0 ?_ ?_ rfl
      · exact fuel_plift_zero _ _ _ rfl _
      · intro z
        exact ⟨le_rfl, fuel_plift_zero _ _ _ rfl _⟩
    · exact ⟨le_rfl, trivial⟩
  | simulated =>
    unfold pcheckedCall
    dsimp only
    refine ⟨le_rfl, ?_⟩
    change Fuel (rc m) (ec m) _ (unitCost m .calls - unitCost m .calls)
    rw [Nat.sub_self]
    split
    · refine ⟨le_rfl, ?_⟩
      refine fuel_bind _ _ _ _ 0 0 0 ?_ (fun _ => trivial) rfl
      unfold simPhaseCall
      refine ⟨le_rfl, ?_⟩
      refine fuel_bind _ _ _ _ 0 0 0 (fuel_plift_zero _ _ _ rfl _) ?_ rfl
      intro z
      refine ⟨le_rfl, ?_⟩
      exact fuel_bind _ _ _ _ 0 0 0 (fuel_plift_zero _ _ _ rfl _) (fun _ => trivial) rfl
    · exact ⟨le_rfl, trivial⟩

/-- All-answer-path class: preparation queries are inlined; no own prover calls. -/
def Class (C : Campaign Public Witness Request Publication Q A Ctx) (q k n : Nat) : Prop :=
  Inlined C ∧ CBounded C q k n 0

theorem campaign_fuel (m : Metric) (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ q k n, Class C q k n → ∀ x st ss i j o,
      Fuel (rc m) (ec m) (pscheduled RP E mode d C x st ss i j o) (limit m q k n) := by
  induction C with
  | stop b => intros; trivial
  | ask addr next ih =>
    intro q k n h x st ss i j o
    obtain ⟨hI, hq, hn⟩ := h
    change unitCost m .work ≤ limit m q k n ∧ _
    refine ⟨by cases m <;> simp [unitCost, limit] <;> omega, ?_⟩
    intro a
    have t := ih a (q-1) k n ⟨hI a, hn a⟩ x
      (RP.base.observeRead addr a st) (RP.base.simObserveRead addr a ss) i j o
    have eq : limit m (q-1) k n = limit m q k n - unitCost m .work := by
      cases m <;> simp [limit, unitCost]
    simpa only [eq, rc] using t
  | call req del next ih =>
    intro q k n h x st ss i j o
    obtain ⟨hI, hc, hn⟩ := h
    simp only [pscheduled]
    refine fuel_bind _ _ _ _ (unitCost m .calls) (limit m q k (n-1)) (limit m q k n)
      (checked_fuel RP m _ _ _ _ _ _ _) ?_ ?_
    · intro z
      refine ⟨Nat.zero_le _, ?_⟩
      simpa only [ec, Nat.sub_zero] using
        (ih _ q k (n-1) ⟨hI _, hn _⟩ x z.2.1 z.2.2 (i+1) j o)
    · cases m <;> simp [unitCost, limit] <;> omega
  | prove pub w next ih =>
    intro q k n h x st ss i j o
    have : 1 ≤ (0 : Nat) := h.2.1
    omega
  | submit code next ih =>
    intro q k n h x st ss i j o
    obtain ⟨⟨⟨pub, rfl⟩, hI⟩, hk, prep, hp, hread, hn⟩ := h
    simp only [pscheduled, external, embed, PTrace.bind]
    refine fuel_bind _ _ _ _ 0 (limit m q k n) (limit m q k n)
      (fuel_external_zero _ _ RP.base (.verifier j) rfl _ _ _) ?_ (Nat.zero_add _)
    intro z
    refine ⟨?_, ?_⟩
    · change unitCost m .submissions ≤ limit m q k n
      cases m <;> simp [unitCost, limit] <;> omega
    · have t := ih z.1 (q-prep) (k-1) n ⟨hI z.1, hn z.1⟩ x z.2.1 z.2.2 i (j+1) o
      apply fuel_mono _ _ _ _ _ t
      change limit m (q-prep) (k-1) n ≤ limit m q k n - unitCost m .submissions
      cases m <;> simp [limit, unitCost]
  | advance proposed next ih =>
    intro q k n h x st ss i j o
    refine ⟨Nat.zero_le _, ?_⟩
    simpa only [ec, Nat.sub_zero] using
      (ih q k n h (E.contextStep x proposed) st ss i j o)

end ManySpend.Camp
#print axioms ManySpend.Camp.checked_fuel
#print axioms ManySpend.Camp.campaign_fuel
