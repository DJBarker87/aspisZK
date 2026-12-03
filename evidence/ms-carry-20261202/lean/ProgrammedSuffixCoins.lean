import ProgrammedCutObserver

/-! The all-simulated continuation from ordinal m uses only simulator seeds at
ordinals >= m, the own-prover seeds and the family label: never the oracle,
the real seeds, or any seed below m. Hence the retained after program of a cut
at ordinal k is the same for every draw that agrees on those coordinates. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CutObserver
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.CampaignSplice
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable [Fintype A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem simSuffix_congr (d d' : Draw Secrets Q A Seed) (m : Nat)
    (hsc : ∀ i, m ≤ i → d'.simSamplerCoins i = d.simSamplerCoins i)
    (hcc : ∀ i, m ≤ i → d'.simCodeCoins i = d.simCodeCoins i)
    (hown : ∀ o, d'.ownCoins o = d.ownCoins o) (hfam : d'.family = d.family)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, m ≤ i →
      pscheduled RP E (fun _ => .simulated) d' C c st ss i j o =
        pscheduled RP E (fun _ => .simulated) d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro c st ss i j o hi
    simp only [pscheduled]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ hi
  | call r deliver next ih =>
    intro c st ss i j o hi
    simp only [pscheduled, pcheckedCall, hsc i hi, hcc i hi, hfam]
    congr 1
    funext z
    congr 1
    exact ih _ _ _ _ _ _ _ (Nat.le_succ_of_le hi)
  | prove x w next ih =>
    intro c st ss i j o hi
    simp only [pscheduled, hown]
    congr 1
    funext z
    congr 1
    exact ih _ _ _ _ _ _ _ hi
  | submit code next ih =>
    intro c st ss i j o hi
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    funext v
    congr 1
    exact ih _ _ _ _ _ _ _ hi
  | advance proposed next ih =>
    intro c st ss i j o hi
    simp only [pscheduled]
    congr 1
    exact ih _ _ _ _ _ _ hi

/-- The retained after program at a cut of ordinal k only sees ordinals > k. -/
theorem after_draw_congr (d d' : Draw Secrets Q A Seed) (k : Nat)
    (hsc : ∀ i, k < i → d'.simSamplerCoins i = d.simSamplerCoins i)
    (hcc : ∀ i, k < i → d'.simCodeCoins i = d.simCodeCoins i)
    (hown : ∀ o, d'.ownCoins o = d.ownCoins o) (hfam : d'.family = d.family)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) (obs : Pi)
    (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (c : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (reached : front.result = .selected c r deliver next st ss k j o) :
    after RP E d' replyOf test obs front = after RP E d replyOf test obs front := by
  simp only [after, reached]
  rw [simSuffix_congr RP E d d' (k+1) (fun i hi => hsc i hi) (fun i hi => hcc i hi) hown hfam _ _ _ _ _ _ _
    (Nat.le_refl _)]

end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.simSuffix_congr
#print axioms ManySpend.CutObserver.after_draw_congr
