import privd1.Condition
import d1route.Transfer
import d1sound.Audit

noncomputable section
namespace V2Model.PrivD1
open D1Route Redirect3 FG V2.Redirect2 V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

abbrev D (n r : ℕ) := pin3PrivacyBound n r 0 0

variable {h n r k : ℕ} {I V : Type} (g : Game d1 I V h n r k)
  (W : D1Route.Wallet g) (μ : PMF (Keys h))

local notation "G" => good g W
local notation "δ" => sentinelAbortMass μ G

/-- Charge zero for a common refusal and one for a differing reply.
Both comparisons use the same key vector and recorded dialogue. -/
theorem unconditional :
    Close (run g W μ) (matched g W μ) ((1 - δ) * D n r) ∧
    Close (run g W μ) (alwaysRun g μ) ((1 - δ) * D n r + δ) := by
  let actual (x : Keys h) : PMF (Keys h × Outcome I V) :=
    if hx : G x then (dist g W x hx).map fun out => (x, Outcome.run out)
    else PMF.pure (x, Outcome.sentinelAbort)
  let sim (x : Keys h) := (Pin.simulated g x).map fun out => (x, Outcome.run out)
  have point (x : Keys h) (hx : G x) : Close (actual x) (sim x) (D n r) := by
    unfold actual
    rw [dite_eq_left hx, D, Live.pin3PrivacyBound_eq]
    exact V2.SimSound3.Close.map (perKey g W x hx) (fun out => (x, Outcome.run out))
  constructor
  · have bound := mixture μ actual (fun x => if G x then sim x
        else PMF.pure (x, Outcome.sentinelAbort)) (fun x => if G x then D n r else 0)
        (fun x => by
          by_cases hx : G x
          · simpa only [ite_eq_left hx] using point x hx
          · simp only [actual, dite_eq_right hx, ite_eq_right hx]
            exact Close.same _)
    rw [splitCost, mul_zero, add_zero] at bound
    simpa only [D1Route.matched,guarded,dite_eq_ite,sim] using bound
  · have bound := mixture μ actual sim (fun x => if G x then D n r else 1)
        (fun x => by
          split
          · exact point x (by assumption)
          · exact Close.one _ _)
    rw [splitCost, mul_one] at bound
    exact bound

/-- A test which accepts only refusal distinguishes the always-running
simulator with advantage exactly δ, even if the proof transcript is perfect. -/
theorem refusalTest :
    V2.Campaign.mass (run g W μ) isAbort = δ ∧
    V2.Campaign.mass (matched g W μ) isAbort = δ ∧
    V2.Campaign.mass (alwaysRun g μ) isAbort = 0 := by
  refine ⟨abortMass _ _ _, abortMass _ _ _, ?_⟩
  unfold alwaysRun V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have no (x : Keys h) (v : Live.CampaignOut I V) :
      decide (isAbort (x, Outcome.run v)) = false := decide_eq_false id
  simp [PMF.map_comp, Function.comp_def, no]

theorem unavoidable {b : ℝ} (c : Close (run g W μ) (alwaysRun g μ) b) : δ ≤ b := by
  obtain ⟨real,_,sim⟩ := refusalTest g W μ
  have e : |V2.Campaign.mass (run g W μ) isAbort -
      V2.Campaign.mass (alwaysRun g μ) isAbort| ≤ b :=
    c (fun z => PMF.pure (decide (isAbort z)))
  rwa [real, sim, sub_zero, abs_of_nonneg (sentinelAbortMass_nonneg _ _)] at e

/-- Successful campaigns have their original relative probabilities. -/
theorem conditional (ok : δ < 1) :
    let ν := posterior μ G ok
    V2.Campaign.mass (run g W ν) isAbort = 0 ∧
    V2.Campaign.mass (matched g W ν) isAbort = 0 ∧
    Close (run g W ν) (matched g W ν) (D n r) ∧
    Close (run g W ν) (alwaysRun g ν) (D n r) := by
  intro ν
  have zero : sentinelAbortMass ν G = 0 := by
    rw [refusalSum]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : G x
    · exact ite_eq_left hx
    · rw [ite_eq_right hx, show ν x = 0 from PMF.filter_apply_eq_zero_of_notMem _ hx,
        ENNReal.toReal_zero]
  obtain ⟨a,b⟩ := unconditional g W ν
  obtain ⟨u,v,_⟩ := refusalTest g W ν
  rw [zero,sub_zero,one_mul] at a
  rw [zero,sub_zero,one_mul,add_zero] at b
  exact ⟨u.trans zero,v.trans zero,a,b⟩

theorem ceiling (hn : n ≤ 2^20) (hr : r ≤ 2^96) :
    D n r ≤ D (2^20) (2^96) ∧
    620900 / 10^45 < D (2^20) (2^96) ∧
    D (2^20) (2^96) < 620901 / 10^45 ∧ D (2^20) (2^96) < 1 / (2:ℝ)^130 := by
  refine ⟨?_, privacyD1_96⟩
  rw [D,D,Live.pin3PrivacyBound_eq,Live.pin3PrivacyBound_eq]
  exact Joint.campaignBound_mono hn hr le_rfl le_rfl

theorem passOfMeter {Q : ℕ} (a : Meter g W μ Q) : δ < 1 := by
  obtain ⟨x,hx⟩ := a.usable
  refine (usable_iff _ _).mpr ⟨x,hx,?_⟩
  rw [show μ = _ from a.keys]
  exact V2.ZK.mem_support_uniformOfFintype x

#print axioms unconditional
#print axioms refusalTest
#print axioms unavoidable
#print axioms conditional
#print axioms ceiling
#print axioms passOfMeter
end V2Model.PrivD1
