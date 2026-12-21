import d1sound.Links
import front.Bounds
import front.Lower

noncomputable section
namespace V2Model.D1Route.Concrete
open V2Model.D1Route.Campaign
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Funds.BoundedCollision V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Sound.IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "N" => (2 ^ 20 : ℕ)
local notation "Offers" => (2 ^ 40 : ℕ)
local notation "Q" => (2 ^ 96 : ℕ)
variable {I V S O : Type} {r : ℕ} (g : Game d1 I V N N r Offers)
    (W : Wallet g) (p : Pin.Pool g) (law : PMF (Keys N))
    (report : Frame N Offers → Claim)
    [Fintype I] (s : Source N I)
local notation "μ" => Live.simTapeJoint law N r

theorem normalised96 {x : ℝ} (pos : 0 ≤ x) (cap : x ≤ (659000050 : ℝ)/10^9/2^37) :
    (x / (2:ℝ)^96)^5 < 1 / (2:ℝ)^668 := by
  apply (pow_le_pow_left₀ (div_nonneg pos (by positivity))
    (div_le_div_of_nonneg_right cap (by positivity)) 5).trans_lt
  rw [show 668 = 133*5 + 3 by decide, pow_add, pow_mul,
    show (659000050 : ℝ)/10^9/2^37/2^96 = (659000050/10^9)/2^133 by norm_num, div_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc, mul_right_comm]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- Every successful campaign admits one tape for all D1 witnesses.
The cost and log assertions hold on all tapes, including failed runs. -/
theorem campaign96 [Fintype S] {curve : ℕ → ℚ}
    (reg : Registry g W p) (a : Meter g W law Q)
    (ok : Agree g W s) (size : Sizes g W p Q (8*N) (3*N) N (14*N))
    (salts : CR (runs g W p s law saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (runs g W p s law nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (runs g W p s law bindStep) Opening.collide 6 (inRange curve))
    (reuse : CR (runs g W p s law settlementStep) Opening.collide 6 (inRange curve))
    (claims : CR (runs g W p s law (claimStep report)) NullifierHashCR_24 4 (inRange crBound))
    (ideal : Model μ (candidates g W) S O N (Q+auxiliary))
    (cap : (curve (Q+auxiliary+6) : ℝ) ≤ (1 : ℝ)/2^63) :
    let risk := mass (run g W law) (event (failure g W p report))
    r ≤ Q ∧ risk < (659000050 : ℝ)/10^9/2^37 ∧
    (risk / (2:ℝ)^96)^5 < 1 / (2:ℝ)^668 ∧
    (∀ z : Redirect3.Sample N N r,
      let b := plan g z.1
      let sim := Live.sim b.family b.client z.2
      (V2.Campaign.Pin3.runBatch sim.tr_pure_final (b.submit (Live.seen b.family b.client z.2))).cost.total ≤
        468396896893198269258311244185600 ∧
      ∀ (α : Type) (f : Step N Offers α),
        let tr := (actual g W p s f z).2.caller.filterMap Work.requestOf
        tr = sim.tr_ask ∧ tr.length = r ∧ TraceEmbed sim.P_tx tr sim.tr_pure_mid ∧
          sim.tr_pure_final.drop (r + 1124*N - sim.tr_pure_mid.length) = sim.tr_pure_mid) ∧
    (∀ x v, ¬ failure g W p report x v → ∃ sw, (recovery g W).ok x sw ∧
      view g (recovery g W) (x,sw) = v ∧ ¬ spentTwice (ledger g W p (x,sw)) ∧
      ∀ i, let offer := (plan g x).submit v i
           g.accept v.1 offer → ∃ y, witness g W x sw i = some y ∧
             D1AirRelation offer.pay.toStatement v2Geometry y ∧
             Valid (Payment.Pin3.relation offer.pay.toStatement v2Geometry) y) := by
  intro risk
  have all := jointCampaign g W p reg law report s a ok size salts serials binding
    reuse claims counts.2.2.2.2.2.2.2.2 ideal
  have prob : risk < (659000050 : ℝ)/10^9/2^37 :=
    all.2.2.2.2.2.trans_lt (joint96 curve cap)
  refine ⟨all.1,prob,normalised96 ENNReal.toReal_nonneg prob.le,?_,?_⟩
  · intro z b sim
    exact ⟨(all.2.1 z).2.trans_eq counts.2.2.2.2.2.2.2.1,
      fun _ f => shared g W p s ok f z⟩
  · intro x v safe
    obtain ⟨sw,_,rfl,ok,_,_,_,_,once,_⟩ :=
      Classical.byContradiction (fun no => safe (.inr (.inr no)))
    refine ⟨sw,ok,rfl,once,?_⟩
    intro i offer acc
    obtain ⟨y,got,air⟩ := valid g W x sw i ok acc
    exact ⟨y,got,air,Payment.Pin3.validD1_iff.mpr air⟩

#print axioms campaign96
#print axioms normalised96
end V2Model.D1Route.Concrete
