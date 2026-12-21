import d1sound.Links
import d1campaign.Bounds
import d1campaign.Shared

noncomputable section
namespace V2Model.D1Route.Campaign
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
    (front : Redirect3.Sample N N r → Front N Offers)
local notation "μ" => Live.simTapeJoint law N r

/-- Every successful campaign admits one tape for all D1 witnesses.
The cost and log assertions hold on all tapes, including failed runs. -/
theorem campaign96 [Fintype S] {curve : ℕ → ℚ}
    (reg : Registry g W p) (a : Meter g W law Q)
    (data : ∀ z, (start (front z)).data = frame g W p z)
    (log : shared g front)
    (size : ∀ z, Limits N Q (8*N) (3*N) (start (front z)))
    (slots : ∀ z, (start (front z)).data.ledger.spends.length ≤ Offers + 3*N)
    (salts : CR (operational μ front saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (operational μ front nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (operational μ front bindStep) Opening.collide 6 (inRange curve))
    (reuse : CR (operational μ front settlementStep) Opening.collide 6 (inRange curve))
    (claims : CR (operational μ front (claimStep report)) NullifierHashCR_24 4 (inRange crBound))
    (ideal : Model μ (candidates g W) S O N (Q+allowance))
    (cap : (curve (Q+allowance+6) : ℝ) ≤ (1 : ℝ)/2^115) :
    let risk := mass (run g W law) (event (failure g W p report))
    r ≤ Q ∧ risk < (659000014 : ℝ)/10^9/2^37 ∧
    (risk / (2:ℝ)^96)^5 < 1 / (2:ℝ)^668 ∧
    (∀ z : Redirect3.Sample N N r,
      let b := plan g z.1
      let sim := Live.sim b.family b.client z.2
      (V2.Campaign.Pin3.runBatch sim.tr_pure_final (b.submit (Live.seen b.family b.client z.2))).cost.total ≤
        468396896893198269258311244185600 ∧
      ∀ (α : Type) (f : Step N Offers α),
        let tr := (finish f (start (front z))).2.caller.filterMap Work.requestOf
        tr = sim.tr_ask ∧ tr.length = r ∧ TraceEmbed sim.P_tx tr sim.tr_pure_mid ∧
          sim.tr_pure_final.drop (r + 1124*N - sim.tr_pure_mid.length) = sim.tr_pure_mid) ∧
    (∀ x v, ¬ failure g W p report x v → ∃ sw, (recovery g W).ok x sw ∧
      view g (recovery g W) (x,sw) = v ∧ ¬ spentTwice (ledger g W p (x,sw)) ∧
      ∀ i, let offer := (plan g x).submit v i
           g.accept v.1 offer → ∃ y, witness g W x sw i = some y ∧
             D1AirRelation offer.pay.toStatement v2Geometry y ∧
             Valid (Payment.Pin3.relation offer.pay.toStatement v2Geometry) y) := by
  intro risk
  have all := campaign g W p reg law report front a data size slots salts serials binding
    reuse claims counts.2.2.2.2.2.2.2 ideal
  have prob : risk < (659000014 : ℝ)/10^9/2^37 :=
    all.2.2.2.2.2.trans_lt (joint96 curve cap)
  refine ⟨all.1,prob,normalised96 ENNReal.toReal_nonneg prob.le,?_,?_⟩
  · intro z b sim
    exact ⟨(all.2.1 z).2.trans_eq counts.2.2.2.2.2.2.1,
      fun _ f => sharedReceipt g front log z f⟩
  · intro x v safe
    obtain ⟨sw,_,rfl,ok,_,_,_,_,once,_⟩ :=
      Classical.byContradiction (fun no => safe (.inr (.inr no)))
    refine ⟨sw,ok,rfl,once,?_⟩
    intro i offer acc
    obtain ⟨y,got,air⟩ := valid g W x sw i ok acc
    exact ⟨y,got,air,Payment.Pin3.validD1_iff.mpr air⟩

#print axioms campaign96
#print axioms V2.Sound.submission_bound
#print axioms V2.Sound.IOP.Payment.Pin3.validD1_iff
#print axioms V2Model.Bridge.derivedSalts
#print axioms V2.Campaign.Pin3.recoverBatch
#print axioms V2Model.D1Route.RunsMeter.meteredAdaptive
end V2Model.D1Route.Campaign
