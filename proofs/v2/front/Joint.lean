import front.Cost

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}

open V2.Cost2.Security V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2Model.D1Route.Campaign
variable {Q D T L P m : ℕ} (g : Game d1 I V h n r k) (W : Wallet g)
    (p : Pin.Pool g) (reg : Registry g W p) (law : PMF (Keys h))
    (report : Frame h k → Claim)
local notation "R" => recovery g W
local notation "H" => history g W p reg
local notation "E" => spends g W
local notation "μ" => Live.simTapeJoint law n r
local notation "u" => ceiling n h k D T L P

/- The event decomposition from d1campaign.Joint, with the search outputs
expressed directly on the model ledger. -/
def loss (z : Redirect3.Sample h n r) :=
  guardedGames g W p reg z ∨
  (success (active g W (findOpening g R H E)) Opening.collide z ∨
   success (result g W p settlementStep) Opening.collide z) ∨
  success (result g W p (claimStep report)) NullifierHashCR_24 z

theorem coverLoss
    (z : Redirect3.Sample h n r) (ok : (R).ok z.1 z.2)
    (bad : failure g W p report z.1 (view g R z)) :
    loss g W p reg report z := by
  have on : (frame g W p z).enabled = true := decide_eq_true ok.1
  have validL := ledgerValid g W p z ok
  by_cases red : win g z.1 (view g R z)
  · exact .inl ⟨ok.1,classify g R H z ok red⟩
  by_cases dup : repeated (ledger g W p z)
  · exact .inl ⟨ok.1,.inr (.inr (FG.extract validL dup))⟩
  by_cases stolen : theft g R H E z
  · have hit := (consumption g R H E z ok stolen).resolve_left red
    right; left; left
    unfold active success
    simp only [ite_eq_left ok.1]
    exact hit
  by_cases twice : spentTwice (ledger g W p z)
  · right; left; right
    simp only [success,result,settlementCount,on,↓reduceIte]
    exact settlementHit validL twice
  by_cases claimed : (report (frame g W p z)).hit (ledger g W p z)
  · right; right
    simp only [success,result,claimCount,on,↓reduceIte]
    exact ⟨_,rfl,claimHit dup claimed⟩
  exact False.elim (((bad.resolve_left (explained g W z.1 z.2 ok)).resolve_left red)
    ⟨z.2,ok.2.1,rfl,ok,validL,Pin.d1_no_empty _ validL,dup,
      authorisedInputs g W p reg z ok red stolen,twice,claimed⟩)


variable [Fintype I] (s : Source h I)
include reg in
theorem jointCampaign {S O : Type} [Fintype S] [NeZero h] {curve : ℕ → ℚ}
    (a : Meter g W law Q) (ok : Agree g W s) (size : Sizes g W p Q D T L P)
    (salts : CR (runs g W p s law saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (runs g W p s law nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (runs g W p s law bindStep) Opening.collide 6 (inRange curve))
    (reuse : CR (runs g W p s law settlementStep) Opening.collide 6 (inRange curve))
    (claims : CR (runs g W p s law (claimStep report)) NullifierHashCR_24 4 (inRange crBound))
    (range : Q + u + 6 < 2 ^ 128)
    (ideal : Model μ (candidates g W) S O m (Q+u)) :
    let K := keyCost (h+5*m) h k (Q+u) 6
    let actual := run g W law
    r ≤ Q ∧
    (∀ z : Redirect3.Sample h n r, let b := plan g z.1
      let tr := (Live.sim b.family b.client z.2).tr_pure_final
      tr.length = r + 1124*n ∧
      (V2.Campaign.Pin3.runBatch tr (b.submit (Live.seen b.family b.client z.2))).cost.total ≤
        5912 * (Q + 1124*n) + 99014419355*k) ∧
    mass actual (event (unsound g W)) ≤ min 1 (Work.error n Q) ∧
    mass actual (event (win g)) ≤ bound n Q u 6 K ∧
    mass actual (event (joint g W p)) ≤ fullBound n Q u 6 K curve ∧
    mass actual (event (failure g W p report)) ≤ jointBound n Q u K curve := by
  let w := checked g W p s law reg ok size salts serials binding range
  have prev := secureD1Adaptive g W p law reg a w ideal
  refine ⟨reads g W law a,extraction g W law a,prev.1,prev.2.1,prev.2.2.2.2.1,?_⟩
  have gamesCost := costs g W p reg law w _ (estimate _ _ ideal)
  have bindCost := budget w.secure w.bindingCalls
  have reuseCost := budget reuse (costed g W p s law ok size settlementStep _ (fun _ => rfl)
    (by intro z; simp only [settlementCount]; have := size.slots z; omega))
  have claimCost := budget claims (costed g W p s law ok size (claimStep report) _ (fun _ => rfl)
    (by intro z; simp only [claimCount]; omega))
  have range4 : Q + u + 4 < 2^128 := lt_trans (by omega) range
  simp only [inRange,range,range4,↓reduceIte] at bindCost reuseCost claimCost
  refine le_min (yes_le_one _) ((D1Route.transfer g W law a _ _
    (coverLoss g W p reg report)).trans ?_)
  have sep := splitMass μ (loss g W p reg report) _ _
    (fun _ m => m)
  have total := sep.trans (add_le_add gamesCost
    ((splitMass μ _ _ _ (fun _ m => m)).trans (add_le_add
      ((splitMass μ _ _ _ (fun _ m => m)).trans (add_le_add bindCost reuseCost)) claimCost)))
  exact (add_le_add le_rfl total).trans_eq (by ring)


#print axioms coverLoss
#print axioms jointCampaign
end V2Model.D1Route.Concrete
