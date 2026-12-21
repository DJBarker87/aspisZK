import d1campaign.Settlement

noncomputable section
namespace V2Model.D1Route.Campaign
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Cost2 V2.Cost2.Security V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.Sound.Geom
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k Q D T m : ℕ} (g : Game d1 I V h n r k)
    (W : Wallet g) (p : Pin.Pool g) (reg : Registry g W p)
    (law : PMF (Keys h)) (report : Frame h k → Claim)
    (front : Redirect3.Sample h n r → Front h k)

local notation "R" => recovery g W
local notation "H" => history g W p reg
local notation "E" => spends g W
local notation "μ" => Live.simTapeJoint law n r
local notation "u" => auxCeiling n h k D T

/-- Charge even malformed offers and tapes on which recovery fails. -/
theorem extraction (a : Meter g W law Q) (z : Redirect3.Sample h n r) :
    let b := plan g z.1
    let tr := (Live.sim b.family b.client z.2).tr_pure_final
    tr.length = r + 1124*n ∧
    (V2.Campaign.Pin3.runBatch tr (b.submit (Live.seen b.family b.client z.2))).cost.total ≤
      5912 * (Q + 1124*n) + 99014419355*k := by
  intro b tr
  have len : tr.length = r + 1124*n :=
    (execSim_invariants v2EquivF_comp b.family b.client z.2.1 z.2.2).final_len
  have := reads g W law a
  exact ⟨len, (V2.Campaign.Pin3.runCost _ _).trans (by rw [len]; omega)⟩

/-- Every conclusion about the ledger uses the same recovery tape. -/
def failure (x : Keys h) (v : View I) :=
  unsound g W x v ∨ win g x v ∨
    ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
      let z := (x,sw)
      let L := ledger g W p z
      view g R z = v ∧ (R).ok x sw ∧ LedgerValid (profile d1) L ∧
      NoEmptyCommitment modelPoseidon24Ops L ∧ ¬ repeated L ∧ intact g W p z ∧
      ¬ spentTwice L ∧ ¬ (report (frame g W p z)).hit L

theorem authorisedInputs (z : Redirect3.Sample h n r) (ok : (R).ok z.1 z.2)
    (safe : ¬ win g z.1 (view g R z)) (clean : ¬ theft g R H E z) :
    intact g W p z := by
  intro i a e acc c hc j own same
  obtain ⟨b,hb,orig,key,salt⟩ := (reg z ok).complete c hc j own
  by_contra denied
  have unauth : ¬ authorised g z.1 (view g R z) b a := by
    rintro ⟨l,hl,eq,bytes⟩
    exact denied ⟨l,hl,eq.trans orig,bytes⟩
  rcases same with cm | nfEq
  · have own' : c.owner = owner (z.1 b.key) := by rw [key]; exact own
    exact clean ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
  · exact safe ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩

def losses (z : Redirect3.Sample h n r) :=
  guardedGames g W p reg z ∨
  (success (active g W (findOpening g R H E)) Opening.collide z ∨
   success (output front settlementStep) Opening.collide z) ∨
  success (output front (claimStep report)) NullifierHashCR_24 z

theorem reduce (data : ∀ z, (start (front z)).data = frame g W p z)
    (z : Redirect3.Sample h n r) (ok : (R).ok z.1 z.2)
    (bad : failure g W p report z.1 (view g R z)) :
    losses g W p reg report front z := by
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
    simp only [success,output,finish,data,settlementCount,on,↓reduceIte]
    exact settlementHit validL twice
  by_cases claimed : (report (frame g W p z)).hit (ledger g W p z)
  · right; right
    simp only [success,output,finish,data,claimCount,on,↓reduceIte]
    exact ⟨_,rfl,claimHit dup claimed⟩
  exact False.elim (((bad.resolve_left (explained g W z.1 z.2 ok)).resolve_left red)
    ⟨z.2,ok.2.1,rfl,ok,validL,Pin.d1_no_empty _ validL,dup,
      authorisedInputs g W p reg z ok red stolen,twice,claimed⟩)

def jointBound (n Q u' : ℕ) (K : ℝ) (B : ℕ → ℚ) :=
  min 1 (Work.error n Q + K + 2 * (crBound (Q+u'+4) : ℝ) +
    (saltCRBound (Q+u'+6) : ℝ) + 2 * (B (Q+u'+6) : ℝ))

include reg in
/-- Two distinct nullifier reductions and two distinct opening reductions.
Apply the simulation inequality once, before taking the union. -/
theorem campaign {S O : Type} [Fintype S] [NeZero h] {curve : ℕ → ℚ}
    (a : Meter g W law Q)
    (data : ∀ z, (start (front z)).data = frame g W p z)
    (size : ∀ z, Limits n Q D T (start (front z)))
    (slots : ∀ z, (start (front z)).data.ledger.spends.length ≤ k + T)
    (salts : CR (operational μ front saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (operational μ front nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (operational μ front bindStep) Opening.collide 6 (inRange curve))
    (reuse : CR (operational μ front settlementStep) Opening.collide 6 (inRange curve))
    (claims : CR (operational μ front (claimStep report)) NullifierHashCR_24 4 (inRange crBound))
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
  have prev := meteredAdaptive g W p law reg a front data size salts serials binding range ideal
  refine ⟨reads g W law a,extraction g W law a,prev.1,prev.2.1,prev.2.2.2.2.1,?_⟩
  let w := checks g W p reg law front data size salts serials binding range
  have gamesCost := costs g W p reg law w _ (estimate _ _ ideal)
  have bindCost := budget w.secure w.bindingCalls
  have reuseCost := budget reuse (settlementReceipt μ front size slots)
  have claimCost := budget claims (claimReceipt μ front size report)
  have range4 : Q + u + 4 < 2^128 := lt_trans (by omega) range
  simp only [inRange,range,range4,↓reduceIte] at bindCost reuseCost claimCost
  refine le_min (yes_le_one _) ((D1Route.transfer g W law a _ _
    (reduce g W p reg report front data)).trans ?_)
  have sep := splitMass μ (losses g W p reg report front) _ _
    (fun _ m => m)
  have total := sep.trans (add_le_add gamesCost
    ((splitMass μ _ _ _ (fun _ m => m)).trans (add_le_add
      ((splitMass μ _ _ _ (fun _ m => m)).trans (add_le_add bindCost reuseCost)) claimCost)))
  exact (add_le_add le_rfl total).trans_eq (by ring)

#print axioms extraction
#print axioms authorisedInputs
#print axioms reduce
#print axioms campaign
end V2Model.D1Route.Campaign
