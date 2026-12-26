import Game7

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

namespace V2.Closeout7
open V2.Funds12

open Aeneas Aeneas.Std
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10
open V2.Compose V2.Funds11 V2.Campaign V2Model V2.SimSound3 V2.ZK3
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Cost2 V2.Cost V2.Cost.CostM V2.Cost3

variable {I V : Type} {h m n r L k : ℕ}

def extractWire (build : Public h m → Live.Plan I V n r k)
    (p : Public h m) (sw : Live.Tape n r) : Answers k :=
  let b := build p
  let v := Live.seen b.family b.client sw
  let z := (Live.sim b.family b.client sw).tr_pure_final
  fun i => ((wireRunBatch z (b.submit v)).val i).map V2.Redirect.opening

/-- The batch cost includes the search for the row 27 retry. -/
def steps (build : Public h m → Live.Plan I V n r k)
    (p : Public h m) (sw : Live.Tape n r) : ℕ :=
  let b := build p
  let v := Live.seen b.family b.client sw
  let z := (Live.sim b.family b.client sw).tr_pure_final
  (wireRunBatch z (b.submit v)).cost.total

/-- The simulator records 1124 additional requests per payment. -/
theorem steps_le (build : Public h m → Live.Plan I V n r k)
    (p : Public h m) (sw : Live.Tape n r) :
    steps build p sw ≤ 5912 * (r + 1124 * n) + 99014419355 * k := by
  let b := build p
  have hlen : (Live.sim b.family b.client sw).tr_pure_final.length = r + 1124 * n :=
    (execSim_invariants v2EquivF_comp b.family b.client sw.1 sw.2).final_len
  exact (wireRunBatch_cost_le _ _).trans_eq (by rw [hlen])

/-- Work accounting for the constructive variable-payment wire extractor `extractWire` in `meter`. -/
def accounted (d : Schedule h m) (build : Public h m → Live.Plan I V n r k)
    (meter : Meter h m k (Live.Tape n r)) (U : ℕ) : Prop :=
  meter d (simWorldLaw12 v2EquivF_comp n r) (extractWire build)
    (fun p sw => U + steps build p sw)

theorem accounted_within {d : Schedule h m}
    {build : Public h m → Live.Plan I V n r k}
    {meter : Meter h m k (Live.Tape n r)} {U : ℕ}
    (hpaid : accounted d build meter U) :
    within meter d (simWorldLaw12 v2EquivF_comp n r) (extractWire build)
      (V2.Campaign.work n r k U) := by
  refine ⟨_, hpaid, fun p sw => ?_⟩
  unfold V2.Campaign.work
  rw [add_assoc]
  exact Nat.add_le_add_left (steps_le build p sw) U

theorem view_hits [Nonempty I] (G : Game I V h m n r L k)
    (vf : VerifierRefinesModel5) (alloc : V2.Refine.Rev.VerifierAllocations)
    (x : Keys h) (sw : Live.Tape n r)
    (hnoTx : ¬ TxDigestHit (Live.sim (G.plan x).family (G.plan x).client sw).toSimState)
    (hnotMiss : ¬ Live.missing (G.plan x).family (G.plan x).client sw)
    (hview : viewOfferRedirect G.experiment x (Live.seen (G.plan x).family (G.plan x).client sw)) :
    V2.Redirect2.guessed x (extractWire G.build (publish G.schedule x) sw) ∨
    V2.Redirect2.clash G.schedule x (extractWire G.build (publish G.schedule x) sw) := by
  let b := G.plan x
  let v := Live.seen b.family b.client sw
  let z := (Live.sim b.family b.client sw).tr_pure_final
  obtain ⟨i, hfresh, hser, c, hcommon, hbytes, hvalid, hrecAsk⟩ := hview
  have hrecPure : c.recorded z :=
    recorded_tr_ask_to_tr_pure_final b.family b.client sw hnoTx hfresh hcommon hbytes hrecAsk
  have hclean : Pin3.covered (simUser v2EquivF_comp b.family b.client sw.1) (r + 1124 * n) z := by
    have heq : z = byteRun (simUser v2EquivF_comp b.family b.client sw.1) (r + 1124 * n) [] sw.2 :=
      execSim_tr_pure_eq_byteRun v2EquivF_comp b.family b.client sw.1 sw.2
    rw [heq]
    exact Classical.byContradiction hnotMiss
  have hzlen : z.length = r + 1124 * n :=
    (execSim_invariants v2EquivF_comp b.family b.client sw.1 sw.2).final_len
  have hzcons : ∀ k d₁ d₂, (k, d₁) ∈ z → (k, d₂) ∈ z → d₁ = d₂ := by
    change ∀ k d₁ d₂, (k, d₁) ∈ (Live.sim b.family b.client sw).tr_pure_final →
      (k, d₂) ∈ (Live.sim b.family b.client sw).tr_pure_final → d₁ = d₂
    unfold Live.sim
    rw [execSim_tr_pure_eq_byteRun v2EquivF_comp b.family b.client sw.1 sw.2]
    exact byteRun_consistent _ _ _
  have hmodel : V2.Refine.Iff.ModelAccepted (b.submit v i).pay (b.submit v i).env
      (r + 1124 * n) z (b.submit v i).proof := by
    have hbytes' : V2.Refine.bytes c.proof.val = (b.submit v i).proof := hbytes
    rw [← hbytes']
    exact (vf (b := c.proof) (s := ()) alloc hcommon (hygiene hclean)).mp hrecPure
  obtain ⟨w, hgot1, hair, _⟩ :=
    readWireD1M_of_modelAccepted hclean hzlen hzcons hvalid hmodel
  have hgotk : (wireRunBatch z (b.submit v)).val i = some w := by
    rw [wireRunBatch, bind_val, tabM_val]
    exact hgot1
  have halg : extractWire G.build (publish G.schedule x) sw i = some (V2.Redirect.opening w) := by
    unfold extractWire
    exact congrArg (Option.map V2.Redirect.opening) hgotk
  have hnf : nf (opening w) = nf (V2.Redirect2.input G.schedule x G.target) := by
    have h1 : nf (opening w) = (b.submit v i).pay.nullifier := openedD1 hair.1
    exact h1.trans hser
  by_cases heq : opening w = V2.Redirect2.input G.schedule x G.target
  · refine Or.inl ⟨i, opening w, halg, G.schedule.idx G.target, ?_⟩
    rw [heq, keyPart_input]
  · exact Or.inr ⟨i, opening w, halg, G.target, heq, hnf⟩

/-- The wallet comparison already pays for privacy. Only the differences
between the two simulators and the extraction error remain. -/
def tapeLoss (n r : ℕ) : ℝ :=
  1369 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) +
  V2.Campaign.oracleCost (r + 1124 * n)

private theorem combineStore_empty_start :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

-- Compare the ideal law and the simulator tape.
private theorem tape_view (family : I → PublicPayment) (client : Client I V n r)
    (P : View I → Prop) :
    mass ((Wire.interact12 v2EquivF_comp family (record client [] []) start).map projectView) P ≤
      mass (simWorldLaw12 v2EquivF_comp n r)
        (fun sw => P (Live.seen family client sw) ∧
          ¬ TxDigestHit (Live.sim family client sw).toSimState ∧
          ¬ Live.missing family client sw) +
      tapeLoss n r := by
  let realDist := Wire.interact12 v2EquivF_comp family (record client [] []) start
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact12_coupled v2EquivF_comp family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start] at cp
  let μ := simWorldLaw12 v2EquivF_comp n r
  have eq : coupledInteract12 v2EquivF_comp family client [] start [] [] [] =
      μ.map (fun sw => (Live.sim family client sw).toSimState) := by
    rw [coupledInteract12_eq_simTape_exec]
    unfold μ simWorldLaw12
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have h1 : mass (realDist.map projectView) P ≤
      mass μ (fun sw => P (Live.seen family client sw)) +
      (1124 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
    have h := cp (PMF.pure ∘ fun v => decide (P v))
    rw [eq, PMF.map_comp] at h
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    change |mass (realDist.map projectView) P -
      mass (μ.map ((fun st => (st.tr_ask, st.qs)) ∘ fun sw => (Live.sim family client sw).toSimState)) P| ≤ _ at h
    unfold V2.Campaign.mass at h
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold V2.Campaign.mass
    rw [PMF.map_comp]
    simpa only [List.length_nil, Nat.cast_zero, zero_add, Function.comp_def, Live.seen] using!
      (abs_sub_le_iff.mp h).1
  have tx := prob_txDigestHit12_le v2EquivF_comp family client
  rw [eq, PMF.map_comp] at tx
  have h2 := splitMass μ (fun sw => P (Live.seen family client sw))
    (fun sw => P (Live.seen family client sw) ∧
      ¬ TxDigestHit (Live.sim family client sw).toSimState ∧
      ¬ Live.missing family client sw)
    (fun sw => TxDigestHit (Live.sim family client sw).toSimState ∨ Live.missing family client sw)
    (fun sw hp => by
      by_cases htx : TxDigestHit (Live.sim family client sw).toSimState
      · exact Or.inr (Or.inl htx)
      · by_cases hms : Live.missing family client sw
        · exact Or.inr (Or.inr hms)
        · exact Or.inl ⟨hp, htx, hms⟩)
  have h3 := (splitMass μ _
      (fun sw => TxDigestHit (Live.sim family client sw).toSimState)
      (Live.missing family client) (fun _ h => h)).trans
    (add_le_add tx (Live.missingMass12 family client))
  unfold tapeLoss
  refine h1.trans ((add_le_add_left (h2.trans (add_le_add_right h3 _)) _).trans_eq ?_)
  unfold μ V2.Campaign.mass
  ring

/-- Transport the executed redirect event directly across the joint law
of the keys and observations, including the recorded requests. -/
theorem redirect_of_wallet [Nonempty I] (G : Game I V h m n r L k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap (Seeds n) h L}
    {meter : Meter h m k (Live.Tape n r)} {U : ℕ}
    (rt : ExecutedVisibleRuntime G.ledger spec cpi)
    (close : Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) G.schedule G.build) (Coupling.Seven.distance n r))
    (paid : accounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    mass G.experiment.law (redirectOn G.experiment cpi) ≤
      (Coupling.Seven.distance n r) + tapeLoss n r + 2 * level (V2.Campaign.work n r k U) := by
  let E := G.experiment
  let μ := simWorldLaw12 v2EquivF_comp n r
  let ideal := fun x : Keys h =>
    Wire.interact12 v2EquivF_comp (G.plan x).family (record (G.plan x).client [] []) start
  have dom : mass E.law (redirectOn E cpi) ≤
      mass (E.law.map fun s => (s.2.1, E.out s)) (fun p => viewOfferRedirect E p.1 (projectView p.2)) := by
    have le := V2.SimSound.yes_pure_decide_le E.law (redirectOn E cpi)
      (fun s => viewOfferRedirect E s.2.1 (projectView (E.out s)))
      (fun _ hred => viewOfferRedirect_of_redirectOn_executed rt hred)
    unfold V2.Campaign.mass at le ⊢
    rw [PMF.map_comp]
    exact le
  have marginal := close (PMF.pure ∘ fun p => decide (viewOfferRedirect E p.1 (projectView p.2)))
  change |mass (E.law.map fun s => (s.2.1, E.out s))
      (fun p => viewOfferRedirect E p.1 (projectView p.2)) -
    mass (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule G.build)
      (fun p => viewOfferRedirect E p.1 (projectView p.2))| ≤ (Coupling.Seven.distance n r) at marginal
  have step := dom.trans (sub_le_iff_le_add.mp (abs_sub_le_iff.mp marginal).1)
  have avgEq : mass (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule G.build)
      (fun p => viewOfferRedirect E p.1 (projectView p.2)) =
      V2.Redirect2.avg (fun x : Keys h => mass ((ideal x).map projectView) (viewOfferRedirect E x)) := by
    rw [← V2.Redirect2.jointMass_eq_avg (h := h)
      (rfl : V2.Redirect2.WalletKeysIndependentUniform (V2.ZK.uniformOfFintype (Keys h)))
      (fun x => (ideal x).map projectView) (viewOfferRedirect E)]
    unfold V2.Redirect2.jointMass Live.simCampaign V2.Campaign.mass
    congr 1
    rw [PMF.map_bind, PMF.map_bind]
    apply congrArg (PMF.bind (V2.ZK.uniformOfFintype (Keys h)))
    funext x
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  rw [avgEq] at step
  have per (x : Keys h) : mass ((ideal x).map projectView) (viewOfferRedirect E x) ≤
      mass μ (fun sw => V2.Redirect2.guessed x (extractWire G.build (publish E.schedule x) sw)) +
      mass μ (fun sw => V2.Redirect2.clash E.schedule x (extractWire G.build (publish E.schedule x) sw)) +
      tapeLoss n r := by
    refine (tape_view (G.plan x).family (G.plan x).client (viewOfferRedirect E x)).trans ?_
    refine add_le_add ?_ le_rfl
    exact splitMass μ _ _ _ fun sw ⟨hv, ht, hm⟩ =>
      view_hits G verifier_checked rt.alloc x sw ht hm hv
  have total := (V2.Redirect2.avg_mono per).trans_eq (by
    rw [V2.Redirect2.avg_add, V2.Redirect2.avg_add, V2.Redirect2.avg_const])
  have cost := accounted_within paid
  have hp := pre E.schedule μ (extractWire G.build) (V2.Campaign.work n r k U) cost
  have hc := cr E.schedule μ (extractWire G.build) (V2.Campaign.work n r k U) cost
  change mass E.law (redirectOn E cpi) ≤ _
  linarith only [step, total, hp, hc]

#print axioms redirect_of_wallet
end V2.Closeout7
