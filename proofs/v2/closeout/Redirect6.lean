import funds12.ComposedSoundness

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

namespace V2.Closeout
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
open V2.Redirect V2.Redirect2 V2.Cost2


variable {R I V : Type} {h m Q k : ℕ}

/-- The wallet comparison already pays for privacy. Only the differences
between the two simulators and the extraction error remain. -/
def tapeLoss : ℝ :=
  1369 * (Npriv : ℝ) * ((Qpriv : ℝ) + 1124 * (Npriv : ℝ)) / (radix : ℝ) +
  V2.Campaign.oracleCost (Qpriv + 1124 * Npriv)

private theorem combineStore_empty_start :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

-- Specialise the tape comparison in VariableRedirect to the ideal law.
private theorem tape_view (family : I → PublicPayment) (client : Client I V Npriv Qpriv)
    (P : View I → Prop) :
    mass ((Wire.interact12 v2EquivF_comp family (record client [] []) start).map projectView) P ≤
      mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
        (fun sw => P (Live.seen family client sw) ∧
          ¬ TxDigestHit (Live.sim family client sw).toSimState ∧
          ¬ Live.missing family client sw) +
      tapeLoss := by
  let realDist := Wire.interact12 v2EquivF_comp family (record client [] []) start
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact12_coupled v2EquivF_comp family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start] at cp
  let μ := simWorldLaw12 v2EquivF_comp Npriv Qpriv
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
      (1124 * (Npriv : ℝ) * ((Qpriv : ℝ) + 1124 * (Npriv : ℝ)) / (radix : ℝ)) := by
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
of the keys and observations, without an intermediate running campaign. -/
theorem redirect_of_wallet (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (close : Close (G.toExperiment.law.map fun s => (s.2.1, G.toExperiment.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) G.schedule G.build) privacyLimitWithSeed)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    mass G.toExperiment.law (redirectOn G.toExperiment cpi) ≤
      privacyLimitWithSeed + tapeLoss + 2 * level (V2.Campaign.work Npriv Qpriv k U) := by
  let E := G.toExperiment
  let μ := simWorldLaw12 v2EquivF_comp Npriv Qpriv
  let ideal := fun x : Keys h =>
    Wire.interact12 v2EquivF_comp (E.plan x).family (record (E.plan x).client [] []) start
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
    mass (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build)
      (fun p => viewOfferRedirect E p.1 (projectView p.2))| ≤ privacyLimitWithSeed at marginal
  have step := dom.trans (sub_le_iff_le_add.mp (abs_sub_le_iff.mp marginal).1)
  have avgEq : mass (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build)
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
      mass μ (fun sw => V2.Redirect2.guessed x (wireAlgorithm E.build (publish E.schedule x) sw)) +
      mass μ (fun sw => V2.Redirect2.clash E.schedule x (wireAlgorithm E.build (publish E.schedule x) sw)) +
      tapeLoss := by
    refine (tape_view (E.plan x).family (E.plan x).client (viewOfferRedirect E x)).trans ?_
    refine add_le_add ?_ le_rfl
    exact splitMass μ _ _ _ fun sw ⟨hv, ht, hm⟩ =>
      sim_viewOfferRedirect_hits E verifier_checked rt.alloc x sw ht hm hv
  have total := (V2.Redirect2.avg_mono per).trans_eq (by
    rw [V2.Redirect2.avg_add, V2.Redirect2.avg_add, V2.Redirect2.avg_const])
  have cost := wireAccounted_within paid
  have hp := pre E.schedule μ (wireAlgorithm E.build) (V2.Campaign.work Npriv Qpriv k U) cost
  have hc := cr E.schedule μ (wireAlgorithm E.build) (V2.Campaign.work Npriv Qpriv k U) cost
  change mass E.law (redirectOn E cpi) ≤ _
  linarith only [step, total, hp, hc]

#print axioms redirect_of_wallet
end V2.Closeout
