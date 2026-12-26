import extract10.Campaign

/- Adapted from extract8/Joint. The serial search covers distinct
nullifier inputs in both the fresh-match bound and the campaign. -/
noncomputable section
namespace V2Model.Extract10
open V2Model.B3 V2Model.B3.Joint3 V2Model.FG.Routed V2Model.FG.Chain
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2Model.B3.Together V2Model.B3.Hist V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

def combined (level h n r k Q t : ℕ) : ℝ :=
  D n r + min 1 (error n Q + ownerLimit level h k t +
    searches (workDesign level) t + treeCostLinear level t)

theorem joint {I V : Type} {h n r k Q u : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (P : ReplayLog (I × Option V) V n r k)
    (validate : ∀ tr a, g.accept tr a → V2.Sound.IOP.Payment.validPublic a.pay)
    (extracted : SpendsB3 (extended g send) (recovery (extended g send) (batch (extended g send) P validate)))
    (binding : BoundEntries (extended g send)
      (recovery (extended g send) (batch (extended g send) P validate)) extracted)
    (report : Sample h n r → Claim)
    (level : ℕ)
    (cap : Q ≤ 2^96) (pos : 0 < n)
    (hcap : Q + (u + workExt (Q + 1124 * n) k n) + 52 < 2^128)
    (j : Journal (extended g send) (recovery (extended g send) (batch (extended g send) P validate))
      extracted)
    (complete : Complete (extended g send)
      (recovery (extended g send) (batch (extended g send) P validate)) j.history)
    (meter : Meter g (Retry.experiment g menu normalised) (Extract7.keys h) Q)
    (proj : compareViews g send (recovery (extended g send) (batch (extended g send) P validate))
      (replayLoss n r))
    (shape : ∀ x t, t ∈ (simWorldLaw v2EquivF_comp n r).support →
      (P.observe (plan (extended g send) x) t).2.length = n)
    (data : ReplayInputs (extended g send) P)
    (w : Extract9.Wallet g)
    (pre : Pre V2.Redirect2.owner (Extract7.budget Q u n k + Extract10.overhead h k)
      (oneLoss level h k (Extract7.budget Q u n k)))
    (prf : PRF family (Extract7.budget Q u n k + Extract10.overhead h k)
      (oneLoss level h k (Extract7.budget Q u n k)))
    (paid : Metered g w send P Q u)
    (nfRun : Runs (Sample h n r) NullifierPair k)
    (saltRun : Runs (Sample h n r) (Tag × Tag) k)
    (openRun : Runs (Sample h n r) (Opening × Opening) k)
    (nodeRun : Runs (Sample h n r) NodePair k)
    (pairRun : Runs (Sample h n r) (Child × Child) k)
    (zeroRun : Runs (Sample h n r) Child k)
    (nfSecure : CR nfRun NullifierHashCR_24 4 (cappedWork level))
    (saltSecure : CR saltRun (SaltFamilyCR_24 d1) 6 (cappedWork level))
    (openSecure : CR openRun Opening.collide 6 (cappedWork level))
    (nodeCR : CR nodeRun NodeHashCR_24 2 (cappedWork level))
    (pairCR : PairAssumptions pairRun zeroRun (cappedWork level) (cappedWork level))
    (serial : MeteredRun (extended g send) P nfRun (Live.simTapeJoint (Extract7.keys h) n r)
      (Redirect3.collision ∘ inputs (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate))) Q u)
    (claim : MeteredRun (extended g send) P nfRun (Live.simTapeJoint (Extract7.keys h) n r) (fun z => some (report z).pair) Q u)
    (salts : MeteredRun (extended g send) P saltRun (Live.simTapeJoint (Extract7.keys h) n r) (reduceSaltB3 ∘ j.history.ledger) Q u)
    (opening : MeteredRun (extended g send) P openRun (Live.simTapeJoint (Extract7.keys h) n r)
      (findOpening (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)) j.history
        extracted) Q u)
    (spent : MeteredRun (extended g send) P openRun (Live.simTapeJoint (Extract7.keys h) n r)
      (Settlement.scan (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)) j.history) Q u)
    (branches : MeteredRun (extended g send) P nodeRun (Live.simTapeJoint (Extract7.keys h) n r) (nodePairs ∘ j.actions) Q u true)
    (occupied : MeteredRun (extended g send) P pairRun (Live.simTapeJoint (Extract7.keys h) n r) (pairs ∘ j.actions) Q u)
    (vacant : MeteredRun (extended g send) P zeroRun (Live.simTapeJoint (Extract7.keys h) n r) (zeros ∘ j.actions) Q u) :
    let G := extended g send
    let B := batch G P validate
    let R := recovery G B
    let E := extracted
    let A := Retry.experiment g menu normalised
    let reserve := workExt (Q + 1124 * n) k n
    let actual := Live.jointCampaign (Extract7.keys h) (labelled g menu)
    let left := (Live.jointCampaign (Extract7.keys h) (Retry.real g menu)).map
      (transcript g send (openings g (walletOfAir g menu)))
    let right := (Live.jointCampaign (Extract7.keys h) (Sample.sim g)).map (transcript g send (derived g))
    (∀ x o, o ∈ (A.real x).support →
      (plan G x).submit (projectView (label o)) = offers g send x o) ∧
    (∀ x t, t ∈ (simWorldLaw v2EquivF_comp n r).support →
      (allRows G (rows g send menu) P (x, t)).cost.total ≤ reserve) ∧
    (∀ z, R.ok z.1 z.2 → ∀ i, let v := view G R z
      g.accept v.1 ((plan G z.1).submit v i) →
      E.extractB3 z i ∈ (j.history.ledger z).spends ∧
      Spend (E.extractB3 z i).pub (E.extractB3 z i).wit) ∧
    mass actual (liftEvent (V := V) (unsound G R E)) ≤ min 1 (error n Q) ∧
    Close left right (D n r) ∧
    Extract9.eps g send P validate ≤ min 1 (ownerLimit level h k (Q + (u + reserve)) +
      workCurve level (Q + (u + reserve) + 4)) ∧
    ∀ test, |yes (left.bind test) - yes (right.bind test)| +
      mass actual (liftEvent (V := V) (Hist.failure G R E j report)) ≤
        combined level h n r k Q (Q + (u + reserve)) := by
  intro G B R E A reserve actual left right
  have hr := reads g A (Extract7.keys h) meter
  have exception := exceptionBound G P data hr
  have len (x : Keys h) (t : Live.Tape n r) : (P.trace (plan G x) t).length ≤ Q + 1124 * n :=
    (traceLength G P data x t).trans_le (Nat.add_le_add_right hr _)
  have size : ∀ z, stepsExt G P z ≤ reserve := fun z =>
    stepsExt_le_workExt G P z (len z.1 z.2)
  have sim := transport g send menu normalised (Extract7.keys h) R meter proj exception
  have pub : BoundEntries G R E :=
    binding
  have priv := privacy g send menu normalised (Extract7.keys h) meter cap
  refine ⟨realOffers g send menu normalised pos,
    fun x t ht => (allRows_le_stepsExt G (rows g send menu) P (x, t) (shape x t ht)).trans (size (x, t)),
    fun z ok i acc => ⟨j.settled z ok i acc, (E.correct z ok i acc).2⟩,
    soundness G R E (Extract7.keys h) _ sim pub, priv, ?_⟩
  have h4 : cappedWork level (Q + (u + reserve) + 4) = workCurve level (Q + (u + reserve) + 4) :=
    ite_eq_left (by omega)
  have h6 : cappedWork level (Q + (u + reserve) + 6) = workCurve level (Q + (u + reserve) + 6) :=
    ite_eq_left (by omega)
  have nfBound := budget nfSecure (costed size serial)
  have fresh := eps_le g w send P validate pre prf paid size nfBound
  change Extract9.eps g send P validate ≤ min 1 (ownerLimit level h k (Q + (u + reserve)) +
    cappedWork level (Q + (u + reserve) + 4)) at fresh
  rw [h4] at fresh
  refine ⟨fresh,fun test => add_le_add (priv test) ?_⟩
  let t := Q + (u + reserve)
  -- totalFresh takes the sum of an earlier ideal-model term and a free
  -- real correction. Cancel the ideal term exactly for this reduction.
  let K := keyCost (h+5*0) h k t 6
  have bound := (yes_pure_decide_le _ _ _ (Extract9.selected g send P validate)).trans
    (owners g w send P validate pre prf paid size)
  have compat : ownerLimit level h k t = K + (ownerLimit level h k t - K) := by ring
  refine le_trans (Extract8.Campaign.totalFresh G R E j report (Extract7.keys h) _ sim
    complete pub (c := workDesign level) (m := 0) (t := t)
    (hist := treeCostLinear level t) (bound.trans_eq compat)
    (nfBound.trans_eq h4)
    ((budget saltSecure (costed size salts)).trans_eq h6)
    ((budget openSecure (costed size opening)).trans_eq h6)
    ?_
    ((budget openSecure (costed size spent)).trans_eq h6)
    (treeBoundNode level (Live.simTapeJoint (Extract7.keys h) n r) j.actions nodeRun pairRun zeroRun
      nodeCR pairCR
      (costedNode size branches)
      (costed size occupied)
      (costed size vacant))) ?_
  · exact (yes_pure_decide_le _ _ _ (fun z hit => ⟨_, rfl, hit⟩)).trans
      ((budget nfSecure (costed size claim)).trans_eq h4)
  apply le_of_eq
  apply congrArg (min (1 : ℝ))
  unfold K t
  ring

#print axioms joint
end V2Model.Extract10
