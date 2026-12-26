import extract7.Privacy

noncomputable section
namespace V2Model.Extract7
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Cost2
open V2.Cost2.Security
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2Model.FG V2Model.Redirect3 V2Model.B3 V2Model.B3.Together V2Model.B3.Hist
open V2Model.B3.Joint3 V2Model.B3Replay V2Model.B3Witness.ChainFixture
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2Model.B3Replay.Joint3Wired V2Model.FG.Routed V2Model.FG.Chain

/-- Uniform account keys with the zero-key exception charged in the gap.
The real transcript projects salts from every linked ledger entry. -/
theorem joint {I V O : Type} {h n r Q u m : ℕ} [NeZero h]
    (g : Game d1 I V h n r 2) (send : Submit g)
    (hacc : g.accept = acceptsB3 2517)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3)
    (report : Sample h n r → Claim)
    (level : ℕ)
    (cap : Q ≤ 2^96) (pos : 0 < n)
    (hcap : Q + (u + workExt (Q + 1124 * n) 2 n) + 52 < 2^128)
    (j : Journal (extended g send) (recovery (extended g send) (batch (extended g send) P (validateOf g hacc)))
      (replayEntries g send hacc menu P unused))
    (complete : Complete (extended g send)
      (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))) j.history)
    (meter : Meter g (Retry.experiment g menu normalised) (keys h) Q)
    (proj : compareViews g send (recovery (extended g send) (batch (extended g send) P (validateOf g hacc)))
      (replayLoss n r))
    (shape : ∀ x t, t ∈ (simWorldLaw v2EquivF_comp n r).support →
      (P.observe (plan (extended g send) x) t).2.length = n)
    (data : ReplayInputs (extended g send) P)
    (c : Reader m h O) (path : Plan c) (guess : Ideal.Guess (PubView m h) O V2Model.FG.Chain.Tail 2)
    (paid : Budget c (budget Q u n 2) 2)
    (nfRun : Runs (Sample h n r) NullifierPair 2)
    (saltRun : Runs (Sample h n r) (Tag × Tag) 2)
    (openRun : Runs (Sample h n r) (Redirect3.Opening × Redirect3.Opening) 2)
    (nodeRun : Runs (Sample h n r) NodePair 2)
    (pairRun : Runs (Sample h n r) (Child × Child) 2)
    (zeroRun : Runs (Sample h n r) Child 2)
    (nfSecure : CR nfRun NullifierHashCR_24 4 (cappedWork level))
    (saltSecure : CR saltRun (SaltFamilyCR_24 d1) 6 (cappedWork level))
    (openSecure : CR openRun Opening.collide 6 (cappedWork level))
    (nodeCR : CR nodeRun NodeHashCR_24 2 (cappedWork level))
    (pairCR : PairAssumptions pairRun zeroRun (cappedWork level) (cappedWork level))
    (serial : MeteredRun (extended g send) P nfRun (Live.simTapeJoint (keys h) n r)
      (Redirect3.collision ∘ inputs (extended g send)
        (recovery (extended g send) (batch (extended g send) P (validateOf g hacc)))) Q u)
    (claim : MeteredRun (extended g send) P nfRun (Live.simTapeJoint (keys h) n r) (fun z => some (report z).pair) Q u)
    (salts : MeteredRun (extended g send) P saltRun (Live.simTapeJoint (keys h) n r) (reduceSaltB3 ∘ j.history.ledger) Q u)
    (opening : MeteredRun (extended g send) P openRun (Live.simTapeJoint (keys h) n r)
      (findOpening (extended g send)
        (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))) j.history
        (replayEntries g send hacc menu P unused)) Q u)
    (spent : MeteredRun (extended g send) P openRun (Live.simTapeJoint (keys h) n r)
      (Settlement.scan (extended g send)
        (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))) j.history) Q u)
    (branches : MeteredRun (extended g send) P nodeRun (Live.simTapeJoint (keys h) n r) (nodePairs ∘ j.actions) Q u true)
    (occupied : MeteredRun (extended g send) P pairRun (Live.simTapeJoint (keys h) n r) (pairs ∘ j.actions) Q u)
    (vacant : MeteredRun (extended g send) P zeroRun (Live.simTapeJoint (keys h) n r) (zeros ∘ j.actions) Q u) :
    let G := extended g send
    let B := batch G P (validateOf g hacc)
    let R := recovery G B
    let E := (replayEntries g send hacc menu P unused)
    let A := Retry.experiment g menu normalised
    let reserve := workExt (Q + 1124 * n) 2 n
    let actual := Live.jointCampaign (keys h) (labelled g menu)
    let left := (Live.jointCampaign (keys h) (Retry.real g menu)).map
      (replayTranscript g send hacc menu P unused)
    let right := (Live.jointCampaign (keys h) (Sample.sim g)).map (transcript g send (derived g))
    Binding g send hacc menu P unused ∧
    (∀ z i w, Link g send P z i w →
      Extract7.readAt g send hacc menu P unused z i = Extract7.salts (E.extractB3 (z.1,w.1) w.2.1)) ∧
    (∀ x o, o ∈ (A.real x).support →
      (plan G x).submit (projectView (label o)) = Hist.offers g send x o) ∧
    (∀ z, operational G P z ≤ reserve) ∧
    (∀ z, R.ok z.1 z.2 → ∀ i, let v := view G R z
      g.accept v.1 ((plan G z.1).submit v i) →
      E.extractB3 z i ∈ (j.history.ledger z).spends ∧
      Spend (E.extractB3 z i).pub (E.extractB3 z i).wit) ∧
    mass actual (liftEvent (V := V) (unsound G R E)) ≤ min 1 (error n Q) ∧
    Close left right (D n r) ∧
    ∀ test, |yes (left.bind test) - yes (right.bind test)| +
      mass actual (liftEvent (V := V) (Hist.failure G R E j report)) ≤
        Joint3.limit level h n r 2 Q u m reserve (gap h 2 (Extract7.width g send P path guess)) := by
  rw [aligned]
  intro G B R E A reserve actual left right
  refine ⟨atUsed g send hacc menu P unused,everyLink g send hacc menu P unused,?_⟩
  have result := V2Model.B3.Joint3.joint g send menu normalised P (validateOf g hacc) E
    (replayBound g send hacc menu P unused) report (keys h) level _ cap pos hcap
    j complete meter proj shape data
    (adaptive g send P (validateOf g hacc) path guess paid) nfRun saltRun openRun nodeRun pairRun zeroRun
    nfSecure saltSecure openSecure nodeCR pairCR
    serial claim salts opening spent branches occupied vacant
  refine ⟨result.1, fun z => ?_, result.2.2⟩
  have hr := reads g A (keys h) meter
  have len : (P.trace (plan G z.1) z.2).length ≤ Q + 1124 * n :=
    (traceLength G P data z.1 z.2).trans_le (Nat.add_le_add_right hr _)
  exact (operational_le G P z).trans (stepsExt_le_workExt G P z len)

#print axioms joint
end V2Model.Extract7
