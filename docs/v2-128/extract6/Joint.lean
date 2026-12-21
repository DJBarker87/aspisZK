import extract6.Bounds
import extract6.Gap

/-!
Use each view's submitted offers and each observation's solver log.
The fixed fixture calculation and the adaptive comparison have separate hypotheses.
-/

noncomputable section
namespace V2Model.B3Replay.Joint3Wired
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

/-- The active `V2.Cost3` byte reader in this workspace matches `V2-PIN-5`
(`ASPIS5F5`) and rejects `V2-PIN-4` (`ASPIS5F4`) and `V2-PIN-3` (`ASPIS5FG`). -/
theorem reader_matches_pin5_not_pin4 :
    V2.Cost3.magicPrefix = "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
    V2.Cost3.magicPrefix ≠ "ASPIS5F4".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
    V2.Cost3.magicPrefix ≠ "ASPIS5FG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 :=
  ⟨V2Model.B3Sound.magicPrefix_pin5,
   V2Model.B3Sound.magicPrefix_rejects_pin4,
   V2Model.B3Sound.magicPrefix_rejects_pin3⟩

theorem replay_pair_accepted_and_extractable (i : Fin 2) :
    Extract6.result (Extract6.logAt i) i := Extract6.payments i

/-- Pool-wide conservation for the replayed V2-PIN-5 chain (`1,000 = 600 + 250 + 76 + 37 + 37`). -/
theorem pool_conserved_pin5 :
    (1000 : ℕ) = 600 + 363 + transferPay.fee.val ∧
    (363 : ℕ) = withdrawalPay.amount.val + 76 + withdrawalPay.fee.val ∧
    (1000 : ℕ) = 600 + withdrawalPay.amount.val + 76 +
      transferPay.fee.val + withdrawalPay.fee.val :=
  pool_conservation_arithmetic

theorem wired_pin5_joint3 {I V S O : Type} [Fintype S] {h n r Q u m : ℕ} [NeZero h]
    (g : Game d1 I V h n r 2) (send : Submit g)
    (hacc : g.accept = acceptsB3 2517)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3)
    (report : Sample h n r → Claim) (law : PMF (Keys h))
    (level : ℕ)
    (cap : Q ≤ 2^96) (pos : 0 < n)
    (hcap : Q + (u + workExt (Q + 1124 * n) 2 n) + 52 < 2^128)
    (j : Journal (extended g send) (recovery (extended g send) (batch (extended g send) P (validateOf g hacc)))
      (replayEntries g send hacc menu P unused))
    (complete : Complete (extended g send)
      (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))) j.history)
    (meter : Meter g (Retry.experiment g menu normalised) law Q)
    (proj : compareViews g send (recovery (extended g send) (batch (extended g send) P (validateOf g hacc)))
      (replayLoss n r))
    (shape : ∀ x t, t ∈ (simWorldLaw v2EquivF_comp n r).support →
      (P.observe (plan (extended g send) x) t).2.length = n)
    (data : ReplayInputs (extended g send) P)
    (gap : ℝ) (nonneg : 0 ≤ gap) (small : gap < 1)
    (route : Route (Live.simTapeJoint law n r)
      (answers (extended g send) (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))))
      S O m (Q + (u + workExt (Q + 1124 * n) 2 n)) gap)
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
    (serial : MeteredRun (extended g send) P nfRun (Live.simTapeJoint law n r)
      (Redirect3.collision ∘ inputs (extended g send)
        (recovery (extended g send) (batch (extended g send) P (validateOf g hacc)))) Q u)
    (claim : MeteredRun (extended g send) P nfRun (Live.simTapeJoint law n r) (fun z => some (report z).pair) Q u)
    (salts : MeteredRun (extended g send) P saltRun (Live.simTapeJoint law n r) (reduceSaltB3 ∘ j.history.ledger) Q u)
    (opening : MeteredRun (extended g send) P openRun (Live.simTapeJoint law n r)
      (findOpening (extended g send)
        (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))) j.history
        (replayEntries g send hacc menu P unused)) Q u)
    (spent : MeteredRun (extended g send) P openRun (Live.simTapeJoint law n r)
      (Settlement.scan (extended g send)
        (recovery (extended g send) (batch (extended g send) P (validateOf g hacc))) j.history) Q u)
    (branches : MeteredRun (extended g send) P nodeRun (Live.simTapeJoint law n r) (nodePairs ∘ j.actions) Q u true)
    (occupied : MeteredRun (extended g send) P pairRun (Live.simTapeJoint law n r) (pairs ∘ j.actions) Q u)
    (vacant : MeteredRun (extended g send) P zeroRun (Live.simTapeJoint law n r) (zeros ∘ j.actions) Q u) :
    let G := extended g send
    let B := batch G P (validateOf g hacc)
    let R := recovery G B
    let E := (replayEntries g send hacc menu P unused)
    let A := Retry.experiment g menu normalised
    let reserve := workExt (Q + 1124 * n) 2 n
    let actual := Live.jointCampaign law (labelled g menu)
    let left := (Live.jointCampaign law (Retry.real g menu)).map
      (transcript g send (openings g (walletOfAir g menu)))
    let right := (Live.jointCampaign law (Sample.sim g)).map (transcript g send (derived g))
    0 ≤ gap ∧ gap < 1 ∧ Binding g send hacc menu P unused ∧
    (1000 : ℕ) = 600 + withdrawalPay.amount.val + 76 +
      transferPay.fee.val + withdrawalPay.fee.val ∧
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
        Joint3.limit level h n r 2 Q u m reserve gap := by
  intro G B R E A reserve actual left right
  refine ⟨nonneg,small,atUsed g send hacc menu P unused,pool_conserved_pin5.2.2,?_⟩
  have result := V2Model.B3.Joint3.joint g send menu normalised P (validateOf g hacc) E
    (replayBound g send hacc menu P unused) report law level gap cap pos hcap
    j complete meter proj shape data route nfRun saltRun openRun nodeRun pairRun zeroRun
    nfSecure saltSecure openSecure nodeCR pairCR
    serial claim salts opening spent branches occupied vacant
  refine ⟨result.1, fun z => ?_, result.2.2⟩
  have hr := reads g A law meter
  have len : (P.trace (plan G z.1) z.2).length ≤ Q + 1124 * n :=
    (traceLength G P data z.1 z.2).trans_le (Nat.add_le_add_right hr _)
  exact (operational_le G P z).trans (stepsExt_le_workExt G P z len)

#print axioms reader_matches_pin5_not_pin4
#print axioms replay_pair_accepted_and_extractable
#print axioms pool_conserved_pin5
#print axioms wired_pin5_joint3
end V2Model.B3Replay.Joint3Wired
