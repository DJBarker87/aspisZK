import joint3.NodeCR
import joint3.MeteredExt

/-!
# Joint model bound

The general theorem takes a spend extractor with public-payment binding.
The numerical specialisation retains the menu construction. Each of the
eight reduction logs has to account for the observed byte-solver run.
-/

noncomputable section
namespace V2Model.B3.Joint3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2Model.B3.Together V2Model.B3.Hist V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

/-- Combined bound formula: linear attack-work curve on all 5 original searches and all
3 history searches, one unified auxiliary budget `u`, shifted by extraction reserve `reserve`. -/
def limit (level : ℕ) (h n r k Q u m reserve : ℕ) (gap : ℝ) : ℝ :=
  D n r + min 1 (error n Q + keyCost (h + 5 * m) h k (Q + (u + reserve)) 6 +
    searches (workDesign level) (Q + (u + reserve)) + gap +
    treeCostLinear level (Q + (u + reserve)))

/-- Linear attack-work bound at `N = 2^20`, `Q = 2^96`, `K = 2^40`, `U = auxiliary`,
keeping design level `M = level` and reserve `reserve` as explicit parameters. -/
def limit96 (level reserve : ℕ) (gap : ℝ) : ℝ :=
  limit level (2^20) (2^20) (2^96) (2^40) (2^96) D1Route.Concrete.auxiliary (2^20) reserve gap

/-- Earlier `HISTEXT` reserve (`W_hist`) under the linear attack-work curve. -/
def limitHist (level : ℕ) (gap : ℝ) : ℝ := limit96 level reserveHist gap

/-- Extended reserve (`W_ext`, metering memory writes + `publicBytes`) under the linear curve. -/
def limitExt (level : ℕ) (gap : ℝ) : ℝ := limit96 level reserveExt gap

set_option maxHeartbeats 700000 in
/-- Unified `limit96` matches `REFEREE-HISTEXT` under `W_hist`:
- `M = 128`: `112.470325` work-normalised bits (`1.1013825e-5 < L < 1.1013826e-5`)
- `M = 155`: `133.577150` work-normalised bits (`L < 4.8769757e-12`). -/
theorem limits_hist :
    (11013820 : ℝ) / 10^12 < limitHist 128 0 ∧
    limitHist 128 0 < (11013826 : ℝ) / 10^12 ∧
    limitHist 155 0 < (48769757 : ℝ) / 10^19 := by
  have rate : 2^96 + (D1Route.Concrete.auxiliary + reserveHist) =
      468476125062759189902433764507648 := by
    rw [reserveHist_eq]; norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have h128_lt1 : error (2^20) (2^96) +
      keyCost (2^20 + 5 * 2^20) (2^20) (2^40) (2^96 + (D1Route.Concrete.auxiliary + reserveHist)) 6 +
      searches (workDesign 128) (2^96 + (D1Route.Concrete.auxiliary + reserveHist)) + 0 +
      treeCostLinear 128 (2^96 + (D1Route.Concrete.auxiliary + reserveHist)) < 1 := by
    rw [rate]
    have hrec := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve] at hrec ⊢
    linarith [hrec]
  have hD_nn : (0 : ℝ) ≤ D (2^20) (2^96) := (sampling_nn _).trans (sampling_le _ _)
  have herr_nn : (0 : ℝ) ≤ error (2^20) (2^96) := add_nonneg hD_nn (overhead_nn _ _)
  refine ⟨?_, ?_, ?_⟩
  · unfold limitHist limit96 limit
    rw [min_eq_right h128_lt1.le, rate]
    have hsum : (11013820 : ℝ) / 10^12 <
        keyCost (2^20 + 5 * 2^20) (2^20) (2^40) 468476125062759189902433764507648 6 +
        searches (workDesign 128) 468476125062759189902433764507648 + 0 +
        treeCostLinear 128 468476125062759189902433764507648 := by
      have hc6 : cappedWork 128 (468476125062759189902433764507648 + 6) =
          workCurve 128 (468476125062759189902433764507648 + 6) := ite_eq_left (by norm_num)
      have hc3 : cappedWork 128 (468476125062759189902433764507648 + 3) =
          workCurve 128 (468476125062759189902433764507648 + 3) := ite_eq_left (by norm_num)
      have hc52 : cappedWork 128 (468476125062759189902433764507648 + 52) =
          workCurve 128 (468476125062759189902433764507648 + 52) := ite_eq_left (by norm_num)
      unfold keyCost FG.Capacity.exclusions searches workDesign treeCostLinear
      rw [hc52, hc6, hc3]
      unfold workCurve
      norm_num [V2.Sound.p]
    have hnonneg : (0 : ℝ) ≤ D (2^20) (2^96) + error (2^20) (2^96) := add_nonneg hD_nn herr_nn
    rw [show D (2^20) (2^96) + (error (2^20) (2^96) +
        keyCost (2^20 + 5 * 2^20) (2^20) (2^40) 468476125062759189902433764507648 6 +
        searches (workDesign 128) 468476125062759189902433764507648 + 0 +
        treeCostLinear 128 468476125062759189902433764507648) =
      (D (2^20) (2^96) + error (2^20) (2^96)) +
      (keyCost (2^20 + 5 * 2^20) (2^20) (2^40) 468476125062759189902433764507648 6 +
        searches (workDesign 128) 468476125062759189902433764507648 + 0 +
        treeCostLinear 128 468476125062759189902433764507648) by ring]
    exact lt_of_lt_of_le hsum (le_add_of_nonneg_left hnonneg)
  · unfold limitHist limit96 limit
    refine lt_of_le_of_lt (add_le_add enclosure.2.2.le (min_le_right _ _)) ?_
    rw [rate]
    have hrec := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve] at hrec ⊢
    linarith [hrec]
  · unfold limitHist limit96 limit
    refine lt_of_le_of_lt (add_le_add enclosure.2.2.le (min_le_right _ _)) ?_
    rw [rate]
    have hrec := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve] at hrec ⊢
    linarith [hrec]

set_option maxHeartbeats 700000 in
/-- Unified `limit96` under the extended metered reserve `W_ext` (explicit writes + `publicBytes`):
- `M = 128`: `111.901638` work-normalised bits (`1.6335402e-5 < L < 1.6335403e-5`)
- `M = 155`: `133.565460` work-normalised bits (`L < 4.9166535e-12`). -/
theorem limits_ext :
    (16335397 : ℝ) / 10^12 < limitExt 128 0 ∧
    limitExt 128 0 < (16335403 : ℝ) / 10^12 ∧
    limitExt 155 0 < (49166535 : ℝ) / 10^19 := by
  have rate : 2^96 + (D1Route.Concrete.auxiliary + reserveExt) =
      694830985427345863605283419324416 := by
    rw [reserveExt_eq]; norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have h128_lt1 : error (2^20) (2^96) +
      keyCost (2^20 + 5 * 2^20) (2^20) (2^40) (2^96 + (D1Route.Concrete.auxiliary + reserveExt)) 6 +
      searches (workDesign 128) (2^96 + (D1Route.Concrete.auxiliary + reserveExt)) + 0 +
      treeCostLinear 128 (2^96 + (D1Route.Concrete.auxiliary + reserveExt)) < 1 := by
    rw [rate]
    have hrec := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve] at hrec ⊢
    linarith [hrec]
  have hD_nn : (0 : ℝ) ≤ D (2^20) (2^96) := (sampling_nn _).trans (sampling_le _ _)
  have herr_nn : (0 : ℝ) ≤ error (2^20) (2^96) := by
    unfold error
    exact add_nonneg hD_nn (overhead_nn _ _)
  refine ⟨?_, ?_, ?_⟩
  · unfold limitExt limit96 limit
    rw [min_eq_right h128_lt1.le, rate]
    have hsum : (16335397 : ℝ) / 10^12 <
        keyCost (2^20 + 5 * 2^20) (2^20) (2^40) 694830985427345863605283419324416 6 +
        searches (workDesign 128) 694830985427345863605283419324416 + 0 +
        treeCostLinear 128 694830985427345863605283419324416 := by
      have hc6 : cappedWork 128 (694830985427345863605283419324416 + 6) =
          workCurve 128 (694830985427345863605283419324416 + 6) := ite_eq_left (by norm_num)
      have hc3 : cappedWork 128 (694830985427345863605283419324416 + 3) =
          workCurve 128 (694830985427345863605283419324416 + 3) := ite_eq_left (by norm_num)
      have hc52 : cappedWork 128 (694830985427345863605283419324416 + 52) =
          workCurve 128 (694830985427345863605283419324416 + 52) := ite_eq_left (by norm_num)
      unfold keyCost FG.Capacity.exclusions searches workDesign treeCostLinear
      rw [hc52, hc6, hc3]
      unfold workCurve
      norm_num [V2.Sound.p]
    have hnonneg : (0 : ℝ) ≤ D (2^20) (2^96) + error (2^20) (2^96) := add_nonneg hD_nn herr_nn
    rw [show D (2^20) (2^96) + (error (2^20) (2^96) +
        keyCost (2^20 + 5 * 2^20) (2^20) (2^40) 694830985427345863605283419324416 6 +
        searches (workDesign 128) 694830985427345863605283419324416 + 0 +
        treeCostLinear 128 694830985427345863605283419324416) =
      (D (2^20) (2^96) + error (2^20) (2^96)) +
      (keyCost (2^20 + 5 * 2^20) (2^20) (2^40) 694830985427345863605283419324416 6 +
        searches (workDesign 128) 694830985427345863605283419324416 + 0 +
        treeCostLinear 128 694830985427345863605283419324416) by ring]
    exact lt_of_lt_of_le hsum (le_add_of_nonneg_left hnonneg)
  · unfold limitExt limit96 limit
    refine lt_of_le_of_lt (add_le_add enclosure.2.2.le (min_le_right _ _)) ?_
    rw [rate]
    have hrec := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve] at hrec ⊢
    linarith [hrec]
  · unfold limitExt limit96 limit
    refine lt_of_le_of_lt (add_le_add enclosure.2.2.le (min_le_right _ _)) ?_
    rw [rate]
    have hrec := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
      treeCostLinear, cappedWork, workCurve] at hrec ⊢
    linarith [hrec]

set_option maxHeartbeats 800000 in
/-- Each ledger entry is supplied by the specified extractor. -/
theorem joint {I V S O : Type} [Fintype S] {h n r k Q u m : ℕ} [NeZero h]
    (g : Game d1 I V h n r k) (send : Submit g)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (P : ReplayLog (I × Option V) V n r k)
    (validate : ∀ tr a, g.accept tr a → V2.Sound.IOP.Payment.validPublic a.pay)
    (extracted : SpendsB3 (extended g send) (recovery (extended g send) (batch (extended g send) P validate)))
    (binding : BoundEntries (extended g send)
      (recovery (extended g send) (batch (extended g send) P validate)) extracted)
    (report : Sample h n r → Claim) (law : PMF (Keys h))
    (level : ℕ) (gap : ℝ)
    (cap : Q ≤ 2^96) (pos : 0 < n)
    (hcap : Q + (u + workExt (Q + 1124 * n) k n) + 52 < 2^128)
    (j : Journal (extended g send) (recovery (extended g send) (batch (extended g send) P validate))
      extracted)
    (complete : Complete (extended g send)
      (recovery (extended g send) (batch (extended g send) P validate)) j.history)
    (meter : Meter g (Retry.experiment g menu normalised) law Q)
    (proj : compareViews g send (recovery (extended g send) (batch (extended g send) P validate))
      (replayLoss n r))
    (shape : ∀ x t, t ∈ (simWorldLaw v2EquivF_comp n r).support →
      (P.observe (plan (extended g send) x) t).2.length = n)
    (data : ReplayInputs (extended g send) P)
    (route : Route (Live.simTapeJoint law n r)
      (answers (extended g send) (recovery (extended g send) (batch (extended g send) P validate)))
      S O m (Q + (u + workExt (Q + 1124 * n) k n)) gap)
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
    (serial : MeteredRun (extended g send) P nfRun (Live.simTapeJoint law n r)
      (Redirect3.collision ∘ inputs (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate))) Q u)
    (claim : MeteredRun (extended g send) P nfRun (Live.simTapeJoint law n r) (fun z => some (report z).pair) Q u)
    (salts : MeteredRun (extended g send) P saltRun (Live.simTapeJoint law n r) (reduceSaltB3 ∘ j.history.ledger) Q u)
    (opening : MeteredRun (extended g send) P openRun (Live.simTapeJoint law n r)
      (findOpening (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)) j.history
        extracted) Q u)
    (spent : MeteredRun (extended g send) P openRun (Live.simTapeJoint law n r)
      (Settlement.scan (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)) j.history) Q u)
    (branches : MeteredRun (extended g send) P nodeRun (Live.simTapeJoint law n r) (nodePairs ∘ j.actions) Q u true)
    (occupied : MeteredRun (extended g send) P pairRun (Live.simTapeJoint law n r) (pairs ∘ j.actions) Q u)
    (vacant : MeteredRun (extended g send) P zeroRun (Live.simTapeJoint law n r) (zeros ∘ j.actions) Q u) :
    let G := extended g send
    let B := batch G P validate
    let R := recovery G B
    let E := extracted
    let A := Retry.experiment g menu normalised
    let reserve := workExt (Q + 1124 * n) k n
    let actual := Live.jointCampaign law (labelled g menu)
    let left := (Live.jointCampaign law (Retry.real g menu)).map
      (transcript g send (openings g (walletOfAir g menu)))
    let right := (Live.jointCampaign law (Sample.sim g)).map (transcript g send (derived g))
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
    ∀ test, |yes (left.bind test) - yes (right.bind test)| +
      mass actual (liftEvent (V := V) (Hist.failure G R E j report)) ≤
        limit level h n r k Q u m reserve gap := by
  intro G B R E A reserve actual left right
  have hr := reads g A law meter
  have exception := exceptionBound G P data hr
  have len (x : Keys h) (t : Live.Tape n r) : (P.trace (plan G x) t).length ≤ Q + 1124 * n :=
    (traceLength G P data x t).trans_le (Nat.add_le_add_right hr _)
  have size : ∀ z, stepsExt G P z ≤ reserve := fun z =>
    stepsExt_le_workExt G P z (len z.1 z.2)
  have sim := transport g send menu normalised law R meter proj exception
  have pub : BoundEntries G R E :=
    binding
  have priv := privacy g send menu normalised law meter cap
  refine ⟨realOffers g send menu normalised pos,
    fun x t ht => (allRows_le_stepsExt G (rows g send menu) P (x, t) (shape x t ht)).trans (size (x, t)),
    fun z ok i acc => ⟨j.settled z ok i acc, (E.correct z ok i acc).2⟩,
    soundness G R E law _ sim pub, priv, fun test => ?_⟩
  have h4 : cappedWork level (Q + (u + reserve) + 4) = workCurve level (Q + (u + reserve) + 4) :=
    ite_eq_left (by omega)
  have h6 : cappedWork level (Q + (u + reserve) + 6) = workCurve level (Q + (u + reserve) + 6) :=
    ite_eq_left (by omega)
  refine add_le_add (priv test) ?_
  refine total G R E j report law _ sim complete pub (c := workDesign level) (m := m)
    (charge _ _ route)
    ((budget nfSecure (costed size serial)).trans_eq h4)
    ((budget saltSecure (costed size salts)).trans_eq h6)
    ((budget openSecure (costed size opening)).trans_eq h6)
    ?_
    ((budget openSecure (costed size spent)).trans_eq h6)
    (treeBoundNode level (Live.simTapeJoint law n r) j.actions nodeRun pairRun zeroRun
      nodeCR pairCR
      (costedNode size branches)
      (costed size occupied)
      (costed size vacant))
  exact (yes_pure_decide_le _ _ _ (fun z hit => ⟨_, rfl, hit⟩)).trans
    ((budget nfSecure (costed size claim)).trans_eq h4)

/-- Campaign specialisation at `N = 2^20`, `Q = 2^96`, `K = 2^40`, `U = D1Route.Concrete.auxiliary`,
keeping design level `M = level` a parameter and using the extended metered reserve `reserveExt`. -/
theorem joint96_ext {I V S O : Type} [Fintype S] {r : ℕ}
    (g : Game d1 I V (2^20) (2^20) r (2^40)) (send : Submit g)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (P : ReplayLog (I × Option V) V (2^20) r (2^40))
    (validate : ∀ tr a, g.accept tr a → V2.Sound.IOP.Payment.validPublic a.pay)
    (unused : SpendEntryB3)
    (report : Sample (2^20) (2^20) r → Claim) (law : PMF (Keys (2^20)))
    (level : ℕ) (gap : ℝ)
    (j : Journal (extended g send) (recovery (extended g send) (batch (extended g send) P validate))
      (entries (extended g send) (rows g send menu) P validate unused))
    (complete : Complete (extended g send)
      (recovery (extended g send) (batch (extended g send) P validate)) j.history)
    (meter : Meter g (Retry.experiment g menu normalised) law (2^96))
    (proj : compareViews g send (recovery (extended g send) (batch (extended g send) P validate))
      (replayLoss (2^20) r))
    (shape : ∀ x t, t ∈ (simWorldLaw v2EquivF_comp (2^20) r).support →
      (P.observe (plan (extended g send) x) t).2.length = 2^20)
    (data : ReplayInputs (extended g send) P)
    (route : Route (Live.simTapeJoint law (2^20) r)
      (answers (extended g send) (recovery (extended g send) (batch (extended g send) P validate)))
      S O (2^20) (2^96 + (D1Route.Concrete.auxiliary + reserveExt)) gap)
    (nfRun : Runs (Sample (2^20) (2^20) r) NullifierPair (2^40))
    (saltRun : Runs (Sample (2^20) (2^20) r) (Tag × Tag) (2^40))
    (openRun : Runs (Sample (2^20) (2^20) r) (Opening × Opening) (2^40))
    (nodeRun : Runs (Sample (2^20) (2^20) r) NodePair (2^40))
    (pairRun : Runs (Sample (2^20) (2^20) r) (Child × Child) (2^40))
    (zeroRun : Runs (Sample (2^20) (2^20) r) Child (2^40))
    (nfSecure : CR nfRun NullifierHashCR_24 4 (cappedWork level))
    (saltSecure : CR saltRun (SaltFamilyCR_24 d1) 6 (cappedWork level))
    (openSecure : CR openRun Opening.collide 6 (cappedWork level))
    (nodeCR : CR nodeRun NodeHashCR_24 2 (cappedWork level))
    (pairCR : PairAssumptions pairRun zeroRun (cappedWork level) (cappedWork level))
    (serial : MeteredRun (extended g send) P nfRun (Live.simTapeJoint law (2^20) r)
      (Redirect3.collision ∘ inputs (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)))
      (2^96) D1Route.Concrete.auxiliary)
    (claim : MeteredRun (extended g send) P nfRun (Live.simTapeJoint law (2^20) r)
      (fun z => some (report z).pair) (2^96) D1Route.Concrete.auxiliary)
    (salts : MeteredRun (extended g send) P saltRun (Live.simTapeJoint law (2^20) r)
      (reduceSaltB3 ∘ j.history.ledger) (2^96) D1Route.Concrete.auxiliary)
    (opening : MeteredRun (extended g send) P openRun (Live.simTapeJoint law (2^20) r)
      (findOpening (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)) j.history
        (entries (extended g send) (rows g send menu) P validate unused))
      (2^96) D1Route.Concrete.auxiliary)
    (spent : MeteredRun (extended g send) P openRun (Live.simTapeJoint law (2^20) r)
      (Settlement.scan (extended g send)
        (recovery (extended g send) (batch (extended g send) P validate)) j.history)
      (2^96) D1Route.Concrete.auxiliary)
    (branches : MeteredRun (extended g send) P nodeRun (Live.simTapeJoint law (2^20) r)
      (nodePairs ∘ j.actions) (2^96) D1Route.Concrete.auxiliary true)
    (occupied : MeteredRun (extended g send) P pairRun (Live.simTapeJoint law (2^20) r)
      (pairs ∘ j.actions) (2^96) D1Route.Concrete.auxiliary)
    (vacant : MeteredRun (extended g send) P zeroRun (Live.simTapeJoint law (2^20) r)
      (zeros ∘ j.actions) (2^96) D1Route.Concrete.auxiliary) :
    let G := extended g send
    let B := batch G P validate
    let R := recovery G B
    let E := entries G (rows g send menu) P validate unused
    let A := Retry.experiment g menu normalised
    let actual := Live.jointCampaign law (labelled g menu)
    let left := (Live.jointCampaign law (Retry.real g menu)).map
      (transcript g send (openings g (walletOfAir g menu)))
    let right := (Live.jointCampaign law (Sample.sim g)).map (transcript g send (derived g))
    (∀ x o, o ∈ (A.real x).support →
      (plan G x).submit (projectView (label o)) = offers g send x o) ∧
    (∀ x t, t ∈ (simWorldLaw v2EquivF_comp (2^20) r).support →
      (allRows G (rows g send menu) P (x, t)).cost.total ≤ reserveExt) ∧
    (∀ z, R.ok z.1 z.2 → ∀ i, let v := view G R z
      g.accept v.1 ((plan G z.1).submit v i) →
      E.extractB3 z i ∈ (j.history.ledger z).spends ∧
      explains G (rows g send menu) P validate z i (E.extractB3 z i)) ∧
    mass actual (liftEvent (V := V) (unsound G R E)) ≤ min 1 (error (2^20) (2^96)) ∧
    Close left right (D (2^20) r) ∧
    ∀ test, |yes (left.bind test) - yes (right.bind test)| +
      mass actual (liftEvent (V := V) (Hist.failure G R E j report)) ≤
        limit level (2^20) (2^20) r (2^40) (2^96) D1Route.Concrete.auxiliary (2^20) reserveExt gap :=
 by
  intro G B R E A actual left right
  have result := joint g send menu normalised P validate E
    (bound G (rows g send menu) P validate unused) report law level gap le_rfl (by decide)
    (by
      change 2^96 + (D1Route.Concrete.auxiliary + reserveExt) + 52 < 2^128
      rw [reserveExt_eq]
      norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling])
    j complete meter proj shape data route nfRun saltRun openRun nodeRun pairRun zeroRun
    nfSecure saltSecure openSecure nodeCR pairCR
    serial claim salts opening spent branches occupied vacant
  exact ⟨result.1, result.2.1, fun z ok i acc =>
    ⟨(result.2.2.1 z ok i acc).1, tied G (rows g send menu) P validate unused z i ok acc⟩,
    result.2.2.2⟩

#print axioms limits_hist
#print axioms limits_ext
#print axioms joint
#print axioms joint96_ext
end V2Model.B3.Joint3
