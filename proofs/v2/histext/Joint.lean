import histext.Reduction
import histext.Entries
import histext.Oracle

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Together V2.Cost2
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted

/-- The final node test recomputes two witnessed children and two paths
of length 23. The pair and empty-position tests need six and three calls. -/
def treeCost (level t : ℕ) :=
  capped level (t+52) + (capped level (t+6) + capped level (t+3))

theorem treeBound {Ω : Type} {k Q u : ℕ} (level : ℕ) (μ : PMF Ω) (xs : Ω → List Action)
    (nodeRun : Runs Ω Comparison k) (pairRun : Runs Ω (Child × Child) k)
    (zeroRun : Runs Ω Child k)
    (nodeCR : CR nodeRun Comparison.node 52 (capped level))
    (pairCR : PairAssumptions pairRun zeroRun (capped level) (capped level))
    (branches : Costed nodeRun μ (nodes ∘ xs) Q u)
    (occupied : Costed pairRun μ (pairs ∘ xs) Q u)
    (vacant : Costed zeroRun μ (zeros ∘ xs) Q u) :
    mass μ (breaks ∘ xs) ≤ treeCost level (Q+u) := by
  exact (union μ (success (nodes ∘ xs) Comparison.node) _).trans
    (add_le_add (budget nodeCR branches)
      ((union μ (success (pairs ∘ xs) PairLeafCR) (success (zeros ∘ xs) PairLeafZeroPreimage)).trans
        (add_le_add (budget pairCR.collision occupied) (budget pairCR.preimage vacant))))

local notation "N" => (2^20 : ℕ)
local notation "Q" => (2^96 : ℕ)
local notation "K" => (2^40 : ℕ)
local notation "U" => D1Route.Concrete.auxiliary

def reserve := work (Q+1124*N) K + K * (N*6112+2)

def recorded {Ω α : Type} (steps : Ω → ℕ) (E : Runs Ω α K) (μ : PMF Ω)
    (a : Ω → Option α) (q u : ℕ) :=
  ∃ log, E μ a log ∧ ∀ z, V2Model.Work.charge (log z).caller ≤ q ∧
    V2Model.Work.charge (log z).extra ≤ u ∧ V2Model.Work.charge (log z).batch ≤ steps z

theorem furnish {Ω α : Type} {steps : Ω → ℕ} {E : Runs Ω α K} {μ : PMF Ω}
    {a : Ω → Option α} {q u : ℕ} (size : ∀ z, steps z ≤ reserve)
    (run : recorded steps E μ a q u) : Costed E μ a q (u+reserve) := by
  obtain ⟨log,admissible,paid⟩ := run
  exact ⟨log,admissible,fun z => ⟨(paid z).1,
    Nat.add_le_add (paid z).2.1 ((paid z).2.2.trans (size z))⟩⟩

def limit (level extra : ℕ) (gap : ℝ) :=
  D N Q + min 1 (error N Q + keyCost (N+5*N) N K (Q+(U+reserve)) 6 +
    searches (design level) (Q+(U+reserve)) + gap + treeCost level (Q+(extra+reserve)))

variable {I V : Type} {r : ℕ} (g : Game d1 I V N N r K) (send : Submit g)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (P : ReplayLog (I × Option V) V N r K)
    (validate : ∀ tr a, g.accept tr a → V2.Sound.IOP.Payment.validPublic a.pay)
    (unused : SpendEntryB3)
    (report : Sample N N r → Claim) (law : PMF (Keys N))
local notation "A" => Retry.experiment g menu normalised
local notation "G" => extended g send
local notation "B" => batch G P validate
local notation "R" => recovery G B
local notation "E" => entries G (rows g send menu) P validate unused
local notation "μ" => Live.simTapeJoint law N r
def steps (z : Sample N N r) :=
  let b := plan G z.1
  (Pin3.runBatch (P.trace b z.2) (b.submit (P.observe b z.2))).cost.total + K*(N*6112+2)
local notation "W" => steps g send P
local notation "actual" => Live.jointCampaign law (labelled g menu)

set_option maxHeartbeats 800000 in
theorem joint96 {S O : Type} [Fintype S] (level extra : ℕ) (gap : ℝ)
    (j : Journal G R E)
    (complete : Complete G R j.history)
    (meter : Meter g A law Q)
    (proj : compareViews g send R (replayLoss N r))
    (shape : ∀ x t, t ∈ (simWorldLaw v2EquivF_comp N r).support →
      (P.observe (plan G x) t).2.length = N)
    (data : ReplayInputs G P)
    (route : Route μ (answers G R) S O N (Q+(U+reserve)) gap)
    (nfRun : Runs (Sample N N r) NullifierPair K)
    (saltRun : Runs (Sample N N r) (Tag × Tag) K)
    (openRun : Runs (Sample N N r) (Opening × Opening) K)
    (nfSecure : CR nfRun NullifierHashCR_24 4 (capped level))
    (saltSecure : CR saltRun (SaltFamilyCR_24 d1) 6 (capped level))
    (openSecure : CR openRun Opening.collide 6 (capped level))
    (serial : recorded W nfRun μ (Redirect3.collision ∘ inputs G R) Q U)
    (claim : recorded W nfRun μ (fun z => some (report z).pair) Q U)
    (salts : recorded W saltRun μ (reduceSaltB3 ∘ j.history.ledger) Q U)
    (opening : recorded W openRun μ (findOpening G R j.history E) Q U)
    (spent : recorded W openRun μ (Settlement.scan G R j.history) Q U)
    (nodeRun : Runs (Sample N N r) Comparison K)
    (pairRun : Runs (Sample N N r) (Child × Child) K)
    (zeroRun : Runs (Sample N N r) Child K)
    (nodeCR : CR nodeRun Comparison.node 52 (capped level))
    (pairCR : PairAssumptions pairRun zeroRun (capped level) (capped level))
    (branches : recorded W nodeRun μ (nodes ∘ j.actions) Q extra)
    (occupied : recorded W pairRun μ (pairs ∘ j.actions) Q extra)
    (vacant : recorded W zeroRun μ (zeros ∘ j.actions) Q extra) :
    let left := (Live.jointCampaign law (Retry.real g menu)).map
      (transcript g send (openings g (walletOfAir g menu)))
    let right := (Live.jointCampaign law (Sample.sim g)).map (transcript g send (derived g))
    (∀ x o, o ∈ ((A).real x).support →
      (plan G x).submit (projectView (label o)) = offers g send x o) ∧
    (∀ x t, let b := plan G x
      (Pin3.runBatch (P.trace b t) (b.submit (P.observe b t))).cost.total ≤
        468396896893198269258311244185600) ∧
    (∀ x t, t ∈ (simWorldLaw v2EquivF_comp N r).support →
      (allRows G (rows g send menu) P (x,t)).cost.total ≤ 468396896900244925496667316158464) ∧
    (∀ z, (R).ok z.1 z.2 → ∀ i, let v := view G R z
      g.accept v.1 ((plan G z.1).submit v i) →
      (E).extractB3 z i ∈ (j.history.ledger z).spends ∧
      explains G (rows g send menu) P validate z i ((E).extractB3 z i)) ∧
    mass actual (liftEvent (V := V) (unsound G R E)) ≤ min 1 (error N Q) ∧
    Close left right (D N r) ∧
    ∀ test, |yes (left.bind test) - yes (right.bind test)| +
      mass actual (liftEvent (V := V) (failure G R E j report)) ≤ limit level extra gap := by
  intro left right
  have hr := reads g A law meter
  have exception := exceptionBound G P data hr
  have len (x : Keys N) (t : Live.Tape N r) : (P.trace (plan G x) t).length ≤ Q+1124*N :=
    (traceLength G P data x t).trans_le (Nat.add_le_add_right hr _)
  have size (z : Sample N N r) : W z ≤ reserve :=
    Nat.add_le_add_right (cost P _ _ (len z.1 z.2)) _
  have sim := transport g send menu normalised law R meter proj exception
  have pub : BoundEntries G R E :=
    bound G (rows g send menu) P validate unused
  have priv := privacy g send menu normalised law meter le_rfl
  refine ⟨realOffers g send menu normalised (by decide),
    fun x t => (cost P _ _ (len x t)).trans_eq work96,?_,
    fun z ok i acc => ⟨j.settled z ok i acc,tied G (rows g send menu) P validate unused z i ok acc⟩,
    soundness G R E law _ sim pub,priv,fun test => ?_⟩
  · intro x t ht
    have count : (P.observe (plan G x) t).2.length = N := shape x t ht
    have le := charged G (rows g send menu) P (x,t) (len x t)
    dsimp only at le
    rw [count,work96] at le
    exact le
  have h4 : capped level (Q+(U+reserve)+4) = birthday level (Q+(U+reserve)+4) := ite_eq_left (by decide)
  have h6 : capped level (Q+(U+reserve)+6) = birthday level (Q+(U+reserve)+6) := ite_eq_left (by decide)
  refine add_le_add ((priv test).trans (monotone le_rfl (reads g A law meter))) ?_
  refine total G R E j report law _ sim complete pub (c := design level) (m := N)
    (charge _ _ route) ((budget nfSecure (furnish size serial)).trans_eq h4)
    ((budget saltSecure (furnish size salts)).trans_eq h6) ((budget openSecure (furnish size opening)).trans_eq h6)
    ?_ ((budget openSecure (furnish size spent)).trans_eq h6)
    (treeBound level μ j.actions nodeRun pairRun zeroRun nodeCR pairCR (furnish size branches)
      (furnish size occupied) (furnish size vacant))
  exact (yes_pure_decide_le _ _ _ (fun z hit => ⟨_,rfl,hit⟩)).trans
    ((budget nfSecure (furnish size claim)).trans_eq h4)

#print axioms furnish
#print axioms treeBound
#print axioms joint96
end V2Model.B3.Hist
