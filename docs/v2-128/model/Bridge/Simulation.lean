import Campaign
import model.Bridge.Batch

/- The PMF calculation follows Priv.P16.SimSound, with a single failure event
   for the entire grouped log. The test may inspect the whole observed trace. -/
noncomputable section
namespace V2.Campaign.Pin3
open V2.SimSound V2.Cost2 V2.Sound.Geom V2.Sound.GeomDec
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
variable {I V : Type} {n Q : ℕ} (family : I → PublicPayment)
  (client : Client I V n Q)
local notation "e₀" => v2EquivF_comp
local notation "T" => Q + 1124 * n

def batchOK (k : ℕ) (sw : Tape n Q) :=
  ∀ j ≤ k, ∀ b : Fin j → Offer,
    (∀ i, fresh family (seen family client sw) (b i) ∧
      accepts Q (seen family client sw).1 (b i)) →
    recovered T (sim family client sw).tr_pure_final b

def missing (sw : Tape n Q) :=
  ¬ covered (simUser e₀ family client sw.1) T (byteRun (simUser e₀ family client sw.1) T [] sw.2)

theorem allBatches (k : ℕ) (sw : Tape n Q)
    (htx : ¬ TxDigestHit (sim family client sw).toSimState)
    (hc : ¬ missing family client sw) : batchOK family client k sw := by
  have eq : (sim family client sw).tr_pure_final =
      byteRun (simUser e₀ family client sw.1) T [] sw.2 :=
    execSim_tr_pure_eq_byteRun e₀ family client sw.1 sw.2
  have clean : covered (simUser e₀ family client sw.1) T (sim family client sw).tr_pure_final := by
    rw [eq]; exact Classical.byContradiction hc
  have sep : separated (sim family client sw).tr_pure_final := by
    obtain ⟨g, ⟨v⟩, hg⟩ := clean
    exact clean_separated v (RO.unmarked hg)
  have cons : ∀ k d d', (k,d) ∈ (sim family client sw).tr_pure_final →
      (k,d') ∈ (sim family client sw).tr_pure_final → d = d' := by
    rw [eq]; exact byteRun_consistent _ _ _
  intro j _ b hb
  refine recoverBatch clean b fun i => ?_
  refine ⟨?_, (hb i).2.2⟩
  exact acceptedAt_transfer family e₀ v2Geometry v2Packing_comp v2ScaledLayout
    (execSim_invariants e₀ family client sw.1 sw.2) cons htx sep (hb i).1 (hb i).2.1

theorem missingMass :
    mass (simWorldLaw e₀ n Q) (missing family client) ≤ oracleCost T := by
  unfold mass simWorldLaw
  rw [PMF.map_bind]
  have pos : 0 ≤ oracleCost T := by
    have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
    have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
    have hj : (0 : ℚ) ≤ J T := by unfold J; positivity
    unfold oracleCost
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr)))
      (Rat.cast_nonneg.mpr hj)
  refine yes_bind_le (simTapeLaw e₀ n) _ _ pos fun ω _ => ?_
  rw [PMF.map_comp]
  change mass (uniformOfFintype (Words T)) (fun w =>
    ¬ covered (simUser e₀ family client ω) T (byteRun (simUser e₀ family client ω) T [] w)) ≤ _
  unfold mass
  rw [yes_map_bool_eq_chance, ← prob_eq_chance]
  unfold oracleCost
  exact_mod_cast missing_le (simUser e₀ family client ω) T


open V2Model
theorem transport {s t : Payment.Statement} {a : Witness M}
    (eq : s.transfer = t.transfer) (h : Pin3TraceExtra t a) : Pin3TraceExtra s a := by
  obtain ⟨u,v,w,x,y,z,i,j⟩ := h
  exact ⟨u,v,fun ht => w (eq.symm.trans ht),fun ht => x (eq.symm.trans ht),y,z,i,j⟩

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment)
  (client : Client I V n Q) (submit : View I → Fin k → Offer)
  (target : I → Offer → Prop)

def redirect (Q : ℕ) (v : View I) : Prop :=
  ∃ i, accepts Q v.1 (submit v i) ∧ fresh family v (submit v i) ∧
    ∃ j ∈ v.2, target j (submit v i)

/-- A repeat of honest public bytes has the original witness, even if some
    unused fields differ. -/
def replays (Q : ℕ) (w : HonestData family) (v : View I) :=
  ∀ i, accepts Q v.1 (submit v i) → ¬ fresh family v (submit v i) →
    ∃ j ∈ v.2, Pin3AirRelation (submit v i).pay.toStatement v2Geometry (w j).2.1.val

theorem replayValid (w : HonestData family) (geom : ∀ i, (w i).1 = v2Geometry)
    (extra : ∀ i, Pin3TraceExtra (family i).data.toStatement (w i).2.1.val)
    (v : View I) : replays (Q := Q) family submit w v := by
  intro i accepted notFresh
  by_contra no
  apply notFresh
  intro j hj same
  apply no
  refine ⟨j, hj, ?_⟩
  have hv := (Payment.validated (submit v i).pay _).mp accepted.1.1
  have eq := normStmt_eq_of_publicBytes_eq (v₁ := (submit v i).env) (v₂ := (family j).envelope) hv.1 (family j).valid same
  have er : Payment.relation (submit v i).pay.toStatement v2Geometry =
      Payment.relation (family j).data.toStatement v2Geometry :=
    (relation_normStmt _ _).symm.trans ((congrArg (fun s => Payment.relation s v2Geometry) eq).trans
      (relation_normStmt _ _))
  have tr := congrArg Payment.Statement.transfer eq
  refine ⟨?_, transport (s := (submit v i).pay.toStatement) (t := (family j).data.toStatement) tr (extra j)⟩
  rw [er]
  have val : Valid (Payment.relation (family j).data.toStatement (w j).1) (w j).2.1.val :=
    (w j).2.1.property
  exact (congrArg (fun d => Valid (Payment.relation (family j).data.toStatement d) (w j).2.1.val) (geom j)).mp val

/-- The same simulator tape must explain the whole view, including every
    fresh accepted batch of size at most k. -/
def explained (w : HonestData family) (v : View I) :=
  replays (Q := Q) family submit w v ∧
  ∃ sw : Tape n Q, sw ∈ (simWorldLaw e₀ n Q).support ∧
    seen family client sw = v ∧ batchOK family client k sw

theorem explained_valid (w : HonestData family) (v : View I)
    (ok : explained family client submit w v) (i : Fin k)
    (acc : accepts Q v.1 (submit v i)) :
    ∃ y, Pin3AirRelation (submit v i).pay.toStatement v2Geometry y := by
  by_cases fr : fresh family v (submit v i)
  · obtain ⟨_, sw, _, same, batches⟩ := ok
    have got := batches 1 (by have := i.isLt; omega) (fun _ => submit v i)
      (fun _ => by rw [same]; exact ⟨fr, acc⟩)
    obtain ⟨allValid,_⟩ := got
    obtain ⟨_, y, _, valid, _⟩ := allValid 0
    exact ⟨y,valid⟩
  · obtain ⟨j, _, hj⟩ := ok.1 i acc fr
    exact ⟨_,hj⟩

def lossEvent (w : HonestData family) (v : View I) :=
  ¬ explained family client submit w v ∨ redirect (Q := Q) family submit target v

def diverted (sw : Tape n Q) :=
  batchOK family client k sw ∧ redirect (Q := Q) family submit target (seen family client sw)


#print axioms allBatches
#print axioms replayValid
end V2.Campaign.Pin3
