import Simulation
import PrefixBound
import Cost2.Security

noncomputable section
namespace V2.Campaign
open V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.SimSound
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


local notation "e₀" => v2EquivF_comp
abbrev HonestData {I : Type} (family : I → PublicPayment) :=
  ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i))

/-- Q already includes verification. Charge the actual calls on each attempt,
    including rejected prefixes. Any other calls contribute to outside. -/
def charged {k : ℕ} (Q outside : ℕ) (calls : Fin k → ℕ) :=
  (∀ i, calls i ≤ 1369) ∧ outside + ∑ i, calls i ≤ Q

/-- The example budgets reserve the whole allowance for every submission. -/
theorem charge_reservations {k Q outside : ℕ} (room : outside + 1369 * k ≤ Q) :
    charged Q outside (fun _ : Fin k => 1369) := by
  exact ⟨fun _ => le_rfl, by simpa [Nat.mul_comm] using room⟩

theorem charge_prefixes {k Q outside : ℕ} (runs : Fin k → Meter.Prefix)
    (room : outside + 1369 * k ≤ Q) :
    charged Q outside (fun i => (runs i).reads.length) := by
  have h := fun i => Meter.prefix_bound (runs i).run
  refine ⟨h, le_trans (Nat.add_le_add_left (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => h i)) outside) ?_⟩
  simpa [Nat.mul_comm] using room

def work (n Q k U : ℕ) := U + 5912 * (Q + 1124 * n) + 99014419355 * k
def budget (n Q k U h : ℕ) : ℝ :=
  overhead n Q + (poseidonBound (work n Q k U) h : ℝ)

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
    ∃ j ∈ v.2, Valid (Payment.relation (submit v i).pay.toStatement v2Geometry) (w j).2.1.val

theorem replayValid (w : HonestData family) (geom : ∀ i, (w i).1 = v2Geometry)
    (v : View I) : replays (Q := Q) family submit w v := by
  intro i accepted notFresh
  by_contra no
  apply notFresh
  intro j hj same
  apply no
  refine ⟨j, hj, ?_⟩
  have hv := (Payment.validated (submit v i).pay _).mp accepted.1
  have eq := normStmt_eq_of_publicBytes_eq (v₁ := (submit v i).env) (v₂ := (family j).envelope) hv.1 (family j).valid same
  have er : Payment.relation (submit v i).pay.toStatement v2Geometry =
      Payment.relation (family j).data.toStatement v2Geometry :=
    (relation_normStmt _ _).symm.trans ((congrArg (fun s => Payment.relation s v2Geometry) eq).trans
      (relation_normStmt _ _))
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
    ∃ y, Valid (Payment.relation (submit v i).pay.toStatement v2Geometry) y := by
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

/-- The part of successful extraction on redirected inputs outside the
    specified fixed-permutation games. -/
def remainder (game : Tape n Q → Prop) :=
  mass (simWorldLaw e₀ n Q) (fun sw => diverted family client submit target sw ∧ ¬ game sw)

private theorem onSupport {A : Type} (μ : PMF A) (B C : A → Prop)
    (sub : ∀ a ∈ μ.support, B a → C a) : mass μ B ≤ mass μ C := by
  unfold mass yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_le_tsum
  intro a
  by_cases nz : μ a = 0
  · simp [nz]
  by_cases b : B a
  · simp [b, sub a nz b]
  · simp [b]

theorem sound (w : HonestData family) (active : I → ActiveFn)
    (honest : RealWitnesses e₀ family w active) (geom : ∀ i, (w i).1 = v2Geometry)
    (U h : ℕ) (game : Tape n Q → Prop)
    (poseidon : mass (simWorldLaw e₀ n Q) game ≤ (poseidonBound (work n Q k U) h : ℝ)) :
    let err := budget n Q k U h + remainder family client submit target game
    (mass (realView family client w) (lossEvent family client submit target w) ≤ min 1 err) ∧
    (mass (realView family client w) (fun v => ¬ explained family client submit w v) ≤
      min 1 (overhead n Q)) ∧
    (∀ P : View I → Prop, mass (realView family client w) P ≤
      mass (simWorldLaw e₀ n Q) (fun sw => P (seen family client sw) ∧
        batchOK family client k sw ∧ ¬ redirect (Q := Q) family submit target (seen family client sw)) +
        err) := by
  let μ := simWorldLaw e₀ n Q
  let bad := diverted family client submit target
  have cap : mass μ bad ≤ (poseidonBound (work n Q k U) h : ℝ) +
      remainder family client submit target game :=
    (splitMass μ bad game (fun sw => bad sw ∧ ¬ game sw)
      (fun sw hb => or_iff_not_imp_left.mpr fun hg => ⟨hb,hg⟩)).trans (add_le_add_left poseidon _)
  constructor
  · refine le_min (yes_le_one _) ?_
    refine (simulate family client k w active honest _).trans ?_
    have sub : mass μ (fun sw => lossEvent family client submit target w (seen family client sw) ∧
        batchOK family client k sw) ≤ mass μ bad := by
      refine onSupport μ _ _ ?_
      intro sw hs hsw
      exact ⟨hsw.2, hsw.1.resolve_left (fun no => no
        ⟨replayValid family submit w geom _, sw, hs, rfl, hsw.2⟩)⟩
    unfold budget
    exact (add_le_add_left (sub.trans cap) _).trans_eq (by ring)
  constructor
  · refine le_min (yes_le_one _) ?_
    refine (simulate family client k w active honest _).trans ?_
    have sub : mass μ (fun sw => ¬ explained family client submit w (seen family client sw) ∧
        batchOK family client k sw) ≤ mass μ (fun _ => False) := by
      refine onSupport μ _ _ ?_
      exact fun sw hs hsw => hsw.1 ⟨replayValid family submit w geom _, sw, hs, rfl, hsw.2⟩
    have zero : mass μ (fun _ => False) = 0 := by simp [mass, yes, PMF.map_apply]
    rw [zero] at sub
    exact (add_le_add_left sub _).trans_eq (zero_add _)
  · intro P
    refine (simulate family client k w active honest P).trans ?_
    have hsplit := splitMass μ
      (fun sw => P (seen family client sw) ∧ batchOK family client k sw)
      (fun sw => P (seen family client sw) ∧ batchOK family client k sw ∧
        ¬ redirect (Q := Q) family submit target (seen family client sw)) bad
      (fun sw hs => or_iff_not_imp_right.mpr fun hb =>
        ⟨hs.1, hs.2, fun hr => hb ⟨hs.2,hr⟩⟩)
    refine (add_le_add_left (hsplit.trans (add_le_add_right cap _)) _).trans_eq ?_
    unfold budget μ
    ring

#print axioms explained_valid
#print axioms charge_prefixes
#print axioms sound
end V2.Campaign
