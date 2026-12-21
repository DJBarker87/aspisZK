import SharedExecution
noncomputable section
namespace V2.Campaign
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

open V2.Refine V2.Refine.Fwd8 V2.Refine.OnlineProof V2.Redirect V2.Cost2.Security

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment) (client : Client I V n Q)
local notation "E" => v2EquivF_comp
local notation "T" => Q + 1124*n

private theorem restrictMass {A : Type} (μ : PMF A) (B C : A → Prop)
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

/-- One tape for the whole campaign, including retrospectively chosen
batches of translated PIN-3 calls. -/
def realized (k : ℕ) (v : View I) :=
  ∃ sw ∈ (simWorldLaw E n Q).support, seen family client sw = v ∧
    Pin3.batchOK family client k sw ∧ executions family client k sw

theorem simulate_executions (res : ExactReservations) (k : ℕ) (w : HonestData family)
    (active : I → ActiveFn) (honest : RealWitnesses E family w active) (P : View I → Prop) :
    mass (realView family client w) P ≤ mass (simWorldLaw E n Q)
      (fun sw => P (seen family client sw) ∧ Pin3.batchOK family client k sw ∧
        executions family client k sw) + overhead n Q := by
  refine (coupled_pin3 family client w active honest P).trans (add_le_add_left ?_ _)
  apply restrictMass
  rintro sw _ ⟨p,avoid,complete⟩
  exact ⟨p, Pin3.allBatches family client k sw avoid complete,
    on_shared_tape family client res sw avoid complete⟩

theorem emitted_interleaved (res : ExactReservations) (k : ℕ) (w : HonestData family)
    (active : I → ActiveFn) (honest : RealWitnesses E family w active) :
    mass (realView family client w) (fun v => ¬ realized family client k v) ≤
      min 1 (overhead n Q) := by
  refine le_min (yes_le_one _) ?_
  refine (simulate_executions family client res k w active honest _).trans ?_
  apply add_le_of_nonpos_left
  rw [← show mass (simWorldLaw E n Q) (fun _ => False) = 0 by simp [mass, yes, PMF.map_apply]]
  apply restrictMass
  exact fun sw hs h => h.1 ⟨sw, hs, rfl, h.2⟩

theorem realized_valid (w : HonestData family) (geom : ∀ i, (w i).1 = v2Geometry)
    (extra : ∀ i, V2Model.Pin3TraceExtra (family i).data.toStatement (w i).2.1.val)
    {v : View I} (ok : realized family client k v) (positive : 1 ≤ k)
    {c : Call} (run : scheduled (Pin3Wire.mapTrace v.1) c) :
    ∃ y, V2Model.Pin3AirRelation c.pay.toStatement v2Geometry y := by
  by_cases fr : newInput family v c
  · obtain ⟨sw,_,eq,_,exec⟩ := ok
    obtain ⟨b,same,all,_⟩ := exec 1 positive (fun _ => c) (fun _ => by rw [eq]; exact ⟨run,fr⟩)
    obtain ⟨_,y,_,valid,_⟩ := all 0
    rw [← (same 0).1]
    exact ⟨y,valid⟩
  by_contra no
  apply fr
  intro j hj eq
  apply no
  have hv := (Payment.validated c.pay _).mp run.1
  have normal := normStmt_eq_of_publicBytes_eq (v₁ := c.env) (v₂ := (family j).envelope)
    hv.1 (family j).valid eq
  have er : Payment.relation c.pay.toStatement v2Geometry =
      Payment.relation (family j).data.toStatement v2Geometry :=
    (relation_normStmt _ _).symm.trans ((congrArg (fun s => Payment.relation s v2Geometry) normal).trans
      (relation_normStmt _ _))
  have tr := congrArg Payment.Statement.transfer normal
  refine ⟨(w j).2.1.val, ?_, Pin3.transport (s := c.pay.toStatement) (t := (family j).data.toStatement) tr (extra j)⟩
  rw [er, ← geom j]
  exact (w j).2.1.property

variable (submit : View I → Fin k → Offer) (target : I → Offer → Prop)

/-- Remainder of PIN-3 redirected executions outside the specified fixed-permutation game. -/
def pin3Remainder (game : Tape n Q → Prop) :=
  mass (simWorldLaw E n Q) (fun sw => Pin3.diverted family client submit target sw ∧ ¬ game sw)

/-- Strengthen the PIN-3 campaign loss event and the simulator test with the
translated PIN-3 runs on the same tape. -/
theorem sound_interleaved (res : ExactReservations) (w : HonestData family) (active : I → ActiveFn)
    (honest : RealWitnesses E family w active) (geom : ∀ i, (w i).1 = v2Geometry)
    (extra : ∀ i, V2Model.Pin3TraceExtra (family i).data.toStatement (w i).2.1.val)
    (U h : ℕ) (game : Tape n Q → Prop)
    (poseidon : mass (simWorldLaw E n Q) game ≤ (poseidonBound (work n Q k U) h : ℝ)) :
    let err := budget n Q k U h + pin3Remainder family client submit target game
    (mass (realView family client w) (fun v => Pin3.lossEvent family client submit target w v ∨
      ¬ realized family client k v) ≤ min 1 err) ∧
    (∀ P : View I → Prop, mass (realView family client w) P ≤
      mass (simWorldLaw E n Q) (fun sw => P (seen family client sw) ∧
        Pin3.batchOK family client k sw ∧ executions family client k sw ∧
        ¬ Pin3.redirect (Q := Q) family submit target (seen family client sw)) + err) := by
  let μ := simWorldLaw E n Q
  let bad := Pin3.diverted family client submit target
  have cap : mass μ bad ≤ (poseidonBound (work n Q k U) h : ℝ) +
      pin3Remainder family client submit target game :=
    (splitMass μ bad game (fun sw => bad sw ∧ ¬ game sw)
      (fun sw hb => or_iff_not_imp_left.mpr fun hg => ⟨hb,hg⟩)).trans (add_le_add_left poseidon _)
  constructor
  · refine le_min (yes_le_one _) ?_
    refine (simulate_executions family client res k w active honest _).trans ?_
    refine (add_le_add_left (le_trans (restrictMass μ _ bad ?_) cap) _).trans_eq ?_
    · rintro sw hs ⟨badView,batches,runs⟩
      have loss := badView.resolve_right (fun no => no ⟨sw,hs,rfl,batches,runs⟩)
      exact ⟨batches, loss.resolve_left (fun no => no
        ⟨Pin3.replayValid family submit w geom extra _, sw, hs, rfl, batches⟩)⟩
    · unfold budget; ring
  · intro P
    refine (simulate_executions family client res k w active honest P).trans ?_
    have hsplit := splitMass μ
      (fun sw => P (seen family client sw) ∧ Pin3.batchOK family client k sw ∧ executions family client k sw)
      (fun sw => P (seen family client sw) ∧ Pin3.batchOK family client k sw ∧ executions family client k sw ∧
        ¬ Pin3.redirect (Q := Q) family submit target (seen family client sw)) bad
      (fun sw hs => or_iff_not_imp_right.mpr fun hb =>
        ⟨hs.1, hs.2.1, hs.2.2, fun hr => hb ⟨hs.2.1,hr⟩⟩)
    refine (add_le_add_left (hsplit.trans (add_le_add_right cap _)) _).trans_eq ?_
    unfold budget μ
    ring

#print axioms emitted_interleaved
#print axioms realized_valid
#print axioms sound_interleaved
end V2.Campaign
