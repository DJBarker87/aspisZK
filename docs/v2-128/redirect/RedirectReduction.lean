import Fresh
import Opening

noncomputable section
namespace V2.Redirect
open V2.Campaign V2.SimSound V2.Cost2 V2.Sound.Geom
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "E" => v2EquivF_comp

open V2.Cost V2.Cost.CostM V2.Cost3
variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment)
  (client : Client I V n Q) (submit : View I → Fin k → Offer)
local notation "μ" => simWorldLaw E n Q

/-- Compute one candidate per submission on a shared index. No honest
    opening, success flag or secret payment data enters this function. -/
def candidates (sw : Tape n Q) (i : Fin k) : Option Input20 :=
  ((runBatch (sim family client sw).tr_pure_final
    (submit (seen family client sw))).val i).map opening

def hit (sw : Tape n Q) :=
  ∃ j ∈ (seen family client sw).2, ∃ i x,
    candidates family client submit sw i = some x ∧ nf x = (family j).data.nullifier

def recoveredKey (w : HonestData family) (sw : Tape n Q) :=
  ∃ j ∈ (seen family client sw).2, ∃ i,
    candidates family client submit sw i = some (opening (w j).2.1.val)

def collision (w : HonestData family) (sw : Tape n Q) :=
  ∃ j ∈ (seen family client sw).2, ∃ i x,
    candidates family client submit sw i = some x ∧
    x ≠ opening (w j).2.1.val ∧ nf x = nf (opening (w j).2.1.val)

theorem splitHit (w : HonestData family) (sw : Tape n Q)
    (h : hit family client submit sw) :
    recoveredKey family client submit w sw ∨ collision family client submit w sw := by
  obtain ⟨j, hj, i, x, out, eq⟩ := h
  by_cases same : x = opening (w j).2.1.val
  · exact .inl ⟨j, hj, i, out.trans (congrArg some same)⟩
  · have hon : nf (opening (w j).2.1.val) = (family j).data.nullifier :=
      opened (s := (family j).data.toStatement) (D := (w j).1) (w j).2.1.property
    exact .inr ⟨j, hj, i, x, out, same, eq.trans hon.symm⟩

theorem diverted_hit (sw : Tape n Q)
    (h : diverted family client submit (target family) sw) : hit family client submit sw := by
  obtain ⟨ok, i, acc, fr, j, hj, _, _, same, _⟩ := h
  let v := seen family client sw
  let z := (sim family client sw).tr_pure_final
  have batch := ok 1 (by have := i.isLt; omega) (fun _ => submit v i) (fun _ => ⟨fr, acc⟩)
  obtain ⟨_, y, got, valid, _⟩ := batch.1 0
  have eq : (runBatch z (submit v)).val i = some y := by
    rw [runBatch, bind_val, tabM_val] at got ⊢
    exact got
  refine ⟨j, hj, i, opening y, ?_, (opened valid).trans same⟩
  exact congrArg (Option.map opening) eq

theorem residual_le (game : Tape n Q → Prop) :
    remainder family client submit (target family) game ≤ mass μ (hit family client submit) := by
  exact yes_pure_decide_le _ _ _ fun sw h => diverted_hit family client submit sw h.1

private theorem onSupport {A : Type} (law : PMF A) (B C : A → Prop)
    (sub : ∀ a ∈ law.support, B a → C a) : mass law B ≤ mass law C := by
  unfold V2.Campaign.mass yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_le_tsum
  intro a
  by_cases nz : law a = 0
  · simp [nz]
  by_cases b : B a
  · simp [b, sub a nz b]
  · simp [b]


/-- Apply the scaled simulation once to the union of failure and redirect.
    Every successful extraction of a redirect opens a disclosed nullifier. -/
theorem campaign (w : HonestData family) (active : I → ActiveFn)
    (honest : RealWitnesses E family w active) (geom : ∀ i, (w i).1 = v2Geometry) :
    mass (realView family client w) (lossEvent family client submit (target family) w) ≤
      min 1 (overhead n Q + mass μ (hit family client submit)) := by
  refine le_min (yes_le_one _) ?_
  refine (simulate family client k w active honest _).trans ?_
  rw [add_comm (overhead n Q)]
  refine add_le_add_left (onSupport _ _ _ ?_) _
  intro sw hs h
  exact diverted_hit family client submit sw ⟨h.2, h.1.resolve_left fun no => no
    ⟨replayValid family submit w geom _, sw, hs, rfl, h.2⟩⟩

theorem destination (w : HonestData family) (active : I → ActiveFn)
    (honest : RealWitnesses E family w active) (geom : ∀ i, (w i).1 = v2Geometry) :
    mass (realView family client w) (attempt family submit Q) ≤
      min 1 (overhead n Q + (mass μ (recoveredKey family client submit w) +
        mass μ (collision family client submit w))) := by
  refine le_trans ?_ ((campaign family client submit w active honest geom).trans
    (min_le_min le_rfl (add_le_add_right
      (splitMass _ _ _ _ (splitHit family client submit w)) _)))
  exact yes_pure_decide_le _ _ _ fun _ h => .inr (toCampaign family submit h)

#print axioms diverted_hit
#print axioms residual_le
#print axioms campaign
#print axioms destination
end V2.Redirect
