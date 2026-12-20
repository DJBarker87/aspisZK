import RedirectReduction
import Positive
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


theorem losses (n Q : ℕ) :
    simSoundBound n Q Q 0 0 =
      overhead n Q + ((Q : ℝ) + 1124 * (n : ℝ)) ^ 2 / (radix : ℝ) := by
  unfold overhead oracleCost simSoundBound
  exact add_right_comm _ _ _

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment)
  (client : Client I V n Q) (submit : View I → Fin k → Offer)
local notation "μ" => simWorldLaw E n Q

theorem sound (w : HonestData family) (active : I → ActiveFn)
    (honest : RealWitnesses E family w active) (geom : ∀ i, (w i).1 = v2Geometry) :
    let err := overhead n Q + mass μ (hit family client submit)
    (mass (realView family client w) (lossEvent family client submit (target family) w) ≤ min 1 err) ∧
    (mass (realView family client w) (fun v => ¬ explained family client submit w v) ≤
      min 1 (overhead n Q)) ∧
    (∀ P : View I → Prop, mass (realView family client w) P ≤
      mass μ (fun sw => P (seen family client sw) ∧ batchOK family client k sw ∧
        ¬ redirect (Q := Q) family submit (target family) (seen family client sw)) + err) := by
  refine ⟨campaign family client submit w active honest geom, ?_, ?_⟩
  · exact (V2.Campaign.sound family client submit (target family) w active honest geom
      0 0 (fun _ => False) (Checks.noViolation _ _ _ _)).2.1
  · intro P
    refine (simulate family client k w active honest P).trans ?_
    have h := splitMass μ
      (fun sw => P (seen family client sw) ∧ batchOK family client k sw)
      (fun sw => P (seen family client sw) ∧ batchOK family client k sw ∧
        ¬ redirect (Q := Q) family submit (target family) (seen family client sw))
      (hit family client submit)
      (fun sw hs => or_iff_not_imp_right.mpr fun no =>
        ⟨hs.1, hs.2, fun hr => no (diverted_hit family client submit sw ⟨hs.2,hr⟩)⟩)
    exact (add_le_add_left h _).trans_eq (by rw [add_assoc, add_comm _ (overhead n Q)])

theorem positiveAcceptance (w : HonestData family) (i : I) (m : ℕ) (ks : List Bytes)
    (H : Bytes → Digest) (a : Offer) (ok : accepts ks.length (logOf H ks) a) :
    0 < mass (realView family (requests i ks m) w) (fun v => accepts ks.length v.1 a) :=
  positive family w ks i m H _ ok

#print axioms losses
#print axioms sound
#print axioms positiveAcceptance
end V2.Redirect
