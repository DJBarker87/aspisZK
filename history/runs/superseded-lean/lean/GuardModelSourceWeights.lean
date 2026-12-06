import GuardModelPowerDegree
import GuardModelPolynomialClosure
import GuardModelDefs
import GuardBridgeEarlyMGTable

/-! G1 source-fixed A-lane weight installation. It specializes the arbitrary
model template; it does not identify a native routine. The other lanes keep
the template weights. Source: state_only_hiding.rs at c88da9f6fbd, exponent
schedules 391–397, tower basis 535–559, public mask factors 560–610.
The retained sibling weights define M/G; D has zero mask weight and its
separate extraL contribution. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
attribute [local instance] Classical.propDecidable Classical.decEq
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyWeightTable
open PTOP.GuardBridgeEarlyMGTable PTOP.GuardBridgeEarlyMGActual3

 def sourceAWeights : (Fin 29 → List QM31 → QM31) := weights tower

 def installAWeights {Ch : Type} (c : Public Ch) : Public Ch :=
  {c with w := fun lane => if aLane lane then sourceAWeights lane else c.w lane}

 theorem installed_m {Ch : Type} (c : Public Ch) (j : Fin 10) :
    (installAWeights c).w (mLane j) = mWeight tower j := by
  have ha : aLane (mLane j) := by left; dsimp [mLane]; omega
  simp only [installAWeights,if_pos ha,sourceAWeights,weights_m]

 theorem installed_g {Ch : Type} (c : Public Ch) :
    (installAWeights c).w 27 = (gWeight : List QM31 → QM31) := by
  simp [installAWeights,aLane,sourceAWeights,weights_g]

 theorem installed_d {Ch : Type} (c : Public Ch) :
    (installAWeights c).w 28 = fun _ => 0 := by
  simp [installAWeights,aLane,sourceAWeights,weights]

 theorem installed_alpha {Ch : Type} (c : Public Ch) :
    (installAWeights c).alpha=c.alpha := rfl

 theorem mask_unit_local {F : Type*} [Field F] {n : Nat}
    (w : Fin 29 → List F → F) (lane : Fin 29) (row : Fin n → Bool) (v : F) :
    (fun x => mask w (Pi.single lane (Pi.single row v)) x) =
      (fun x => mask (fun _ => w lane) (Pi.single lane (Pi.single row v)) x) := by
  funext x
  simp only [PTOP.GuardBridgeEarlyDelta2.mask_single]

 theorem sourceA_unit_prefixDegree (lane : Fin 29) (row : Fin 10 → Bool) (v : QM31) :
    PrefixDegree 10 (fun x => mask sourceAWeights
      (Pi.single lane (Pi.single row v)) x) := by
  rw [mask_unit_local]
  by_cases hm : 16 ≤ lane.val ∧ lane.val<26
  · let j : Fin 10 := ⟨lane.val-16,by omega⟩
    have hw : sourceAWeights lane =
        weightPower (sourceScalar 0) (mTower tower j) 0 (mExponent j) := by
      simp [sourceAWeights,weights,hm,mWeight,j]
    rw [hw]
    exact prefixDegree_power_delta row _ _ _ v _ (mExponent_bound j) lane
  · by_cases hg : lane.val=27
    · have hw : sourceAWeights lane = weightPower (sourceScalar 16) 1 1 26 := by
        simp [sourceAWeights,weights,hm,hg,gWeight]
      rw [hw]
      exact prefixDegree_power_delta row _ _ _ v 26 (by omega) lane
    · have hw : sourceAWeights lane = fun _ => 0 := by
        simp [sourceAWeights,weights,hm,hg]
      rw [hw]
      simpa only [mask,zero_mul,Finset.sum_const_zero] using prefixDegree_zero (F:=QM31) 10

#print axioms installed_m
#print axioms installed_g
#print axioms installed_d
#print axioms sourceA_unit_prefixDegree
end PTOP.GuardModel
