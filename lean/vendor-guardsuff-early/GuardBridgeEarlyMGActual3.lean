import GuardBridgeEarlyWeightTable
import GuardBridgeEarlyHonestPrefix

/-! Join the derived delta polynomial to the actual indexed honestRounds
producer. No supplied round-polynomial identity is used. The native public
weight reader and searched arrays are not identified by this generic core. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGActual3
open PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyMGEncode2
open PTOP.GuardBridgeEarlyPolynomialCore PTOP.GuardBridgeEarlyHonestPrefix
variable {F : Type*} [Field F]

/-- A non-D unit cell has no extra-coefficient contribution, for any dc. -/
theorem linearOracle_single_nonD {n : Nat} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (lane : Fin 29)
    (AddedLaneNonD : lane ≠ 28) (row : Fin n → Bool) (v : F) :
    linearOracle w dc (Pi.single lane (Pi.single row v)) =
      mask w (Pi.single lane (Pi.single row v)) := by
  classical
  funext x
  change mask w (Pi.single lane (Pi.single row v)) x +
    extraL dc _ _ ((Pi.single lane (Pi.single row v) : Columns F n) 28) = _
  -- Isolated codomain annotation prevents an unresolved dependent Pi carrier.
  have hz : ((Pi.single lane (Pi.single row v) : Columns F n) 28)=0 := by
    simp [Pi.single_apply,Ne.symm AddedLaneNonD]
  rw [hz,map_zero,add_zero]

/-- The initial claim of the same non-D source is its Boolean-row weight. -/
theorem row14_single_nonD {n : Nat} (w : Fin 29 → List F → F)
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (lane : Fin 29)
    (AddedLaneNonD : lane ≠ 28) (row : Fin n → Bool) (v : F) :
    row14 w dc (Pi.single lane (Pi.single row v)) =
      w lane (booleanPoint row)*v := by
  change cube n (linearOracle w dc (Pi.single lane (Pi.single row v))) = _
  rw [linearOracle_single_nonD w dc lane AddedLaneNonD]
  exact cube_mask_single w lane row v

/-- Every indexed round of the actual non-D delta source has the derived
canonical polynomial wire. Prefix length is obtained from honestRounds,
rather than supplied as a source attachment. -/
theorem honestDelta_split {p q : Nat} (left : Fin p → Bool) (bit : Bool)
    (right : Fin q → Bool) (aw : Fin p → F) (bw : Fin q → F)
    (b tower constant v : F) (e : Nat)
    (alpha : Fin (p+(q+1)) → F) (lane : Fin 29)
    (dc : Column F (p+(q+1)) →ₗ[F] (Fin 56 → F))
    (nodes : Fin 28 → F) (AddedNodesInjective : Function.Injective nodes)
    (AddedLaneNonD : lane ≠ 28) (AddedExponentBound : e ≤ 26) :
    honestRounds (canonicalEncode nodes) (p+(q+1)) alpha
      (linearOracle (fun _ => weightPower (Fin.append aw (Fin.cons b bw))
        tower constant e) dc
        (Pi.single lane (Pi.single (Fin.append left (Fin.cons bit right)) v)))
      ⟨p,by omega⟩ =
      coeffWire (roundPolynomial
        (rowWeight left ((List.ofFn alpha).take p)*tower*v)
        (linearForm aw ((List.ofFn alpha).take p)+linearForm bw (booleanPoint right))
        b constant e bit) := by
  rw [linearOracle_single_nonD _ dc lane AddedLaneNonD,honestRounds_at]
  have hq : p+(q+1)-1-p=q := by omega
  simp only [hq]
  apply canonicalEncode_round left bit right aw bw b tower constant v e _ lane
    nodes AddedNodesInjective _ AddedExponentBound
  exact prefix_length (p+(q+1)) alpha ⟨p,by omega⟩

#print axioms linearOracle_single_nonD
#print axioms row14_single_nonD
#print axioms honestDelta_split
end PTOP.GuardBridgeEarlyMGActual3
