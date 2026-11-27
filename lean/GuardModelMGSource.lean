import GuardModelSemanticWire
import GuardModelSourceWeights

/-! G2 M/G source producer dictionary. Named A-weight and node bindings are
consumed by the generic public-record statement; sourceIssued supplies them.
All 271 coordinates are identified, including the actual honestRounds. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
open PTOP.GuardBridgeEarlyMGTable PTOP.GuardBridgeEarlyMGActual3
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyWeightTable
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlyFlatten3
open PTOP.GuardBridgeEarlyChartCore2

 theorem linearOracle_unit_weights_congr {F : Type*} [Field F] {n : Nat}
    (w z : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (lane : Fin 29) (row : Fin n → Bool) (v : F) (h : w lane=z lane) :
    linearOracle w dc (Pi.single lane (Pi.single row v)) =
      linearOracle z dc (Pi.single lane (Pi.single row v)) := by
  rw [linearOracle_local w dc lane row v,linearOracle_local z dc lane row v,h]

 theorem row14_unit_weights_congr {F : Type*} [Field F] {n : Nat}
    (w z : Fin 29 → List F → F) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (lane : Fin 29) (row : Fin n → Bool) (v : F) (h : w lane=z lane) :
    row14 w dc (Pi.single lane (Pi.single row v)) =
      row14 z dc (Pi.single lane (Pi.single row v)) := by
  change cube n (linearOracle w dc _) = cube n (linearOracle z dc _)
  rw [linearOracle_unit_weights_congr w z dc lane row v h]

 theorem semantic_initial_m {Ch : Type} (c : Public Ch) (j : Fin 10) (row : Fin 1024) :
    semantics c (16+j.val) row.val 0=mWeight tower j (booleanPoint (physicalRow row)) := by
  have h27 : 16+j.val≠27 := by omega
  have h28 : 16+j.val≠28 := by omega
  rw [semantic_initial_weight c _ row h28,semantic_tower_m,semantic_exponent_m]
  have hw : (fun i : Fin 10 => semanticWeight (16+j.val) i.val)=sourceScalar (F:=QM31) 0 :=
    funext (semantic_weight_m j)
  rw [hw,if_neg h27]
  rfl

 theorem semantic_initial_g {Ch : Type} (c : Public Ch) (row : Fin 1024) :
    semantics c 27 row.val 0=(gWeight : List QM31 → QM31) (booleanPoint (physicalRow row)) := by
  rw [semantic_initial_weight c 27 row (by decide)]
  have hw : (fun i : Fin 10 => semanticWeight 27 i.val)=sourceScalar (F:=QM31) 16 :=
    funext semantic_weight_g
  rw [hw]
  simp [semanticTower,exponent,gWeight]

 def sourceUnitSemantic {Ch : Type} (c : Public Ch) (lane : Fin 29) (row : Fin 1024) :
    Fin 271 → QM31 :=
  let dc := PTOP.LateRowsPivot.extraCoefficients c.order c.first
  let U : Columns QM31 10 := Pi.single lane (Pi.single (physicalRow row) 1)
  pack (row14 c.w dc U,fun i => tail (honestRounds (canonicalEncode c.nodes) 10 c.alpha
    (linearOracle c.w dc U) i))

 variable {Ch : Type} (c : Public Ch)
    (AddedSourceWeights : ∀ lane, aLane lane → c.w lane=sourceAWeights lane)
    (AddedNodesInjective : Function.Injective c.nodes)

include AddedSourceWeights

 theorem source_m_initial (j : Fin 10) (row : Fin 1024)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) :
    row14 c.w dc (Pi.single (mLane j) (Pi.single (physicalRow row) 1)) =
      semantics c (16+j.val) row.val 0 := by
  have ha : aLane (mLane j) := by left; dsimp [mLane]; omega
  rw [row14_unit_weights_congr c.w sourceAWeights dc _ _ _ (AddedSourceWeights _ ha),
    semantic_initial_m]
  simpa only [sourceAWeights,mul_one,mWeight,weightPower,add_zero] using m_initial tower j (physicalRow row) 1 dc

 theorem source_g_initial (row : Fin 1024)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) :
    row14 c.w dc (Pi.single 27 (Pi.single (physicalRow row) 1)) = semantics c 27 row.val 0 := by
  have ha : aLane (27 : Fin 29) := by simp [aLane]
  rw [row14_unit_weights_congr c.w sourceAWeights dc _ _ _ (AddedSourceWeights _ ha),
    semantic_initial_g]
  simpa only [sourceAWeights,mul_one,gWeight,weightPower,one_mul] using g_initial tower (physicalRow row) 1 dc

include AddedNodesInjective

 theorem source_m_round (j : Fin 10) (row : Fin 1024) (i : Fin 10)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) :
    honestRounds (canonicalEncode c.nodes) 10 c.alpha
      (linearOracle c.w dc (Pi.single (mLane j) (Pi.single (physicalRow row) 1))) i =
      semanticWire c (16+j.val) row i := by
  have ha : aLane (mLane j) := by left; dsimp [mLane]; omega
  rw [linearOracle_unit_weights_congr c.w sourceAWeights dc _ _ _ (AddedSourceWeights _ ha),
    semanticWire_m]
  exact m_round tower j (physicalRow row) 1 c.alpha i dc c.nodes AddedNodesInjective

 theorem source_g_round (row : Fin 1024) (i : Fin 10)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) :
    honestRounds (canonicalEncode c.nodes) 10 c.alpha
      (linearOracle c.w dc (Pi.single 27 (Pi.single (physicalRow row) 1))) i =
      semanticWire c 27 row i := by
  have ha : aLane (27 : Fin 29) := by simp [aLane]
  rw [linearOracle_unit_weights_congr c.w sourceAWeights dc _ _ _ (AddedSourceWeights _ ha),
    semanticWire_g]
  exact g_round tower (physicalRow row) 1 c.alpha i dc c.nodes AddedNodesInjective

 theorem source_unit_m_semantics (j : Fin 10) (row : Fin 1024) :
    sourceUnitSemantic c (mLane j) row=semantics c (16+j.val) row.val := by
  rw [semantics_pack_wire c (16+j.val) row (by omega)]
  apply congrArg pack
  apply Prod.ext
  · exact source_m_initial c AddedSourceWeights j row _
  · funext i
    exact congrArg tail (source_m_round c AddedSourceWeights AddedNodesInjective j row i _)

 theorem source_unit_g_semantics (row : Fin 1024) :
    sourceUnitSemantic c 27 row=semantics c 27 row.val := by
  rw [semantics_pack_wire c 27 row (by decide)]
  apply congrArg pack
  apply Prod.ext
  · exact source_g_initial c AddedSourceWeights row _
  · funext i
    exact congrArg tail (source_g_round c AddedSourceWeights AddedNodesInjective row i _)

#print axioms linearOracle_unit_weights_congr
#print axioms row14_unit_weights_congr
#print axioms source_unit_m_semantics
#print axioms source_unit_g_semantics
end PTOP.GuardModel
