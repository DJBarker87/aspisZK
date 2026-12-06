import GuardModelSemanticLinear
import GuardModelDSourceRound

/-! G2 actual linear semantic map and the source-fixed raw unit entries.
All source-weight/node bindings are discharged by the explicit constructor. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
open PTOP.GuardBridgeEarlyMGTable

 def modelRawSemantic {Ch : Type} (c : Public Ch) : Columns QM31 10 →ₗ[QM31] (Fin 271 → QM31) :=
  rawSemanticLinear (canonicalEncode c.nodes) c.alpha c.w
    (PTOP.LateRowsPivot.extraCoefficients c.order c.first)

 theorem modelRawSemantic_unit {Ch : Type} (c : Public Ch) (lane : Fin 29) (row : Fin 1024) :
    modelRawSemantic c (Pi.single lane (Pi.single (physicalRow row) 1))=sourceUnitSemantic c lane row := by
  rw [modelRawSemantic,rawSemanticLinear_apply]
  rfl

 theorem source_layout_A_weights {Ch : Type} (c : Public Ch) (lane : Fin 29) (h : aLane lane) :
    (installSourceLayout c).w lane=sourceAWeights lane := by
  simp only [installSourceLayout,installAWeights,if_pos h]

 theorem source_layout_raw_m {Ch : Type} (c : Public Ch) (j : Fin 10) (row : Fin 1024) :
    modelRawSemantic (installSourceLayout c)
      (Pi.single (mLane j) (Pi.single (physicalRow row) 1))=
        semantics (installSourceLayout c) (16+j.val) row.val := by
  rw [modelRawSemantic_unit]
  exact source_unit_m_semantics (installSourceLayout c) (source_layout_A_weights c)
    (source_layout_nodes c) j row

 theorem source_layout_raw_g {Ch : Type} (c : Public Ch) (row : Fin 1024) :
    modelRawSemantic (installSourceLayout c) (Pi.single 27 (Pi.single (physicalRow row) 1))=
      semantics (installSourceLayout c) 27 row.val := by
  rw [modelRawSemantic_unit]
  exact source_unit_g_semantics (installSourceLayout c) (source_layout_A_weights c)
    (source_layout_nodes c) row

 theorem source_layout_raw_d {Ch : Type} (c : Public Ch) (row : Fin 1024) :
    modelRawSemantic (installSourceLayout c) (Pi.single 28 (Pi.single (physicalRow row) 1))=
      semantics (installSourceLayout c) 28 row.val := by
  rw [modelRawSemantic_unit]
  exact source_layout_unit_d_semantics c row

#print axioms modelRawSemantic_unit
#print axioms source_layout_A_weights
#print axioms source_layout_raw_m
#print axioms source_layout_raw_g
#print axioms source_layout_raw_d
end PTOP.GuardModel
