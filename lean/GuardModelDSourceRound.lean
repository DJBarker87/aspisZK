import GuardModelDSourceCore
import GuardModelPackProjection
import GuardModelDInitialJoin
import GuardModelDSemanticRound

/-! G2 actual D honest-round tails. The sparse semantic formula was compiled
first. Every producer identity below uses the retained symbolic D lemmas. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 Polynomial PTOP.EarlyRows
open PTOP.GuardBridgeEarlyDActual2 PTOP.GuardBridgeEarlyDRounds2
open PTOP.GuardBridgeEarlyFlatten3 PTOP.GuardBridgeEarlyChartCore2

 def sourceDWire {Ch : Type} (c : Public Ch) (row : Fin 1024) (i : Fin 10) : Wire QM31 :=
  let q := installSourceLayout c
  honestRounds (canonicalEncode q.nodes) 10 q.alpha
    (linearOracle q.w (PTOP.LateRowsPivot.extraCoefficients q.order q.first)
      (Pi.single 28 (Pi.single (physicalRow row) 1))) i

 theorem source_layout_d_round {Ch : Type} (c : Public Ch) (row : Fin 1024)
    (i : Fin 10) (k : Fin 27) :
    tailCell (tail (sourceDWire c row i)) k =
      (if i.val=8 then (if tau (k.val+1)=row.val then (1 : QM31) else 0)*2 else 0)+
      (if i.val=9 then (if tau (28+(k.val+1))=row.val then 1 else 0) else 0) := by
  unfold sourceDWire
  dsimp only
  rw [source_layout_d_oracle]
  let dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31) := PTOP.LateRowsPivot.extraCoefficients (installSourceLayout c).order (installSourceLayout c).first
  let C : Column QM31 10 := Pi.single (physicalRow row) 1
  by_cases he : i.val<8
  · have hr := honestExtra_early dc C (installSourceLayout c).nodes (source_layout_nodes c)
      (installSourceLayout c).alpha ⟨i.val,he⟩
    rw [hr,tailCell_zero]
    have h8 : i.val≠8 := by omega
    have h9 : i.val≠9 := by omega
    simp [h8,h9]
  · by_cases h8 : i.val=8
    · have hi : i=(8 : Fin 10) := Fin.ext h8
      subst i
      rw [honestExtra_eight dc C (installSourceLayout c).nodes (source_layout_nodes c)
        (installSourceLayout c).alpha,tailCell_coeffWire,d8_coeff]
      change 2*(dc C ⟨k.val+1,by omega⟩) = _
      rw [show dc C ⟨k.val+1,by omega⟩ =
        if tau (k.val+1)=row.val then 1 else 0 from source_layout_d_coefficient c _ row]
      simp
    · have hi : i=(9 : Fin 10) := Fin.ext (by omega)
      subst i
      rw [honestExtra_nine dc C (installSourceLayout c).nodes (source_layout_nodes c)
        (installSourceLayout c).alpha,tailCell_coeffWire,d9_coeff]
      change dc C ⟨28+(k.val+1),by omega⟩ = _
      rw [show dc C ⟨28+(k.val+1),by omega⟩ =
        if tau (28+(k.val+1))=row.val then 1 else 0 from source_layout_d_coefficient c _ row]
      simp

 theorem source_layout_unit_d_semantics {Ch : Type} (c : Public Ch) (row : Fin 1024) :
    sourceUnitSemantic (installSourceLayout c) 28 row=
      semantics (installSourceLayout c) 28 row.val := by
  refine vector271_ext (sourceUnitSemantic (installSourceLayout c) 28 row)
    (semantics (installSourceLayout c) 28 row.val) ?_ ?_
  · exact source_d_initial_join c row
  · intro i k
    simp only [sourceUnitSemantic]
    rw [pack_round]
    dsimp only [Prod.snd]
    change tailCell (tail (sourceDWire c row i)) k=semantics (installSourceLayout c) 28 row.val (roundIndex i k)
    rw [source_layout_d_round,semantic_d_round]

#print axioms source_layout_d_round
#print axioms source_layout_unit_d_semantics
end PTOP.GuardModel
