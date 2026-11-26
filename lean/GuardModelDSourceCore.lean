import GuardModelMGSource
import GuardModelDTransport
import GuardModelDSemanticSplit
import GuardBridgeEarlyDActual2

/-! G2 actual D oracle and initial claim, plus small packing consumers.
D coefficient transport is supplied by the explicit source-layout constructor.
No source equation is a premise. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 Polynomial PTOP.EarlyRows
open PTOP.GuardBridgeEarlyDelta2 PTOP.GuardBridgeEarlyFlatten3
open PTOP.GuardBridgeEarlyChartCore2 PTOP.GuardBridgeEarlyDCube3

 theorem source_layout_d_oracle {Ch : Type} (c : Public Ch) (row : Fin 1024)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) :
    linearOracle (installSourceLayout c).w dc (Pi.single 28 (Pi.single (physicalRow row) 1)) =
      fun x => extraL dc (x.getD 8 0) (x.getD 9 0) (Pi.single (physicalRow row) 1) := by
  funext x
  unfold linearOracle
  rw [mask_single_lane,source_layout_d]
  simp

 theorem source_layout_d_initial {Ch : Type} (c : Public Ch) (row : Fin 1024) :
    row14 (installSourceLayout c).w
      (PTOP.LateRowsPivot.extraCoefficients (installSourceLayout c).order (installSourceLayout c).first)
      (Pi.single 28 (Pi.single (physicalRow row) 1)) =
        semantics (installSourceLayout c) 28 row.val 0 := by
  change cube 10 (linearOracle (installSourceLayout c).w _ _) = _
  rw [source_layout_d_oracle,cube_extra_single,semantic_d_initial_split]
  simp_rw [source_layout_coefficient_match]

 def tailCell {F : Type*} (t : Free F) (k : Fin 27) : F :=
  if h : k.val=0 then t.1 else t.2 ⟨k.val-1,by omega⟩

 theorem tailCell_zero {F : Type*} [Field F] (k : Fin 27) : tailCell (0 : Free F) k=0 := by
  unfold tailCell
  split_ifs <;> rfl

 theorem tailCell_coeffWire {F : Type*} [Field F] (p : Polynomial F) (k : Fin 27) :
    tailCell (tail (coeffWire p)) k=p.coeff (k.val+1) := by
  unfold tailCell
  split_ifs with h
  · simp [h,tail,coeffWire]
  · change p.coeff (k.val-1+2)=p.coeff (k.val+1)
    congr 1
    omega

 theorem vector271_ext {Y : Type*} (f g : Fin 271 → Y)
    (initial : f 0=g 0) (rounds : ∀ i k, f (roundIndex i k)=g (roundIndex i k)) : f=g := by
  funext j
  by_cases h : j.val=0
  · have hj : j=0 := Fin.ext h
    subst j
    exact initial
  · let i := roundOf j h
    let k := coeffOf j
    have hj : roundIndex i k=j := Fin.ext (slot_decompose j h)
    rw [←hj]
    exact rounds i k

#print axioms source_layout_d_oracle
#print axioms source_layout_d_initial
#print axioms tailCell_coeffWire
#print axioms vector271_ext
end PTOP.GuardModel
