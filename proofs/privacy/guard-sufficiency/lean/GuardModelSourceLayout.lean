import GuardModelSourceWeights
import TracePhysP

/-! G1 source-fixed public layout, by explicit construction. S2 uses the
coefficient chart, not increasing physical-row order. The first 56 converted
coefficients and the interpolation nodes 0..27 match source reading.
No domain/fold geometry claim or emitted-code attachment is made here. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

 def sourceNodes (i : Fin 28) : QM31 := algebraMap M31 QM31 (i.val : M31)

 theorem sourceNodes_injective : Function.Injective sourceNodes := by
  intro i j h
  have hf : (i.val : M31)=(j.val : M31) := (algebraMap M31 QM31).injective h
  have hv := congrArg ZMod.val hf
  simp only [ZMod.val_natCast] at hv
  rw [Nat.mod_eq_of_lt (show i.val<P from lt_trans i.isLt (by decide)),
    Nat.mod_eq_of_lt (show j.val<P from lt_trans j.isLt (by decide))] at hv
  exact Fin.ext hv

 def sourceFirst (i : Fin 56) : Fin 1024 := ⟨i.val,lt_trans i.isLt (by decide)⟩

 def sourceLayoutOnly {Ch : Type} (c : Public Ch) : Public Ch :=
  {c with
    order := PTOP.TracePhysP.coefficientChart
    first := sourceFirst
    nodes := sourceNodes}

 def installSourceLayout {Ch : Type} (c : Public Ch) : Public Ch :=
  installAWeights (sourceLayoutOnly c)

 theorem source_layout_order {Ch : Type} (c : Public Ch) (j : Fin 1024) :
    (installSourceLayout c).order j =
      physicalRow (PTOP.ProtocolRecords.s2Row j) := rfl

 theorem source_layout_first {Ch : Type} (c : Public Ch) (i : Fin 56) :
    ((installSourceLayout c).first i).val=i.val := rfl

 theorem source_layout_nodes {Ch : Type} (c : Public Ch) :
    Function.Injective (installSourceLayout c).nodes := sourceNodes_injective

 theorem source_layout_m {Ch : Type} (c : Public Ch) (j : Fin 10) :
    (installSourceLayout c).w (PTOP.GuardBridgeEarlyMGTable.mLane j) =
      PTOP.GuardBridgeEarlyMGTable.mWeight tower j := installed_m (sourceLayoutOnly c) j

 theorem source_layout_g {Ch : Type} (c : Public Ch) :
    (installSourceLayout c).w 27 =
      (PTOP.GuardBridgeEarlyMGTable.gWeight : List QM31 → QM31) := installed_g (sourceLayoutOnly c)

 theorem source_layout_d {Ch : Type} (c : Public Ch) :
    (installSourceLayout c).w 28 = fun _ => 0 := installed_d (sourceLayoutOnly c)

#print axioms sourceNodes_injective
#print axioms source_layout_order
#print axioms source_layout_first
#print axioms source_layout_nodes
end PTOP.GuardModel
