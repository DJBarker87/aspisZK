import CompilerRowFromFn23
import CompilerRowMergedBank23
import CompilerRowValueOpen23
import I3DefaultReadCoherence
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The masking frame at the used value cells: the masked semantic c1 equals the compiler's semantic c1
on the cells `UsedValueCell23` (relation-used, hence outside the mask inventory), and its first sixteen
columns have 1024 rows. Cells of the same block that the layout leaves mask-eligible are NOT claimed. -/
def MaskFrame23 (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (c : I1.Compilation) : Prop :=
  (∀ i, i<16 → (noised.c1[i]!).val.length=1024) ∧
  ∀ i r, UsedValueCell23 i r → (noised.c1[i]!).val[r]! = (c.semantic_c1.c1[i]!).val[r]!

theorem map_lift_get23 (l : List aspis_core.field.M31) (r : Nat) (hr : r<l.length) :
    absQM31 ((List.map nativeLiftM31 l)[r]!)=baseToQ (absM31 l[r]!) := by
  rw [getElem!_pos _ r (by rw [List.length_map]; exact hr),List.getElem_map,
    ← getElem!_pos l r hr,nativeLiftM31_decode]

/-- Column/bank agreement (`ColumnsAgree23`) from the same execution's storage, input assembly,
`semantic_columns` call and the masking frame. -/
theorem columns_agree23 (platform : I1.PlatformWord64) (c : I1.Compilation) (hst : I2.CompilationStorage c)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised,mask_only)=ok c1)
    (hl : ∀ i, i<26 → (c1[i]!).val.length ≤ 1024)
    (hsem : host_semantic.semantic_columns c1 h1 g d=ok columns)
    (hframe : MaskFrame23 noised c) :
    ColumnsAgree23 columns c := by
  intro i r hu
  have hb : i ≤ 10 ∧ 1008 ≤ r ∧ r<1024 := by unfold UsedValueCell23 at hu; omega
  obtain ⟨hi,hr1,hr2⟩ := hb
  obtain ⟨hlen,hfr⟩ := hframe
  have e1 := semantic_columns_lane23 c1 h1 g d columns hl hsem i (by omega)
  have e2 := c1_from_fn_lanes23 dg ci noised mask_only c1 hfrom i (by omega)
  have e3 := hfr i r hu
  have e4 := I2.semantic_cell_eq_bank23 platform c hst i (by omega) r (by omega) hr2
  have hr : r<(noised.c1[i]!).val.length := by rw [hlen i (by omega)]; exact hr2
  have hh := map_lift_get23 (noised.c1[i]!).val r hr
  rw [qm31_inhabited_coherent] at hh
  unfold colCell23
  rw [e1,e2,hh,e3,e4]

#print axioms columns_agree23
end I3
