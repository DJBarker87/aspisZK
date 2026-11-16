import AspisSemanticPoseidonLeading
import AspisSemanticPoseidonFullPair
import AspisSemanticPoseidonInternalPair
import AspisSemanticPoseidonOracleOutput
import AspisSemanticPoseidonOracleProjection
import AspisSemanticSevenFold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon
attribute [local irreducible] R0P.poseidonLeadingPair R0P.poseidonInterpolatedFullPair
  R0P.poseidonInterpolatedInternalPair R0P.poseidonInternalConstants

/-- Only the existing three model opening arrays, in their source order. -/
def stateOnlyOpeningsModel (o : StateOnlyPoseidonOpenings) : R0P.Openings QM31Exact :=
  ⟨fun j => absQM31 (arrayAt o.z j), fun j => absQM31 (arrayAt o.succ_z j),
    fun j => absQM31 (arrayAt o.xor12_z j)⟩

/-- The whole pinned projected oracle, against the unchanged model scalar residual. -/
theorem state_projected_poseidon_oracle_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (openings : StateOnlyPoseidonOpenings) (selectors : StateOnlyPoseidonSelectors)
    (hz : ∀ j, CanonQM31 (arrayAt openings.z j))
    (hs : ∀ j, CanonQM31 (arrayAt openings.succ_z j))
    (hx : ∀ j, CanonQM31 (arrayAt openings.xor12_z j))
    (hl : ∀ j, CanonQM31 (arrayAt selectors.local j)) (hb : CanonQM31 selectors.block) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      evaluate_state_only_poseidon_oracle_projected openings selectors = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonScalarResidual (stateOnlyOpeningsModel openings)
            (absQM31 selectors.block) (fun j => absQM31 (arrayAt selectors.local j))
            ⟨4*g.val+k.val,by omega⟩)) := by
  let w0 := arrayAt selectors.local ⟨0,by scalar_tac⟩
  obtain ⟨f0,hf0,cf0,ef0⟩ := qm31_add_refines aspis_core.field.QM31.ZERO (arrayAt selectors.local ⟨1,by scalar_tac⟩) qm31_zero_canon (hl _)
  obtain ⟨f1,hf1,cf1,ef1⟩ := qm31_add_refines f0 (arrayAt selectors.local ⟨9,by scalar_tac⟩) cf0 (hl _)
  obtain ⟨f2,hf2,cf2,ef2⟩ := qm31_add_refines f1 (arrayAt selectors.local ⟨10,by scalar_tac⟩) cf1 (hl _)
  obtain ⟨i0,hi0,ci0,ei0⟩ := qm31_add_refines aspis_core.field.QM31.ZERO (arrayAt selectors.local ⟨2,by scalar_tac⟩) qm31_zero_canon (hl _)
  obtain ⟨i1,hi1,ci1,ei1⟩ := qm31_add_refines i0 (arrayAt selectors.local ⟨3,by scalar_tac⟩) ci0 (hl _)
  obtain ⟨i2,hi2,ci2,ei2⟩ := qm31_add_refines i1 (arrayAt selectors.local ⟨4,by scalar_tac⟩) ci1 (hl _)
  obtain ⟨i3,hi3,ci3,ei3⟩ := qm31_add_refines i2 (arrayAt selectors.local ⟨5,by scalar_tac⟩) ci2 (hl _)
  obtain ⟨i4,hi4,ci4,ei4⟩ := qm31_add_refines i3 (arrayAt selectors.local ⟨6,by scalar_tac⟩) ci3 (hl _)
  obtain ⟨i5,hi5,ci5,ei5⟩ := qm31_add_refines i4 (arrayAt selectors.local ⟨7,by scalar_tac⟩) ci4 (hl _)
  obtain ⟨i6,hi6,ci6,ei6⟩ := qm31_add_refines i5 (arrayAt selectors.local ⟨8,by scalar_tac⟩) ci5 (hl _)
  obtain ⟨leading,hleading,cleading,eleading⟩ := state_leading_pair_refines contract openings hz hx
  obtain ⟨full,hfull,cfull,efull⟩ := state_interpolated_full_pair_refines contract openings.z selectors.local hz hl
  obtain ⟨internal,hinternal,cinternal,einternal⟩ := state_interpolated_internal_pair_refines contract openings.z selectors.local hz hl
  obtain ⟨p0,hp0,cp0⟩ := prepared_new_invariant w0 (hl _)
  obtain ⟨p1,hp1,cp1⟩ := prepared_new_invariant f2 cf2
  obtain ⟨p2,hp2,cp2⟩ := prepared_new_invariant i6 ci6
  obtain ⟨pb,hpb,cpb⟩ := prepared_new_invariant selectors.block hb
  have hm := contract P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier
    (Array.make 3#usize [w0,f2,i6]) aspis_core.field.PreparedQm31Multiplier.new
  have rhs : AspisContracts.CoreArraySliceOps.mapList
      P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier (Array.make 3#usize [w0,f2,i6]).val
      aspis_core.field.PreparedQm31Multiplier.new = .ok ([p0,p1,p2],aspis_core.field.PreparedQm31Multiplier.new) := by
    simp [Array.make,Array.from_val,AspisContracts.CoreArraySliceOps.mapList,
      P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier,
      P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier.call_mut,hp0,hp1,hp2]
  have hmap : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier
      (Array.make 3#usize [w0,f2,i6]) aspis_core.field.PreparedQm31Multiplier.new =
        .ok (Array.make 3#usize [p0,p1,p2]) := by
    rw [rhs] at hm
    simp only [uncurry,bind_ok] at hm
    cases he : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier
        (Array.make 3#usize [w0,f2,i6]) aspis_core.field.PreparedQm31Multiplier.new with
    | ret arr =>
      simp [he,bind_tc_eq] at hm
      congr 1
      apply Aeneas.Std.Array.ext _ _
      exact hm
    | vis e k => simp [he] at hm
    | div => simp [he] at hm
  obtain ⟨out,hout,cout,eout⟩ := state_oracle_output_array openings internal leading full selectors.block w0 f2 i6
    pb p0 p1 p2 cpb cp0 cp1 cp2 hs cinternal cleading cfull
  have ef : absQM31 f2 = ([1,9,10] : List (Fin 16)).foldl
      (fun sum row => sum+absQM31 (arrayAt selectors.local row)) 0 := by
    rw [ef2,ef1,ef0,absQM31_zero]
    rfl
  have ei : absQM31 i6 = (List.ofFn (fun j : Fin 7 =>
      (fun k : Fin 16 => absQM31 (arrayAt selectors.local k)) ⟨j.val+2,by omega⟩)).foldl (·+·) 0 := by
    rw [ei6,ei5,ei4,ei3,ei2,ei1,ei0,absQM31_zero]
    rw [zero_add]
    exact state_seven_fold (fun j : Fin 7 =>
      (fun k : Fin 16 => absQM31 (arrayAt selectors.local k)) ⟨j.val+2,by omega⟩)
  dsimp only [w0] at hmap
  refine ⟨out,?_,cout,?_⟩
  · simp only [evaluate_state_only_poseidon_oracle_projected,
      array_index_at selectors.local 0#usize (by decide),
      array_index_at selectors.local 1#usize (by decide),
      array_index_at selectors.local 2#usize (by decide),
      array_index_at selectors.local 3#usize (by decide),
      array_index_at selectors.local 4#usize (by decide),
      array_index_at selectors.local 5#usize (by decide),
      array_index_at selectors.local 6#usize (by decide),
      array_index_at selectors.local 7#usize (by decide),
      array_index_at selectors.local 8#usize (by decide),
      array_index_at selectors.local 9#usize (by decide),
      array_index_at selectors.local 10#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,
      show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac,
      show (4#usize).val=4 from by scalar_tac,
      show (5#usize).val=5 from by scalar_tac,
      show (6#usize).val=6 from by scalar_tac,
      show (7#usize).val=7 from by scalar_tac,
      show (8#usize).val=8 from by scalar_tac,
      show (9#usize).val=9 from by scalar_tac,
      show (10#usize).val=10 from by scalar_tac,
      hf0,hf1,hf2,hi0,hi1,hi2,hi3,hi4,hi5,hi6,hleading,hfull,hinternal,hmap,hpb,hout,bind_ok]
  · intro g
    rw [state_oracle_projection_algebra (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (stateOnlyOpeningsModel openings) (absQM31 selectors.block)
      (fun j => absQM31 (arrayAt selectors.local j)) g]
    dsimp only [stateOnlyOpeningsModel]
    have epack : stateArrayPack internal g =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonInterpolatedInternalPair
            (fun j => absQM31 (arrayAt openings.z j)) (fun j => absQM31 (arrayAt selectors.local j))
            ⟨4*g.val+k.val,by omega⟩) := by
      exact congrArg (R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU)
        (funext (fun k : Fin 4 => einternal ⟨4*g.val+k.val,by omega⟩))
    rw [eout]
    unfold stateOracleValue
    rw [ef,ei,eleading g,efull g,epack]
    dsimp only [stateArrayPack,w0]
    rfl

#print axioms state_projected_poseidon_oracle_refines
end AspisRefine.Semantic
