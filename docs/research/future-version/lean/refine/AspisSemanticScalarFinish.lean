import AspisSemanticScalarKernel
import AspisSemanticPackedWindow
import AspisSemanticArrayValues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Literal final scalar segment of semantic_packed; not a protocol model. -/
def scalarFinishSource (packed : Array aspis_core.field.QM31 24#usize)
    (pub : SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : Selectors) : Result (Array aspis_core.field.QM31 24#usize) := do
  let q6 ← Array.index_usize openings.z 1#usize
  let q7 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31
      pub.asset_id
  let asset_difference ← aspis_core.field.QM31.sub q6 q7
  let i3 ← lift (Std.Usize.wrapping_mul 2#usize 16#usize)
  let i4 ← lift (Std.Usize.wrapping_add i3 12#usize)
  let q8 ←
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      i4
  let input_asset ← aspis_core.field.QM31.mul q8 asset_difference
  let i5 ← lift (Std.Usize.wrapping_mul 31#usize 16#usize)
  let i6 ← lift (Std.Usize.wrapping_add i5 12#usize)
  let q9 ←
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      i6
  let output_scalar ← aspis_core.field.QM31.mul q9 asset_difference
  let i7 ← lift (Std.Usize.wrapping_mul 28#usize 16#usize)
  let i8 ← lift (Std.Usize.wrapping_add i7 12#usize)
  let q10 ←
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      i8
  let private_transfer_term ← aspis_core.field.QM31.mul q10 asset_difference
  let withdrawal_amount_value ←
    lift (core.option.Option.unwrap_or pub.withdrawal_amount 0#u32)
  let i9 ←
    lift (Std.Usize.wrapping_mul 16#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK)
  let i10 ← lift (Std.Usize.wrapping_add i9 2#usize)
  let q11 ←
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      i10
  let q12 ← Array.index_usize openings.z 10#usize
  let q13 ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31
      withdrawal_amount_value
  let q14 ← aspis_core.field.QM31.sub q12 q13
  let withdrawal_term ← aspis_core.field.QM31.mul q11 q14
  let b := core.option.Option.is_some pub.withdrawal_amount
  let scalars ←
    aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes
      pub.variant b input_asset output_scalar private_transfer_term
      withdrawal_term
  aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted packed
    92#usize scalars


theorem lift_base_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ out, lift_m31 x = .ok out ∧ CanonQM31 out ∧
      absQM31 out = (⟨⟨absM31 x,0⟩,0⟩ : QM31Exact) := by
  refine ⟨⟨⟨x,aspis_core.field.M31.ZERO⟩,aspis_core.field.CM31.ZERO⟩,by simp only [lift_m31,aspis_core.field.CM31.from_m31,aspis_core.field.QM31.from_cm31,bind_ok],
    ⟨⟨hx,m31_zero_canon⟩,cm31_zero_canon⟩,?_⟩
  ext <;> simp [absQM31,absCM31,absM31,aspis_core.field.M31.ZERO,aspis_core.field.CM31.ZERO]

/-- Scalar slots 92/93, with padding 94/95 retained. -/
theorem scalar_finish_refines (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j))
    (ca : CanonM31 pub.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or pub.withdrawal_amount 0#u32)) :
    let row := R0P.copySelectorRow (absSelectors s)
    let diff := absQM31 (arrayAt o.z ⟨1,by scalar_tac⟩) - (⟨⟨absM31 pub.asset_id,0⟩,0⟩ : QM31Exact)
    let wd := absQM31 (arrayAt o.z ⟨10,by scalar_tac⟩) -
      (⟨⟨absM31 (core.option.Option.unwrap_or pub.withdrawal_amount 0#u32),0⟩,0⟩ : QM31Exact)
    ∃ out, scalarFinishSource packed pub o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt packed j)+packedWindow
        (R0P.assetScalarLanes (absVariant pub.variant) (core.option.Option.is_some pub.withdrawal_amount)
          (row 44*diff) (row 508*diff) (row 460*diff) (row 1010*wd)) 92 j.val) := by
  dsimp only
  obtain ⟨asset,ha,cc,ea⟩ := lift_base_refines pub.asset_id ca
  obtain ⟨diff,hd,cd,ed⟩ := qm31_sub_refines (arrayAt o.z ⟨1,by scalar_tac⟩) asset (cz _) cc
  obtain ⟨r0,h0,c0,e0⟩ := selector_row_refines s 44#usize (by scalar_tac) ch cl
  obtain ⟨x0,hx0,cx0,ex0⟩ := qm31_mul_refines r0 diff c0 cd
  obtain ⟨r1,h1,c1,e1⟩ := selector_row_refines s 508#usize (by scalar_tac) ch cl
  obtain ⟨x1,hx1,cx1,ex1⟩ := qm31_mul_refines r1 diff c1 cd
  obtain ⟨r2,h2,c2,e2⟩ := selector_row_refines s 460#usize (by scalar_tac) ch cl
  obtain ⟨x2,hx2,cx2,ex2⟩ := qm31_mul_refines r2 diff c2 cd
  obtain ⟨r3,h3,c3,e3⟩ := selector_row_refines s 1010#usize (by scalar_tac) ch cl
  obtain ⟨amount,ham,cam,eam⟩ := lift_base_refines _ cw
  obtain ⟨wd,hwd,cwd,ewd⟩ := qm31_sub_refines (arrayAt o.z ⟨10,by scalar_tac⟩) amount (cz _) cam
  obtain ⟨x3,hx3,cx3,ex3⟩ := qm31_mul_refines r3 wd c3 cwd
  obtain ⟨a,hs,cs,es⟩ := scalar_lanes_refines pub.variant (core.option.Option.is_some pub.withdrawal_amount) x0 x1 x2 x3 cx0 cx1 cx2 cx3
  obtain ⟨out,ho,co,eo⟩ := add_preweighted_refines a packed 92#usize (by scalar_tac)
    (by scalar_tac) (fun j => cs _ (List.getElem_mem _)) cp
  refine ⟨out,?_,co,?_⟩
  · have addr (a b c d : Usize) (h : a.val*b.val+c.val=d.val) (hd : d.val≤1024) :
        Usize.wrapping_add (Usize.wrapping_mul a b) c=d := by
      have hw : 1024 < UScalar.size UScalarTy.Usize := by
        rw [UScalar.size_def]
        change 1024 < 2^System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      apply UScalar.eq_of_val_eq
      rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,
        Nat.mod_eq_of_lt (show a.val*b.val<UScalar.size UScalarTy.Usize by omega),h,
        Nat.mod_eq_of_lt (by omega)]
    have h44 := addr 2#usize 16#usize 12#usize 44#usize (by scalar_tac) (by scalar_tac)
    have h508 := addr 31#usize 16#usize 12#usize 508#usize (by scalar_tac) (by scalar_tac)
    have h460 := addr 28#usize 16#usize 12#usize 460#usize (by scalar_tac) (by scalar_tac)
    have h1010 := addr 16#usize VALUE_AUXILIARY_BLOCK 2#usize 1010#usize
      (by simp only [VALUE_AUXILIARY_BLOCK]; scalar_tac) (by scalar_tac)
    simp only [scalarFinishSource,lift,h44,h508,h460,h1010,array_index_at o.z 1#usize (by scalar_tac),
      array_index_at o.z 10#usize (by scalar_tac),show (1#usize).val=1 from by scalar_tac,show (10#usize).val=10 from by scalar_tac,ha,hd,h0,h1,h2,h3,hx0,hx1,hx2,ham,hwd,hx3,hs,ho,bind_ok]
  · intro j
    have v44 : (44#usize).val=44 := by scalar_tac
    have v508 : (508#usize).val=508 := by scalar_tac
    have v460 : (460#usize).val=460 := by scalar_tac
    have v1010 : (1010#usize).val=1010 := by scalar_tac
    simp only [v44] at e0
    simp only [v508] at e1
    simp only [v460] at e2
    simp only [v1010] at e3
    rw [eo,preweighted_group_window,array_value_list,es,ex0,ex1,ex2,ex3,ed,ewd,ea,eam,e0,e1,e2,e3]
    simp only [show (92#usize).val=92 from by scalar_tac]
    congr 3 <;> congr 1 <;> first | rfl | (apply Fin.ext; norm_num)

#print axioms lift_base_refines
#print axioms scalar_finish_refines
end AspisRefine.Semantic
