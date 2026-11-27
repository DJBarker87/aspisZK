import AspisSemanticPackedEndpoint
import AspisSemanticArrayValues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m=.ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem selected_columns : POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1=.ok 28#usize := by
  simp only [POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1,
    POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1,
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS]
  obtain ⟨a,ha,ea⟩ := result_of_spec _ _ (UScalar.add_spec (x:=16#usize) (y:=10#usize) (by scalar_tac))
  have e : a=26#usize := by apply UScalar.val_eq_imp; scalar_tac
  subst a
  obtain ⟨b,hb,eb⟩ := result_of_spec _ _ (UScalar.add_spec (x:=26#usize) (y:=2#usize) (by scalar_tac))
  have e : b=28#usize := by apply UScalar.val_eq_imp; scalar_tac
  subst b
  simp only [ha,hb,bind_ok]

/-- Both source wrapping sites are exact at every selected-claim model address. -/
theorem selected_claim_address (point column : Usize) (hp : point.val<3) (hc : column.val<28) :
    (Usize.wrapping_add (Usize.wrapping_mul point 28#usize) column).val=28*point.val+column.val := by
  have hb : 84 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 84 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hm : (Usize.wrapping_mul point 28#usize).val=28*point.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [show (28#usize).val=28 from by scalar_tac]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Usize.wrapping_add_val_eq,hm,Nat.mod_eq_of_lt (by omega)]

/-- Literal selected-claim reader on its complete 3-by-28 model domain. -/
theorem selected_claim_refines (claims : Array aspis_core.field.QM31 84#usize)
    (point column : Usize) (hp : point.val<3) (hc : column.val<28) :
    selected_claim claims point column=.ok (arrayAt claims ⟨28*point.val+column.val,by scalar_tac⟩) := by
  simp only [selected_claim,selected_columns,lift,bind_ok,Array.index_usize,Array.getElem?_Usize_eq,
    selected_claim_address point column hp hc,
    List.getElem?_eq_getElem (show 28*point.val+column.val<claims.val.length from by
      have := claims.property; scalar_tac)]
  rfl

/-- Generic from_fn consumer for an exact, state-preserving source cell. -/
theorem composition_array_cells {N : Usize} {C : Type}
    (f : core.ops.function.FnMut C Usize aspis_core.field.QM31) (c : C)
    (value : Nat → aspis_core.field.QM31)
    (hc : ∀ i : Usize, i.val<N.val → f.call_mut c i=.ok (value i.val,c)) :
    ∃ out : Array aspis_core.field.QM31 N,
      core.array.from_fn N f c=.ok out ∧ ∀ j, arrayAt out j=value j.val := by
  have spec := core.array.from_fn.spec N f c (fun _ d => d=c)
    (fun k r => r=value k) rfl (by
      intro i d hi hd
      subst d
      simp only [hc i hi,WP.spec_ok,WP.uncurry']
      exact ⟨True.intro,True.intro⟩)
  obtain ⟨out,ho,he⟩ := result_of_spec _ _ spec
  exact ⟨out,ho,fun j => he j.val (by have := out.property; omega)⟩

theorem composition_openings0_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨28*0+j.val,by have := j.isLt; scalar_tac⟩ := by
  let value := fun i => if hi : i<16 then arrayAt claims ⟨28*0+i,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨out,ho,he⟩ := composition_array_cells (N:=16#usize) composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims value (by
    intro i hi
    simp only [composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
      selected_claim_refines claims 0#usize i (by scalar_tac) (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,value,dif_pos (show i.val<16 from hi),bind_ok])
  refine ⟨out,ho,?_⟩
  intro j
  simpa only [value,dif_pos (show j.val<16 from j.isLt)] using he j

theorem composition_openings1_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨28*1+j.val,by have := j.isLt; scalar_tac⟩ := by
  let value := fun i => if hi : i<16 then arrayAt claims ⟨28*1+i,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨out,ho,he⟩ := composition_array_cells (N:=16#usize) composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims value (by
    intro i hi
    simp only [composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
      selected_claim_refines claims 1#usize i (by scalar_tac) (by scalar_tac),
      show (1#usize).val=1 from by scalar_tac,value,dif_pos (show i.val<16 from hi),bind_ok])
  refine ⟨out,ho,?_⟩
  intro j
  simpa only [value,dif_pos (show j.val<16 from j.isLt)] using he j

theorem composition_openings2_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      core.array.from_fn 16#usize composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨28*2+j.val,by have := j.isLt; scalar_tac⟩ := by
  let value := fun i => if hi : i<16 then arrayAt claims ⟨28*2+i,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨out,ho,he⟩ := composition_array_cells (N:=16#usize) composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims value (by
    intro i hi
    simp only [composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
      selected_claim_refines claims 2#usize i (by scalar_tac) (by scalar_tac),
      show (2#usize).val=2 from by scalar_tac,value,dif_pos (show i.val<16 from hi),bind_ok])
  refine ⟨out,ho,?_⟩
  intro j
  simpa only [value,dif_pos (show j.val<16 from j.isLt)] using he j

theorem composition_mask_read (claims : Array aspis_core.field.QM31 84#usize) :
    ∃ out : Array aspis_core.field.QM31 10#usize,
      core.array.from_fn 10#usize composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=.ok out ∧
      ∀ j, arrayAt out j=arrayAt claims ⟨16+j.val,by have := j.isLt; scalar_tac⟩ := by
  let value := fun i => if hi : i<10 then arrayAt claims ⟨16+i,by scalar_tac⟩ else aspis_core.field.QM31.ZERO
  obtain ⟨out,ho,he⟩ := composition_array_cells (N:=10#usize)
    composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims value (by
    intro i hi
    have hi10 : i.val<10 := by scalar_tac
    have e : (Usize.wrapping_add 16#usize i).val=16+i.val := by
      rw [Usize.wrapping_add_val_eq]
      simp only [show (16#usize).val=16 from by scalar_tac]
      apply Nat.mod_eq_of_lt
      rw [UScalar.size_def]
      change 16+i.val < 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    simp only [composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
      POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1,lift,bind_ok,
      selected_claim_refines claims 0#usize (Usize.wrapping_add 16#usize i)
        (by scalar_tac) (by rw [e]; scalar_tac),e,
      show (0#usize).val=0 from by scalar_tac,Nat.mul_zero,Nat.zero_add,value,
      dif_pos (show i.val<10 from hi)])
  refine ⟨out,ho,?_⟩
  intro j
  simpa only [value,dif_pos (show j.val<10 from j.isLt)] using he j

#print axioms selected_columns
#print axioms selected_claim_address
#print axioms selected_claim_refines
#print axioms composition_mask_read
#print axioms composition_array_cells
#print axioms composition_openings0_read
#print axioms composition_openings1_read
#print axioms composition_openings2_read
end AspisRefine.Semantic
