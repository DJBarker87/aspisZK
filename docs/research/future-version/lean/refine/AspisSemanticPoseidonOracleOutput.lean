import AspisSemanticPoseidonGroupSlice
import AspisPreparedDotRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The unchanged i/u packing of four addressed source words. -/
def stateArrayPack (a : Array aspis_core.field.QM31 16#usize) (g : Fin 4) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => absQM31 (arrayAt a ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; scalar_tac⟩))

/-- Literal final three-branch expression, before substituting round refinements. -/
def stateOracleValue (openings : StateOnlyPoseidonOpenings)
    (internal : Array aspis_core.field.QM31 16#usize)
    (leading full : Array aspis_core.field.QM31 4#usize)
    (block w0 w1 w2 : aspis_core.field.QM31) (g : Fin 4) : QM31Exact :=
  absQM31 block * (absQM31 w0 * (stateArrayPack openings.succ_z g-absQM31 (arrayAt leading g)) +
    absQM31 w1 * (stateArrayPack openings.succ_z g-absQM31 (arrayAt full g)) +
    absQM31 w2 * (stateArrayPack openings.succ_z g-stateArrayPack internal g))

/-- One actual projected-oracle output cell, under the proved arithmetic channel invariant. -/
theorem state_oracle_output_cell (openings : StateOnlyPoseidonOpenings)
    (internal : Array aspis_core.field.QM31 16#usize)
    (leading full : Array aspis_core.field.QM31 4#usize)
    (block w0 w1 w2 : aspis_core.field.QM31)
    (pb p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (hpb : PreparedInv pb block) (hp0 : PreparedInv p0 w0)
    (hp1 : PreparedInv p1 w1) (hp2 : PreparedInv p2 w2)
    (hs : ∀ j, CanonQM31 (arrayAt openings.succ_z j))
    (hi : ∀ j, CanonQM31 (arrayAt internal j))
    (hl : ∀ j, CanonQM31 (arrayAt leading j)) (hf : ∀ j, CanonQM31 (arrayAt full j))
    (g : Usize) (hg : g.val<4) :
    ∃ out, evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full) g =
        .ok (out,(openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full)) ∧
      CanonQM31 out ∧ absQM31 out = stateOracleValue openings internal leading full block w0 w1 w2 ⟨g.val,hg⟩ := by
  obtain ⟨st,target,hst,ht,ct,et⟩ := state_group_pack_refines openings.succ_z g hg hs
  obtain ⟨si,iv,hsi,hiv,civ,eiv⟩ := state_group_pack_refines internal g hg hi
  let j : Fin (4#usize).val := ⟨g.val,by scalar_tac⟩
  obtain ⟨r0,hr0,cr0,er0⟩ := qm31_sub_refines target (arrayAt leading j) ct (hl j)
  obtain ⟨r1,hr1,cr1,er1⟩ := qm31_sub_refines target (arrayAt full j) ct (hf j)
  obtain ⟨r2,hr2,cr2,er2⟩ := qm31_sub_refines target iv ct civ
  obtain ⟨sum,hsum,csum,esum⟩ := qm31_sum_products3_prepared_refines p0 p1 p2 w0 w1 w2 r0 r1 r2
    hp0 hp1 hp2 (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h | h | h <;> subst x <;> assumption)
  obtain ⟨out,ho,co,eo⟩ := prepared_mul_invariant_refines pb block sum hpb csum
  dsimp only [j] at hr0 hr1
  refine ⟨out,?_,co,?_⟩
  · simp only [evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
      uncurry,lift,bind_ok,hst,ht,hsi,hiv,array_index_at leading g (by scalar_tac),
      array_index_at full g (by scalar_tac),hr0,hr1,hr2,hsum,ho]
  · rw [eo,esum,er0,er1,er2,et,eiv]
    rfl

private theorem output_result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The actual from_fn output array calls only the four proved source cells. -/
theorem state_oracle_output_array (openings : StateOnlyPoseidonOpenings)
    (internal : Array aspis_core.field.QM31 16#usize)
    (leading full : Array aspis_core.field.QM31 4#usize)
    (block w0 w1 w2 : aspis_core.field.QM31)
    (pb p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (hpb : PreparedInv pb block) (hp0 : PreparedInv p0 w0)
    (hp1 : PreparedInv p1 w1) (hp2 : PreparedInv p2 w2)
    (hs : ∀ j, CanonQM31 (arrayAt openings.succ_z j))
    (hi : ∀ j, CanonQM31 (arrayAt internal j))
    (hl : ∀ j, CanonQM31 (arrayAt leading j)) (hf : ∀ j, CanonQM31 (arrayAt full j)) :
    ∃ out : Array aspis_core.field.QM31 4#usize, core.array.from_fn 4#usize
        evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full) = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g)=stateOracleValue openings internal leading full block w0 w1 w2 g) := by
  let c := (openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full)
  have hspec := core.array.from_fn.spec 4#usize
    evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 c
    (fun _ d => d=c)
    (fun k (r : aspis_core.field.QM31) => ∃ hk : k<4, CanonQM31 r ∧
      absQM31 r=stateOracleValue openings internal leading full block w0 w1 w2 ⟨k,hk⟩) rfl
    (by
      intro i d hid hd
      subst d
      obtain ⟨r,hr,cr,er⟩ := state_oracle_output_cell openings internal leading full block w0 w1 w2
        pb p0 p1 p2 hpb hp0 hp1 hp2 hs hi hl hf i (by exact hid)
      dsimp only [c]
      simp only [hr,WP.spec_ok,WP.uncurry']
      exact ⟨⟨hid,cr,er⟩,True.intro⟩)
  obtain ⟨out,ho,eo⟩ := output_result_of_spec _ _ hspec
  refine ⟨out,ho,?_,?_⟩
  · intro j
    have hlen : out.val.length=4 := out.property
    obtain ⟨hj,cj,ej⟩ := eo j.val (by have hbound : j.val<4 := j.isLt; omega)
    exact cj
  · intro g
    have hlen : out.val.length=4 := out.property
    obtain ⟨hg,cg,eg⟩ := eo g.val (by have := g.isLt; omega)
    exact eg

#print axioms state_oracle_output_cell
#print axioms state_oracle_output_array
end AspisRefine.Semantic
