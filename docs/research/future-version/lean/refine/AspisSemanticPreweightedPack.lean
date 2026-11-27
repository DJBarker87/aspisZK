import AspisSemanticPreweightedCells
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The real from_fn constructs the four zero-extended window lanes. -/
theorem preweighted_lanes {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Usize) (h : start.val+N.val≤96) (hg : g.val<24) :
    ∃ lanes : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize
        (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (g,start,a) = .ok lanes ∧
      ∀ j, arrayAt lanes j = preweightedLane a start.val (4*g.val+j.val) := by
  have hs := core.array.from_fn.spec 4#usize
    (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
    (g,start,a) (fun _ c => c=(g,start,a))
    (fun k (r : aspis_core.field.QM31) => r=preweightedLane a start.val (4*g.val+k)) rfl
    (by
      intro i c hi hc
      subst c
      have he := preweighted_cell a start g i h hg hi
      simp only [he,WP.spec_ok,WP.uncurry']
      exact ⟨True.intro,True.intro⟩)
  obtain ⟨lanes,hl,el⟩ := result_of_spec _ _ hs
  exact ⟨lanes,hl,fun j => el j.val (by have := j.isLt; have := lanes.property; omega)⟩

/-- Packing contribution for one group, using the unchanged model basis. -/
def preweightedGroup {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Nat) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => absQM31 (preweightedLane a start (4*g+k.val)))

/-- Both source construction and pack succeed on the bounded canonical domain. -/
theorem preweighted_pack {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Usize) (h : start.val+N.val≤96) (hg : g.val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ lanes out, core.array.from_fn 4#usize
        (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (g,start,a) = .ok lanes ∧
      aspis_core.field.qm31_pack_base4 (Array.to_slice lanes) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=preweightedGroup a start.val g.val := by
  obtain ⟨lanes,hl,el⟩ := preweighted_lanes a start g h hg
  have cl : ∀ x ∈ (Array.to_slice lanes).val, CanonQM31 x := by
    intro x hx
    simp only [Array.to_slice,Slice.from_val] at hx
    obtain ⟨k,hk,hx⟩ := List.mem_iff_getElem.mp hx
    rw [← hx]
    change CanonQM31 (arrayAt lanes ⟨k,by have := lanes.property; omega⟩)
    rw [el]
    unfold preweightedLane
    split
    · exact hc _
    · exact qm31_zero_canon
  obtain ⟨out,ho,co,eo⟩ := qm31_pack_base4_refines (Array.to_slice lanes)
    (by simp only [Array.to_slice,Slice.from_val]; have := lanes.property; scalar_tac) cl
  refine ⟨lanes,out,hl,ho,co,?_⟩
  have ll : lanes.val=List.ofFn (fun k : Fin 4 => preweightedLane a start.val (4*g.val+k.val)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]; have := lanes.property; scalar_tac
    · intro k hk hk'
      simpa only [arrayAt,List.getElem_ofFn] using el ⟨k,by have := lanes.property; omega⟩
  rw [eo]
  simp only [Array.to_slice,Slice.from_val]
  rw [ll]
  simp [qm31PackModel,preweightedGroup,List.ofFn_succ,R0P.poseidonPackingFormula]

#print axioms preweighted_lanes
#print axioms preweighted_pack
end AspisRefine.Semantic
