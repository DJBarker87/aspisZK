import AspisSemanticPoseidonGroupSlice
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Zero-extended source lane, before the existing four-way packing. -/
def preweightedLane {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start source : Nat) : aspis_core.field.QM31 :=
  if h : start ≤ source ∧ source < start+N.val then
    arrayAt a ⟨source-start,by omega⟩ else aspis_core.field.QM31.ZERO

/-- All bounded preweighted addresses are exact, independently of word width. -/
theorem preweighted_offsets {N : Usize} (start g k : Usize)
    (h : start.val+N.val≤96) (hg : g.val<24) (hk : k.val<4) :
    (Usize.wrapping_mul 4#usize g).val=4*g.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) k).val=4*g.val+k.val ∧
    (Usize.wrapping_add start N).val=start.val+N.val := by
  have hw : 96 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 96 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hm : (Usize.wrapping_mul 4#usize g).val=4*g.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [show (4#usize).val=4 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm,?_,?_⟩
  · rw [Usize.wrapping_add_val_eq,hm]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by omega)

/-- The actual captured closure reads exactly its zero-extended source lane. -/
theorem preweighted_cell {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g k : Usize) (h : start.val+N.val≤96) (hg : g.val<24) (hk : k.val<4) :
    add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      (g,start,a) k = .ok (preweightedLane a start.val (4*g.val+k.val),(g,start,a)) := by
  obtain ⟨hm,hs,he⟩ := preweighted_offsets (N:=N) start g k h hg hk
  let source := Usize.wrapping_add (Usize.wrapping_mul 4#usize g) k
  by_cases hlow : start.val ≤ 4*g.val+k.val
  · by_cases hhigh : 4*g.val+k.val < start.val+N.val
    · have sub : (Usize.wrapping_sub source start).val=4*g.val+k.val-start.val := by
        rw [Usize.wrapping_sub_val_eq]
        rw [show source.val=4*g.val+k.val from hs]
        have hw : 96 < UScalar.size UScalarTy.Usize := by
          rw [UScalar.size_def]
          change 96 < 2^System.Platform.numBits
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
        rw [show 4*g.val+k.val+(UScalar.size UScalarTy.Usize-start.val) =
            (4*g.val+k.val-start.val)+UScalar.size UScalarTy.Usize from by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have ix := array_index_at a (Usize.wrapping_sub source start) (by rw [sub]; omega)
      simp only [add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        lift,bind_ok]
      change (if source ≥ start then _ else _) = _
      rw [if_pos (show source ≥ start from by change start.val≤source.val; rw [hs]; exact hlow)]
      rw [if_pos (show source < Usize.wrapping_add start N from by change source.val<_ ; rw [hs,he]; exact hhigh)]
      rw [ix,bind_ok]
      simp only [preweightedLane,dif_pos (show start.val≤4*g.val+k.val ∧ 4*g.val+k.val<start.val+N.val from ⟨hlow,hhigh⟩)]
      congr 2
      congr 1
      exact Fin.ext sub
    · simp only [add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        lift,bind_ok]
      change (if source ≥ start then _ else _) = _
      rw [if_pos (show source ≥ start from by change start.val≤source.val; rw [hs]; exact hlow)]
      rw [if_neg (show ¬source < Usize.wrapping_add start N from by change ¬source.val<_ ; rw [hs,he]; exact hhigh)]
      simp only [preweightedLane,dif_neg (by omega : ¬(start.val≤4*g.val+k.val ∧ 4*g.val+k.val<start.val+N.val))]
  · simp only [add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok]
    change (if source ≥ start then _ else _) = _
    rw [if_neg (show ¬source ≥ start from by change ¬start.val≤source.val; rw [hs]; exact hlow)]
    simp only [preweightedLane,dif_neg (by omega : ¬(start.val≤4*g.val+k.val ∧ 4*g.val+k.val<start.val+N.val))]

#print axioms preweighted_offsets
#print axioms preweighted_cell
end AspisRefine.Semantic
