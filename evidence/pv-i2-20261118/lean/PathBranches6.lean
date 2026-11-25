import SelectorDraft6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

theorem path_successor_writer_draft (row : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) (l : Usize) (hl : l.val < 23) block
    (hw : rust_writer_chain w p (pathNode l) = ok block) :
    ∀ k, k < 8 → block[176+k]! = (cur[(l.wrapping_add 1#usize).val]!)[k]! :=
  path_successor_writer platform w p cur left right h l hl block
    (path_node_kind_draft row platform l (by omega)) hw

theorem path_initial_writer_draft (row : StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) block
    (hw : rust_writer_chain w p 3#usize = ok block) :
    ∀ k, k < 8 → block[176+k]! = (cur[0]!)[k]! :=
  path_initial_writer platform w p cur left right h block
    (initial_node_kind_draft row) (initial_zero_kind_draft row p) hw

#print axioms path_successor_writer_draft
#print axioms path_initial_writer_draft
end I2
