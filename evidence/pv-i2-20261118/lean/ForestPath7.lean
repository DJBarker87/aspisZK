import TupleTotal7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def pathKind7 : PathSide7 → U8 → PoolV1PairCopyRowLinkKindV1
  | .current,l => .PrivatePathCurrent l
  | .left,l => .PrivatePathLeft l
  | .right,l => .PrivatePathRight l

def producerStart7 : PathSide7 → Usize
  | .right => 8#usize
  | _ => 0#usize

def consumerStart7 : PathSide7 → Usize
  | .current => 1#usize
  | .left => 0#usize
  | .right => 8#usize

def consumerTweak7 : PathSide7 → Bool
  | .right => true
  | _ => false

/-- The actual forest constructor's two successful tuple returns. -/
theorem forest_path_constructor7 legacy scheduled id link side level
    (hk : scheduled.kind = pathKind7 side level)
    (h : forest_copy_link legacy scheduled id = ok (.Ok link)) :
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells
      (UScalar.cast .Usize scheduled.producer_row) (producerStart7 side) 8#usize false = ok link.producer ∧
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells
      (UScalar.cast .Usize scheduled.consumer_row) (consumerStart7 side) 8#usize (consumerTweak7 side) = ok link.consumer := by
  unfold forest_copy_link at h
  rw [hk] at h
  cases side <;>
    simp only [pathKind7,path_kind,lift,bind_ok,↓reduceIte,
      core.convert.num.FromUsizeU16.from,producerStart7,consumerStart7,consumerTweak7] at h ⊢
  all_goals
    obtain ⟨producer,hp,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨consumer,hc,h⟩ := I1.bind_returns _ _ _ h
    split at h
    · simp at h
    · split at h
      · simp at h
      · try simp only [lift,bind_ok] at h
        cases Result.ok_injective h
        exact ⟨hp,hc⟩

#print axioms forest_path_constructor7
end I2
