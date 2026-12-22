import Contracts8
import Aux11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open V2.Prover8 core.iter.traits.iterator fee_conservation
abbrev AnySpec := IteratorAnySpec (@Iterator.any.default)
abbrev State := core.ops.range.Range Usize × is_partial_bit_cell.closure

def anyBody (st : State) :
    Option (ControlFlow State (Bool × core.ops.range.Range Usize)) := do
  let (a,t) ← successor st.1
  match a with
  | none => some (.done (false,t))
  | some x =>
    let (b,g) ← (do
      let (i,row,col) := st.2
      let (r,c) ← bitCell i x
      if r = row then some (decide (c = col),st.2) else some (false,st.2))
    if b then some (.done (true,t)) else some (.cont (t,g))

def partialBit (base row col : Usize) : Option Bool := do
  let (b,_) ← iterateN anyBody 31 (⟨0#usize,30#usize⟩,base,row,col)
  some b

theorem partialBit_ok (lib : AnySpec) (base row col : Usize) :
    Sim (is_partial_bit_cell base row col) (partialBit base row col) := by
  unfold is_partial_bit_cell partialBit
  erw [lib.any_eq]
  refine seq ?_ (fun ⟨_,_⟩ => ret _)
  unfold runAny
  apply repeat_ok
  rintro ⟨r,i,u,v⟩
  unfold anyBody
  refine seq (successor_ok _) ?_
  rintro ⟨_|x,t⟩
  · exact ret _
  · dsimp only [is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool,
      is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut]
    refine seq ?_ ?_
    · refine seq (bitCell_ok _ _) ?_
      rintro ⟨a,b⟩
      change Sim (if a = u then ok (decide (b = v), ((i,u,v) : is_partial_bit_cell.closure))
        else ok (false,(i,u,v))) _
      dsimp only
      split <;> exact ret _
    · rintro ⟨b,g⟩
      cases b <;> exact ret _

#print axioms partialBit_ok
end
end V2.Prover11
