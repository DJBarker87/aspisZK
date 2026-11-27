import ColumnShape36c
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem u32_roundtrip36 (x : U32) : core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  unfold core.num.U32.from_le_bytes core.num.U32.to_le_bytes
  apply UScalar.eq_of_val_eq
  have key : ∀ (L : List (BitVec 8)) (hL : L = x.bv.toLEBytes) (hc : 8 * L.length = UScalarTy.U32.numBits),
      (BitVec.cast hc (BitVec.fromLEBytes L)).toNat = x.bv.toNat := by
    intro L hL hc; subst hL; simp [BitVec.fromLEBytes_toLEBytes]
  have hv : ∀ (l : List U8) (h : l.length = 4), (Array.from l (by simpa using h) : Array U8 4#usize).val = l := fun l h => Array.from_val l _
  exact key _ (by
    rw [hv _ (by simp [BitVec.toLEBytes_length])]
    simp [List.map_map, Function.comp_def, U8.bv])
    (by simp [Array.from_val, BitVec.toLEBytes_length])

theorem list_slice_cat36 {α : Type} (l0 l1 l2 l3 : List α) (h0 : l0.length = 4) (h1 : l1.length = 4)
    (h2 : l2.length = 4) (h3 : l3.length = 4) :
    (l0 ++ l1 ++ l2 ++ l3).slice 0 8 = l0 ++ l1 ∧ (l0 ++ l1 ++ l2 ++ l3).slice 8 16 = l2 ++ l3 ∧
    (l0 ++ l1).slice 0 4 = l0 ∧ (l0 ++ l1).slice 4 8 = l1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [List.slice, List.drop_append, List.take_append, h0, h1, h2, h3, List.take_of_length_le, List.take_of_length_le (show l2.length ≤ 8 by omega)]
  all_goals done

end I3
