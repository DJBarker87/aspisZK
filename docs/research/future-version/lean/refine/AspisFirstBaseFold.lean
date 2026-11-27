import AspisFirstLazyBounds
import AspisGeometryNoWrap

set_option maxHeartbeats 600000

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseFoldValue (x : U64) : U64 :=
  U64.wrapping_add (x &&& aspis_r1_cost_probe.verifier.candidate.one_tx.P64)
    (U64.wrapping_shr x 31#u32)

theorem first_base_fold_value (x : U64) :
    (firstBaseFoldValue x).val = mersenneFold x.val ∧
    (firstBaseFoldValue x).val ≤ 10737418238 ∧
    ((firstBaseFoldValue x).val : M31Exact) = (x.val : M31Exact) := by
  obtain ⟨y,hy,hv,hb,he⟩ := first_base_fold_scalar x
  have hh : firstBaseFoldValue x = y := by
    simpa only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure_1.Insts.CoreOpsFunctionFnTupleU64U64.call,
      bind_lift,Result.ok.injEq,firstBaseFoldValue] using hy
  rw [hh]
  exact ⟨hv,hb,he⟩

/-- Eight independent scalar folds, matching one emitted loop step. -/
def firstBaseFoldBlock (acc : Array U64 416#usize) (t : Usize) : Array U64 416#usize :=
  let b := Usize.wrapping_mul 8#usize t
  let a0 := Aeneas.Std.Array.set acc b (firstBaseFoldValue (acc.val[b.val]!))
  let a1 := Aeneas.Std.Array.set a0 (Usize.wrapping_add b 1#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 1#usize).val]!))
  let a2 := Aeneas.Std.Array.set a1 (Usize.wrapping_add b 2#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 2#usize).val]!))
  let a3 := Aeneas.Std.Array.set a2 (Usize.wrapping_add b 3#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 3#usize).val]!))
  let a4 := Aeneas.Std.Array.set a3 (Usize.wrapping_add b 4#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 4#usize).val]!))
  let a5 := Aeneas.Std.Array.set a4 (Usize.wrapping_add b 5#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 5#usize).val]!))
  let a6 := Aeneas.Std.Array.set a5 (Usize.wrapping_add b 6#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 6#usize).val]!))
  let a7 := Aeneas.Std.Array.set a6 (Usize.wrapping_add b 7#usize) (firstBaseFoldValue (acc.val[(Usize.wrapping_add b 7#usize).val]!))
  a7

/-- One actual base_fold body step. All addresses are proved nonwrapping
from t < 52; distinct entries are read from the original block. -/
theorem first_base_fold_step (acc : Array U64 416#usize) (t : Usize)
    (ht : t.val < 52) :
    ∃ next, next.val = t.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold_loop.body acc t =
        Result.ok (.cont (firstBaseFoldBlock acc t,next)) ∧
      ∀ j (hj : j < 416),
        (firstBaseFoldBlock acc t).val[j]'(by simp; omega) =
          if 8*t.val ≤ j ∧ j < 8*t.val+8 then
            firstBaseFoldValue (acc.val[j]'(by simp; omega))
          else acc.val[j]'(by simp; omega) := by
  have hm : (Usize.wrapping_mul 8#usize t).val = 8*t.val := by
    apply geometry_small_mul
    change 8*t.val < 4294967296
    omega
  have ha (k : Usize) (hk : k.val ≤ 7) :
      (Usize.wrapping_add (Usize.wrapping_mul 8#usize t) k).val = 8*t.val+k.val := by
    rw [geometry_small_add,hm]
    rw [hm]; omega
  have hn : (Usize.wrapping_add t 1#usize).val = t.val+1 := by
    rw [geometry_small_add,UScalar.ofNatCore_val_eq]
    change t.val+1 < 4294967296
    omega
  have la : acc.val.length = 416 := by simp
  have hsize : 65535 < Usize.size := by
    have hh := UScalar.hSize 65535#usize
    simpa only [UScalar.size_UScalarTyUsize,UScalar.ofNatCore_val_eq] using hh
  have ht' : t < 52#usize := ht
  refine ⟨Usize.wrapping_add t 1#usize,hn,?_,?_⟩
  · simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold_loop.body,
      ht',ite_true,bind_lift]
    simp (disch := omega) [Array.index_usize,Array.update,Aeneas.Std.Array.set,firstBaseFoldBlock,
      firstBaseFoldValue,hm,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),ha 4#usize (by decide),ha 5#usize (by decide),ha 6#usize (by decide),ha 7#usize (by decide),getElem!_pos,Nat.mod_eq_of_lt]
  · intro j hj
    by_cases hr : 8*t.val ≤ j ∧ j < 8*t.val+8
    · have hc : j = 8*t.val+0 ∨ j = 8*t.val+1 ∨ j = 8*t.val+2 ∨ j = 8*t.val+3 ∨ j = 8*t.val+4 ∨ j = 8*t.val+5 ∨ j = 8*t.val+6 ∨ j = 8*t.val+7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp (disch := omega) [firstBaseFoldBlock,Aeneas.Std.Array.set_val_eq,List.getElem_set,
        getElem!_pos,Nat.mod_eq_of_lt,hm,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),ha 4#usize (by decide),ha 5#usize (by decide),ha 6#usize (by decide),ha 7#usize (by decide)]
    · simp (disch := omega) [firstBaseFoldBlock,Aeneas.Std.Array.set_val_eq,List.getElem_set,
        getElem!_pos,Nat.mod_eq_of_lt,hm,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),ha 4#usize (by decide),ha 5#usize (by decide),ha 6#usize (by decide),ha 7#usize (by decide),hr]

#print axioms first_base_fold_value
#print axioms first_base_fold_step
end AspisRefine
