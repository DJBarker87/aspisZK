import AspisSemBLeftDigest
import R0P.EmptyRoots
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec_empty {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The emitted `from_fn` copy is the identity on the underlying 8-word array. -/
theorem semB_m31_from_fn (a : Array U32 8#usize) :
    core.array.from_fn 8#usize
      empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31 a = .ok a := by
  have hs := core.array.from_fn.spec 8#usize
    empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31 a
    (fun _ g => g = a) (fun j v => ∃ hj : j < 8, v = a.val[j]'(by have := a.property; scalar_tac)) rfl
    (by
      intro i g hi hg; subst g
      have hidx : Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; scalar_tac)) := by
        simp [Array.index_usize, Array.getElem?_Usize_eq,
          List.getElem?_eq_getElem (by have := a.property; scalar_tac : i.val < a.val.length)]
      simp [empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut, hidx]
      exact by scalar_tac)
  obtain ⟨out, he, hout⟩ := result_of_spec_empty _ _ hs
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp [out.property, a.property]
  · intro j hj hj'
    obtain ⟨_, hval⟩ := hout j (by have := out.property; scalar_tac)
    exact hval

/-- Each frozen literal is canonical and agrees with the unchanged model table.
Only finite table lookup is reduced; no hash/field recurrence is evaluated. -/
theorem semB_empty_table (level : Fin 21) (j : Fin 8) :
    let a := arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
      ⟨level.val,by have := level.isLt; scalar_tac⟩
    CanonM31 (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩) ∧
    (arrayAt a ⟨j.val,by have := j.isLt; scalar_tac⟩).val=R0P.emptyRootsNat level j := by
  fin_cases level <;> fin_cases j <;>
    constructor <;> (try unfold CanonM31) <;> decide +kernel

/-- The native lookup, including the complementary out-of-bounds domain. -/
theorem SemBFact_empty_root
    (level : Usize) :
    if h : level.val<21 then
      ∃ out, empty_root level=.ok out ∧ (∀ j, CanonM31 (arrayAt out j)) ∧
        (∀ j : Fin 8, (arrayAt out ⟨j.val,by have := j.isLt; scalar_tac⟩).val=
          R0P.emptyRootsNat ⟨level.val,h⟩ j)
    else empty_root level=.fail .arrayOutOfBounds := by
  split_ifs with h
  · let a := arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨level.val,by scalar_tac⟩
    refine ⟨a,?_,?_,?_⟩
    · simp only [empty_root,array_index_at constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 level (by scalar_tac),bind_ok]
      exact semB_m31_from_fn a
    · intro j
      exact (semB_empty_table ⟨level.val,h⟩ ⟨j.val,by have := j.isLt; scalar_tac⟩).1
    · intro j
      exact (semB_empty_table ⟨level.val,h⟩ j).2
  · have hx : Array.index_usize constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 level =
        .fail .arrayOutOfBounds := by
      simp only [Array.index_usize,Array.getElem?_Usize_eq]
      rw [List.getElem?_eq_none (by simpa [constants.POOL_V1_PAIR_EMPTY_ROOTS_V1] using Nat.le_of_not_gt h)]
    simp only [empty_root,hx,bind_tc_eq,bind_fail]

#check semB_m31_from_fn
#check semB_empty_table
#check SemBFact_empty_root
#print axioms semB_m31_from_fn
#print axioms semB_empty_table
#print axioms SemBFact_empty_root
end AspisRefine.Semantic
