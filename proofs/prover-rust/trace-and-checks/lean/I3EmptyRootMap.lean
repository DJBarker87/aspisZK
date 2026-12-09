import I3MapSpecializations
import I3DigestReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

abbrev publicEmptyTable := aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1

theorem public_empty_words_canonical : ∀ row ∈ publicEmptyTable.val, ∀ q ∈ row.val, CanonM31 q := by
  simp [publicEmptyTable,aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1,
    Array.make_val,CanonM31,P]

theorem empty_root_readback (level : Usize)
    (output : Array aspis_core.field.M31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level=ok output) :
    (∀ q ∈ output.val, CanonM31 q) ∧ ∀ i : Fin 8, output[i.val]! =(publicEmptyTable[level.val]!)[i.val]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root at success
  obtain ⟨raw,hraw,success⟩ := I1.bind_returns _ _ _ success
  have cr := I1.array_index_preserves (fun r => ∀ q ∈ r.val, CanonM31 q)
    publicEmptyTable public_empty_words_canonical level raw hraw
  have er := I2.index_read publicEmptyTable level raw hraw
  have mapped : ∀ i : Fin 8, output[i.val]! =raw[i.val]! := by
    have h := I2.from_fn_indexed 8#usize
      aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      (fun j x => x = raw[j]!) (fun c => c = raw) raw output rfl
      (by
        rintro c i x c' rfl hi hcall
        dsimp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31] at hcall
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut at hcall
        obtain ⟨v, hv, hcall⟩ := I1.bind_returns _ _ _ hcall
        cases Result.ok_injective hcall
        exact ⟨I2.index_read c i x hv, rfl⟩)
      success
    intro i; exact h i.val i.isLt
  refine ⟨array_all_from_read output CanonM31 (fun i => ?_),?_⟩
  · rw [mapped i]
    simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonM31 _ cr i.val (by rw [raw.property]; exact i.isLt)
  · intro i
    rw [mapped i,er]

#print axioms public_empty_words_canonical
#print axioms empty_root_readback
end I3
