import RegistryShiftStep10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem shifted_schedule_total10 (platform : I1.PlatformWord64)
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hn : input.val.length ≤ 200) :
    ∃ out, build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 input 0#usize = ok out ∧
      out.val = input.val.map shiftScheduled10 := by
  have total : build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 input 0#usize ⦃
      out => out.val = input.val.map shiftScheduled10 ⦄ := by
    unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop0
    apply loop.spec_decr_nat (fun s => input.val.length-s.2.val)
      (fun s => ∃ he : s.1.val.length = input.val.length,
        s.2.val ≤ input.val.length ∧ ∀ k (hk : k < input.val.length),
          (s.1.val[k]'(by omega)) =
            if k < s.2.val then shiftScheduled10 input.val[k] else input.val[k])
    · rintro ⟨buf,i⟩ ⟨he,hi,point⟩
      dsimp only at he hi point ⊢
      by_cases hit : i.val < buf.val.length
      · rw [shift_loop_step10 platform buf i hit]
        simp only [spec_ok]
        have iv : i.val < input.val.length := by omega
        have read : buf.val[i.val] = input.val[i.val] := by simpa using point i.val iv
        have step := wrap_add_small platform i 1#usize (by simp; omega)
        change (i.wrapping_add 1#usize).val = i.val+1 at step
        refine ⟨⟨?_,by rw [step]; omega,?_⟩,by rw [step]; omega⟩
        · simp only [alloc.vec.Vec.set_val_eq,List.length_set,he]
        · intro k hk
          rw [step]
          by_cases eq : k = i.val
          · subst k
            simp only [alloc.vec.Vec.set_val_eq,List.getElem_set_self,read,show i.val < i.val+1 by omega,↓reduceIte]
          · have neq : i.val ≠ k := Ne.symm eq
            simp only [alloc.vec.Vec.set_val_eq,List.getElem_set_ne neq]
            rw [point k hk]
            by_cases lt : k < i.val <;> simp [lt,show (k < i.val+1) ↔ k < i.val by omega]
      · unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body
        have hlt : ¬i < alloc.vec.Vec.len buf := by simpa [alloc.vec.Vec.len] using hit
        simp only [hlt,↓reduceIte,spec_ok]
        apply List.ext_getElem
        · simpa using he
        · intro k hk hk'
          rw [List.getElem_map]
          have kl : k < input.val.length := by omega
          simpa only [show k < i.val by omega,↓reduceIte] using point k kl
    · refine ⟨rfl,by simp,?_⟩
      intro k hk
      simp
  exact spec_return7 _ _ total

#print axioms shifted_schedule_total10
end I2
