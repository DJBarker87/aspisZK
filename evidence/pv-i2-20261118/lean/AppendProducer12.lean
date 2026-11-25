import AppendInitial12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def appendProducer12 (level : U32) : Usize := usizen9 (33+level.val)

theorem append_producer_val12 level (hl : level.val<20) : (appendProducer12 level).val=33+level.val :=
  usizen9_val _ (by omega)

theorem append_current_writer12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    w p (level : U32) current block (hl : level.val<20)
    (hcur : app_cur_r w p level = ok current)
    (hw : rust_writer_chain w p (appendProducer12 level) = ok block) :
    ∀ k, k<8 → block[176+k]! = current[k]! := by
  have producer := append_producer_val12 level hl
  have nk : node_kind (appendProducer12 level) = ok true :=
    node_kind_true_draft std _ (Or.inr (by rw [producer]; omega))
  obtain ⟨left,right,hchildren⟩ := writer_children_exists12 w p (appendProducer12 level) block nk hw
  have digest : node_digest_r left right = ok current := by
    by_cases zero : level=0#u32
    · have node : appendProducer12 level = 33#usize := by
        apply UScalar.eq_of_val_eq
        rw [producer,zero]
        rfl
      rw [node] at hchildren
      rw [app_cur_r] at hcur
      simp only [zero,↓reduceIte] at hcur
      exact out_pair_children_digest12 w p left right current hchildren hcur
    · have nz : level.val≠0 := by intro h; exact zero (UScalar.eq_of_val_eq h)
      let prev := U32.wrapping_sub level 1#u32
      have pv : prev.val=level.val-1 := I1.sub32_no_wrap level 1#u32 (by change 1≤level.val; omega)
      have hp : prev.val<20 := by rw [pv]; omega
      have node : appendProducer12 level = appendNode12 prev := by
        apply UScalar.eq_of_val_eq
        rw [producer,append_node_val12 prev hp,pv]
        omega
      rw [node,append_children_expr12 platform w p prev hp] at hchildren
      rw [app_cur_r] at hcur
      simp only [zero,↓reduceIte,lift,bind_ok] at hcur
      obtain ⟨old,ho,hcur⟩ := I1.bind_returns _ _ _ hcur
      obtain ⟨sib,hs,hcur⟩ := I1.bind_returns _ _ _ hcur
      obtain ⟨bit,hb,hcur⟩ := I1.bind_returns _ _ _ hcur
      obtain ⟨⟨l,r⟩,hord,hcur⟩ := I1.bind_returns _ _ _ hcur
      change app_cur_r w p prev = ok old at ho
      change app_sib_r p prev = ok sib at hs
      change app_bit_r p prev = ok bit at hb
      rw [ho] at hchildren
      simp only [bind_ok] at hchildren
      rw [hs] at hchildren
      simp only [bind_ok] at hchildren
      rw [hb] at hchildren
      simp only [bind_ok] at hchildren
      rw [hord] at hchildren
      have pair := Result.ok_injective hchildren
      have le : l=left := congrArg Prod.fst pair
      have re : r=right := congrArg Prod.snd pair
      simpa only [le,re,Aeneas.Std.uncurry] using hcur
  exact writer_node_digest_read platform w p (appendProducer12 level) block left right current nk hchildren hw digest

#print axioms append_current_writer12
end I2
