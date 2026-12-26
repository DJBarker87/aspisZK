import KeyInsert
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format

abbrev passRange (i : Usize) : core.ops.range.Range Usize := ⟨i,3#usize⟩

theorem pass_next (i : Usize) (hi : i.val < 3) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (passRange i) =
      Result.ok (some i,passRange (inc i)) := by
  simp [core.iter.range.IteratorRange.next,passRange,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.clone.CloneUsize,core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt,core.iter.range.UScalarStep.forward_checked,hi]
  have small : 3 ≤ UScalar.max .Usize := by scalar_tac
  rw [dite_eq_left (hi.trans_le small),bind_ok]
  dsimp only
  congr 3
  symm
  exact usize_wrapping_add_eq _ _ _ rfl

theorem gap_at (i : Usize) (hi : i.val < 3) :
    ∃ gap, Array.index_usize (Array.make 3#usize [9#usize,4#usize,1#usize]) i = Result.ok gap ∧
      0 < gap.val ∧ gap.val ≤ 21 := by
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with a | a | a
  · rw [show i = 0#usize from UScalar.val_eq_imp _ _ a]
    exact ⟨9#usize,rfl,by decide,by decide⟩
  · rw [show i = 1#usize from UScalar.val_eq_imp _ _ a]
    exact ⟨4#usize,rfl,by decide,by decide⟩
  · rw [show i = 2#usize from UScalar.val_eq_imp _ _ a]
    exact ⟨1#usize,rfl,by decide,by decide⟩

theorem three_passes (x : RowKeys) (i : Usize) (hi : i.val ≤ 3) :
    ∃ y, merged_keys_f5_loop1 (passRange i) x = Result.ok y ∧ rowPerm x y := by
  generalize hf : 3-i.val = fuel
  induction fuel generalizing x i with
  | zero =>
    have eq : i = 3#usize := UScalar.val_eq_imp _ _ (show i.val = 3 by omega)
    subst i
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (passRange 3#usize) =
        Result.ok (none,passRange 3#usize) := by
      simp [core.iter.range.IteratorRange.next,passRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    refine ⟨x,?_,row_refl _⟩
    unfold merged_keys_f5_loop1
    rw [loop]
    simp only [merged_keys_f5_loop1.body,done,bind_ok,Aeneas.Std.uncurry]
  | succ n ih =>
    have lt : i.val < 3 := by omega
    have nxt := opening_inc i (by omega)
    obtain ⟨g,hg,lo,up⟩ := gap_at i lt
    obtain ⟨v,ev,p⟩ := insert_pass x g g lo up
    obtain ⟨y,tail,q⟩ := ih v (inc i) (by omega) (by omega)
    refine ⟨y,?_,row_trans p q⟩
    have step : merged_keys_f5_loop1.body (passRange i) x =
        Result.ok (.cont (passRange (inc i),v)) := by
      simp only [merged_keys_f5_loop1.body,pass_next i lt,hg,ev,bind_ok,Aeneas.Std.uncurry]
    unfold merged_keys_f5_loop1 at tail ⊢
    rw [loop]
    simp only [step,bind_ok]
    exact tail

#print axioms pass_next
#print axioms gap_at
#print axioms three_passes
end
end V2.Refine
