import KeySwap
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format

theorem gap_step (j gap : Usize) (ge : j ≥ gap) :
    (Usize.wrapping_sub j gap).val = j.val-gap.val := by
  have b := j.hBounds
  change gap.val ≤ j.val at ge
  rw [Usize.wrapping_sub_val_eq,UScalar.size_def]
  rw [show j.val + (2^UScalarTy.Usize.numBits-gap.val) = (j.val-gap.val) + 2^UScalarTy.Usize.numBits by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem insert_row (x : RowKeys) (i gap : Usize) (hi : i.val < 21) (pos : 0 < gap.val) :
    ∃ y, insert_key_loop x gap i = Result.ok y ∧ rowPerm x y := by
  generalize hi' : i.val = fuel
  induction fuel using Nat.strong_induction_on generalizing x i with
  | h n ih =>
    by_cases ge : i ≥ gap
    · let j := Usize.wrapping_sub i gap
      have hge : gap.val ≤ i.val := ge
      have e : j.val = i.val-gap.val := gap_step i gap ge
      have hj : j.val < 21 := by omega
      by_cases gt : get21 x j > get21 x i
      · obtain ⟨s,swap,perm⟩ := swap_row x j i hj hi
        obtain ⟨y,run,p⟩ := ih j.val (by omega) (Array.from_slice x s) j hj rfl
        refine ⟨y,?_,row_trans perm p⟩
        unfold insert_key_loop at run ⊢
        unfold j at hj gt swap run
        have step : insert_key_loop.body gap x i =
            Result.ok (.cont (Array.from_slice x s,Usize.wrapping_sub i gap)) := by
          simp only [insert_key_loop.body,ge,↓reduceIte,bind_lift,get_ok x _ hj,get_ok x _ hi,
            bind_ok,gt,Array.to_slice_mut,swap,Aeneas.Std.uncurry]
        rw [loop]
        simp only [step,bind_ok]
        exact run
      · refine ⟨x,?_,row_refl _⟩
        unfold insert_key_loop
        unfold j at hj gt
        rw [loop]
        simp only [insert_key_loop.body,ge,↓reduceIte,bind_lift,get_ok x _ hj,get_ok x _ hi,bind_ok,gt]
    · refine ⟨x,?_,row_refl _⟩
      unfold insert_key_loop
      rw [loop]
      simp only [insert_key_loop.body,ge,↓reduceIte,bind_ok]

theorem insert_pass (x : RowKeys) (gap i : Usize) (pos : 0 < gap.val) (hi : i.val ≤ 21) :
    ∃ y, merged_keys_f5_loop1_loop0 x gap i = Result.ok y ∧ rowPerm x y := by
  generalize hf : 21-i.val = fuel
  induction fuel generalizing i x with
  | zero =>
    have stop : ¬ i < 21#usize := show ¬ i.val < 21 by omega
    refine ⟨x,?_,row_refl _⟩
    unfold merged_keys_f5_loop1_loop0
    rw [loop]
    simp only [merged_keys_f5_loop1_loop0.body,QUERIES,stop,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : i.val < 21 := by omega
    have nxt := opening_inc i lt
    obtain ⟨v,a,p⟩ := insert_row x i gap lt pos
    obtain ⟨y,tail,q⟩ := ih v (inc i) (by omega) (by omega)
    refine ⟨y,?_,row_trans p q⟩
    unfold merged_keys_f5_loop1_loop0 at tail ⊢
    have step : merged_keys_f5_loop1_loop0.body gap x i = Result.ok (.cont (v,inc i)) := by
      simp only [merged_keys_f5_loop1_loop0.body,QUERIES,show i < 21#usize from lt,
        ↓reduceIte,insert_key,a,bind_ok,bind_lift,inc]
    rw [loop]
    simp only [step,bind_ok]
    exact tail

#print axioms gap_step
#print axioms insert_row
#print axioms insert_pass
end
end V2.Refine
