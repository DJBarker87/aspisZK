import KeyRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format

theorem fold_keys (x : RowKeys) (i : Usize) (hi : i.val ≤ 21) :
    ∃ y, merged_merkle_f5_loop (openRange i) x = Result.ok y ∧
      ∀ j : Fin 21, at21 y j = if j.val < i.val then at21 x j else rowFold (at21 x j) := by
  generalize hf : 21-i.val = fuel
  induction fuel generalizing i x with
  | zero =>
    have e : i = 21#usize := UScalar.val_eq_imp _ _ (show i.val = 21 by omega)
    subst i
    have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (openRange 21#usize) =
        Result.ok (none,openRange 21#usize) := by
      simp [core.iter.range.IteratorRange.next,openRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    refine ⟨x,?_,fun j => by rw [ite_eq_left (show j.val < (21#usize).val from j.isLt)]⟩
    unfold merged_merkle_f5_loop
    rw [loop]
    simp only [merged_merkle_f5_loop.body,done,bind_ok,Aeneas.Std.uncurry]
  | succ n ih =>
    have lt : i.val < 21 := by omega
    have nxt := opening_inc i lt
    let v := rowFold (get21 x i)
    have upd : Array.index_mut_usize x i = Result.ok (get21 x i,put x i) := by
      simp [Array.index_mut_usize,get_ok _ _ lt]
    have step : merged_merkle_f5_loop.body (openRange i) x =
        Result.ok (.cont (openRange (inc i),put x i v)) := by
      simp only [merged_merkle_f5_loop.body,next_opening i lt,bind_ok,bind_lift,
        upd,Aeneas.Std.uncurry,v,rowFold,pack]
    obtain ⟨y,tail,ready⟩ := ih (put x i v) (inc i) (by omega) (by omega)
    refine ⟨y,?_,?_⟩
    · unfold merged_merkle_f5_loop at tail ⊢
      rw [loop]
      simp only [step,bind_ok]
      exact tail
    intro j
    rw [ready,nxt]
    by_cases e : j.val = i.val
    · simp [e,at21,put,Aeneas.Std.Array.set,lt,v,get21]
    have un : at21 (put x i v) j = at21 x j := by
      simp [at21,put,Aeneas.Std.Array.set,e,Ne.symm e]
    simp only [un,show (j.val < i.val+1) = (j.val < i.val) by apply propext; omega]

def unpacked (k : U64) (index row : ℕ) :=
  (UScalar.cast .U32 (U64.wrapping_shr k 8#u32)).val = index ∧
    (UScalar.cast .Usize (k &&& 255#u64)).val = row

theorem opening_permutation (q : Keys) :
    ∃ x y, ∃ (p : Fin 21 ≃ Fin 21), merged_keys_f5 q = Result.ok x ∧
      merged_merkle_f5_loop (openRange 0#usize) x = Result.ok y ∧
      ∀ j : Fin 21, unpacked (at21 x j) (at21 q (p j)).val (p j).val ∧
        unpacked (at21 y j) ((at21 q (p j)).val/4) (p j).val := by
  obtain ⟨x,p,first,eq⟩ := merged_rows q
  obtain ⟨y,last,fold⟩ := fold_keys x 0#usize (by decide)
  refine ⟨x,y,p,first,last,fun j => ?_⟩
  have lt : (at21 q (p j)).val < 4294967296 := by have := U32.le_max (at21 q (p j)); omega
  have h := (p j).isLt
  rw [fold,UScalar.ofNatCore_val_eq,ite_eq_right (Nat.not_lt_zero j.val)]
  exact ⟨unpack_code _ _ _ (eq j) lt h,unpack_code _ _ _ (row_fold _ _ _ (eq j) lt h) (by omega) h⟩

#print axioms fold_keys
#print axioms opening_permutation
end
end V2.Refine
