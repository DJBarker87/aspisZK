import FoldedRows
import Order

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

private def atKey (x : RowKeys) (i : ℕ) := (x.val[i]?.getD default).val
private def InOrder (x : RowKeys) (n : ℕ) :=
  ∀ k l : ℕ, k < l → l < n → atKey x k ≤ atKey x l

/-- During insertion only the key at the cursor may be less than a predecessor. -/
private def Inserting (x : RowKeys) (i n : ℕ) :=
  ∀ k l : ℕ, k < l → l < n → l ≠ i → atKey x k ≤ atKey x l

private theorem swap_insert (x : RowKeys) (j i : Usize) (eq : j.val+1 = i.val)
    (n : ℕ) (hi : i.val < n) (hn : n ≤ 21)
    (ord : Inserting x i.val n) (gt : get21 x j > get21 x i) :
    ∃ v, core.slice.Slice.swap x.to_slice j i = Result.ok v ∧
      Inserting (Array.from_slice x v) j.val n := by
  have ev := core.slice.Slice.swap_spec x.to_slice j i (by simp; omega) (by simp; omega)
  cases e : core.slice.Slice.swap x.to_slice j i <;> rw [e] at ev <;> simp at ev
  rename_i v
  obtain ⟨len,a,b,c⟩ := ev
  let y := Array.from_slice x v
  have val : y.val = v.val := by simp [y,Array.from_slice,len]
  have step (k : ℕ) : atKey y k =
      if k = j.val then atKey x i.val else if k = i.val then atKey x j.val else atKey x k := by
    unfold atKey
    rw [val]
    split
    · subst k; rw [a]
    rename_i h
    split
    · subst k; rw [b]
    rename_i g
    rw [c k h g]
  refine ⟨v,rfl,?_⟩
  change Inserting y j.val n
  intro k l kl ln ne
  change atKey x i.val < atKey x j.val at gt
  rw [step,step,ite_eq_right ne]
  split_ifs <;> first | omega | exact ord _ _ (by omega) (by omega) (by omega)

private theorem insert_sorted (x : RowKeys) (i : Usize) (n : ℕ)
    (hi : i.val < n) (hn : n ≤ 21) (ord : Inserting x i.val n) :
    ∃ y, insert_key_loop x 1#usize i = Result.ok y ∧ InOrder y n := by
  generalize hi' : i.val = fuel
  induction fuel using Nat.strong_induction_on generalizing x i with
  | h m ih =>
    by_cases ge : i ≥ 1#usize
    · let j := Usize.wrapping_sub i 1#usize
      have pos : 0 < i.val := ge
      have eq : j.val+1 = i.val := by rw [show j = predIx i by rfl,pred_val i pos]; omega
      have hj : j.val < 21 := by omega
      have lt : i.val < 21 := by omega
      by_cases gt : get21 x j > get21 x i
      · obtain ⟨s,swap,ok⟩ := swap_insert x j i eq n hi hn ord gt
        obtain ⟨y,run,p⟩ := ih j.val (by omega) (Array.from_slice x s) j (by omega) ok rfl
        refine ⟨y,?_,p⟩
        unfold insert_key_loop at run ⊢
        unfold j at hj gt swap run
        rw [loop]
        simp only [insert_key_loop.body,ge,↓reduceIte,bind_lift,get_ok x _ hj,get_ok x _ lt,
          bind_ok,gt,Array.to_slice_mut,swap,Aeneas.Std.uncurry]
        simpa only [insert_key_loop.body,Array.to_slice_mut,bind_lift,Aeneas.Std.uncurry,bind_ok] using run
      refine ⟨x,?_,?_⟩
      · unfold insert_key_loop
        unfold j at hj gt
        rw [loop]
        simp only [insert_key_loop.body,ge,↓reduceIte,bind_lift,get_ok x _ hj,get_ok x _ lt,bind_ok,gt]
      intro k l kl ln
      by_cases e : l = i.val
      · subst l
        have le : atKey x j.val ≤ atKey x i.val := Nat.le_of_not_gt gt
        rcases (show k < j.val ∨ k = j.val by omega) with h|rfl
        · exact le_trans (ord _ _ h (by omega) (by omega)) le
        exact le
      exact ord _ _ kl ln e
    · refine ⟨x,?_,?_⟩
      · unfold insert_key_loop
        rw [loop]
        simp only [insert_key_loop.body,ge,↓reduceIte,bind_ok]
      have h : ¬ 1 ≤ i.val := ge
      exact fun k l kl ln => ord k l kl ln (by omega)

private theorem last_pass (x : RowKeys) (i : Usize) (hi : i.val ≤ 21) (ord : InOrder x i.val) :
    ∃ y, merged_keys_f5_loop1_loop0 x 1#usize i = Result.ok y ∧ InOrder y 21 := by
  generalize hf : 21-i.val = fuel
  induction fuel generalizing i x with
  | zero =>
    have stop : ¬ i < 21#usize := show ¬ i.val < 21 by omega
    refine ⟨x,?_,by rwa [show 21 = i.val by omega]⟩
    unfold merged_keys_f5_loop1_loop0
    rw [loop]
    simp only [merged_keys_f5_loop1_loop0.body,QUERIES,stop,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : i.val < 21 := by omega
    have nxt := opening_inc i lt
    obtain ⟨v,a,p⟩ := insert_sorted x i (i.val+1) (by omega) lt
      (fun k l kl ln ne => ord k l kl (by omega))
    rw [← nxt] at p
    obtain ⟨y,tail,q⟩ := ih v (inc i) (by omega) p (by omega)
    refine ⟨y,?_,q⟩
    unfold merged_keys_f5_loop1_loop0 at tail ⊢
    rw [loop]
    simp only [merged_keys_f5_loop1_loop0.body,QUERIES,show i < 21#usize from lt,
      ↓reduceIte,insert_key,a,bind_ok,bind_lift]
    simpa only [merged_keys_f5_loop1_loop0.body,QUERIES,insert_key,bind_ok,bind_lift,inc] using tail

private theorem pass_step (x y : RowKeys) (i gap : Usize) (hi : i.val < 3)
    (atGap : Array.index_usize (Array.make 3#usize [9#usize,4#usize,1#usize]) i = Result.ok gap)
    (run : merged_keys_f5_loop1_loop0 x gap gap = Result.ok y) :
    merged_keys_f5_loop1 (passRange i) x = merged_keys_f5_loop1 (passRange (inc i)) y := by
  unfold merged_keys_f5_loop1
  rw [loop]
  simp only [merged_keys_f5_loop1.body,pass_next i hi,atGap,run,bind_ok,Aeneas.Std.uncurry]

theorem packed_sorted (q : Keys) (x : RowKeys) (run : merged_keys_f5 q = Result.ok x) :
    Monotone (fun j : Fin 21 => (at21 x j).val) := by
  obtain ⟨a,fill,_⟩ := row_fill q (Array.repeat 21#usize 0#u64) 0#usize
    (by decide) (fun j hj => (Nat.not_lt_zero j.val hj).elim)
  obtain ⟨b,eb,_⟩ := insert_pass a 9#usize 9#usize (by decide) (by decide)
  obtain ⟨c,ec,_⟩ := insert_pass b 4#usize 4#usize (by decide) (by decide)
  obtain ⟨z,ez,ord⟩ := last_pass c 1#usize (by decide)
    (by intro k l kl ln; change l < 1 at ln; omega)
  have e0 := pass_step a b 0#usize _ (by decide) rfl eb
  have e1 := pass_step b c 1#usize _ (by decide) rfl ec
  have e2 := pass_step c z 2#usize _ (by decide) rfl ez
  have done : core.iter.range.IteratorRange.next core.iter.range.StepUsize (passRange 3#usize) =
      Result.ok (none,passRange 3#usize) := by
    simp [core.iter.range.IteratorRange.next,passRange,core.iter.range.StepUsize,
      core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
  have endRun : merged_keys_f5_loop1 (passRange 3#usize) z = Result.ok z := by
    unfold merged_keys_f5_loop1
    rw [loop]
    simp only [merged_keys_f5_loop1.body,done,bind_ok,Aeneas.Std.uncurry]
  unfold openRange at fill
  simp only [merged_keys_f5,QUERIES,fill,bind_ok] at run
  change merged_keys_f5_loop1 (passRange 0#usize) a = _ at run
  rw [show inc 0#usize = 1#usize from UScalar.val_eq_imp _ _ (opening_inc _ (by decide))] at e0
  rw [show inc 1#usize = 2#usize from UScalar.val_eq_imp _ _ (opening_inc _ (by decide))] at e1
  rw [show inc 2#usize = 3#usize from UScalar.val_eq_imp _ _ (opening_inc _ (by decide))] at e2
  have eq : Result.ok x = Result.ok z := run.symm.trans (e0.trans (e1.trans (e2.trans endRun)))
  rw [Result.ok.injEq] at eq
  subst x
  intro i j hij
  rcases hij.eq_or_lt with rfl|lt
  · exact le_rfl
  exact ord i.val j.val lt j.isLt

#print axioms packed_sorted
end
end V2.Refine.Rev
