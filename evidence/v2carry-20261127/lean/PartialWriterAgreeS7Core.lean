import PartialWriterCellsS7Core
import ColumnsTransport

/-! Lockstep agreement of the literal emitted partial-bit writer.  Two banks that
agree in shape and on every row at or after L stay in agreement after the same
writer call, provided every written cell lies at a row at or after L.  The written
bit depends only on the shared `amount` and `bit`; no concrete reduction. -/
namespace I2.PartialWriterAgreeS7Core
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open PartialWriterFrameS7Core PartialWriterCellsS7Core
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

def Agree (L : Nat) (a b : Bank) : Prop :=
  (∀ c : Nat, c < 16 → (a[c]!).val.length = (b[c]!).val.length) ∧
  ∀ c r : Nat, c < 16 → L ≤ r → (a[c]!).val[r]! = (b[c]!).val[r]!

theorem agree_refl (L : Nat) (a : Bank) : Agree L a a := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem list_set_read_ne {α : Type} [Inhabited α]
    (xs : List α) (i j : Nat) (x : α) (hne : i ≠ j) :
    (xs.set i x)[j]! = xs[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem list_set_agree {α : Type} [Inhabited α] (xs ys : List α) (i : Nat) (x : α)
    (L : Nat) (hl : xs.length = ys.length)
    (h : ∀ j, L ≤ j → xs[j]! = ys[j]!) :
    ∀ j, L ≤ j → (xs.set i x)[j]! = (ys.set i x)[j]! := by
  intro j hj
  by_cases hij : i = j
  · subst hij
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, hl]
  · rw [list_set_read_ne _ _ _ _ hij, list_set_read_ne _ _ _ _ hij]
    exact h j hj

theorem array_mut_return {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (x : α) (back : α → Array α n)
    (h : Array.index_mut_usize a i = ok (x,back)) :
    x = a[i.val]! ∧ back = a.set i ∧ i.val < a.val.length := by
  unfold Array.index_mut_usize at h
  obtain ⟨y,hy,h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1,e2⟩ := e
  subst e1; subst e2
  have hxy : y = a[i.val]! := by
    unfold Array.index_usize at hy
    split at hy
    · simp at hy
    · rename_i z hz
      have hi : a.val[i.val]? = some z := by
        simpa only [Array.getElem?_Usize_eq] using hz
      have hy' : a.val[i.val]! = z := List.getElem!_of_getElem? hi
      have heq := Result.ok_injective hy
      rw [← heq, Array.getElem!_Nat_eq, hy']
  refine ⟨hxy,rfl,?_⟩
  unfold Array.index_usize at hy
  split at hy
  · simp at hy
  · rename_i z hz
    have hi : a.val[i.val]? = some z := by
      simpa only [Array.getElem?_Usize_eq] using hz
    exact (List.getElem?_eq_some_iff.mp hi).1

theorem vec_mut_return {α : Type} [Inhabited α]
    (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (back : α → alloc.vec.Vec α)
    (h : alloc.vec.Vec.index_mut_usize v i = ok (x,back)) :
    back = alloc.vec.Vec.set v i := by
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y,hy,h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact e.2.symm

theorem write_partial_bit_agree (L : Nat) (a b a1 b1 : Bank) (base bit : Usize) (amount : U32)
    (hrow : ∀ r c : Usize, fee_conservation.partial_bit_cell base bit = ok (r,c) → L ≤ r.val)
    (hab : Agree L a b)
    (ha : fee_conservation.write_partial_bit a base bit amount = ok a1)
    (hb : fee_conservation.write_partial_bit b base bit amount = ok b1) :
    Agree L a1 b1 := by
  unfold fee_conservation.write_partial_bit at ha hb
  obtain ⟨⟨row,column⟩,hcell,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨⟨row',column'⟩,hcell',hb⟩ := I1.bind_returns _ _ _ hb
  rw [hcell] at hcell'
  have e := Result.ok_injective hcell'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have hL := hrow row column hcell
  simp only [lift,bind_ok] at ha hb
  obtain ⟨⟨v,back⟩,hv,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨⟨x,vback⟩,hx,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨⟨v',back'⟩,hv',hb⟩ := I1.bind_returns _ _ _ hb
  obtain ⟨⟨x',vback'⟩,hx',hb⟩ := I1.bind_returns _ _ _ hb
  rw [alloc.vec.Vec.index_mut_slice_index] at hx hx'
  obtain ⟨hread,hback,hbound⟩ := array_mut_return _ _ _ _ hv
  obtain ⟨hread',hback',hbound'⟩ := array_mut_return _ _ _ _ hv'
  have hvback := vec_mut_return _ _ _ _ hx
  have hvback' := vec_mut_return _ _ _ _ hx'
  cases Result.ok_injective ha
  cases Result.ok_injective hb
  subst hback hback' hvback hvback' hread hread'
  constructor
  · intro i hi16
    by_cases hi : column.val = i
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi,by rw [← hi]; exact hbound⟩,
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi,by rw [← hi]; exact hbound'⟩]
      rw [alloc.vec.Vec.set_val_eq,alloc.vec.Vec.set_val_eq,List.length_set,List.length_set]
      subst hi
      exact hab.1 _ hi16
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ hi,Array.getElem!_Nat_set_ne _ _ _ _ hi]
      exact hab.1 i hi16
  · intro i r hi16 hr
    by_cases hi : column.val = i
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi,by rw [← hi]; exact hbound⟩,
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi,by rw [← hi]; exact hbound'⟩]
      rw [alloc.vec.Vec.set_val_eq,alloc.vec.Vec.set_val_eq]
      subst hi
      exact list_set_agree _ _ _ _ L (hab.1 column.val hi16) (fun j hj => hab.2 column.val j hi16 hj) r hr
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ hi,Array.getElem!_Nat_set_ne _ _ _ _ hi]
      exact hab.2 i r hi16 hr


theorem next_some_30 (iter iter1 : core.ops.range.Range Usize) (k : Usize)
    (he : iter.end.val = 30) (hs : iter.start.val ≤ 30)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some k,iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val+1 ∧
      iter1.end = iter.end ∧ iter.start.val < 30 := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl,by simp,rfl,hl⟩
  · simp at h

theorem array_read_of_index {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (x : α) (h : Array.index_usize a i = ok x) :
    x = a[i.val]! := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by
      simpa only [Array.getElem?_Usize_eq] using he
    have hy : a.val[i.val]! = y := List.getElem!_of_getElem? hi
    have heq := Result.ok_injective h
    rw [← heq, Array.getElem!_Nat_eq, hy]

theorem vec_read_of_index {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    x = v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    have hy' : v.val[i.val]! = y := List.getElem!_of_getElem? hy
    rw [← Result.ok_injective h, hy']

theorem next_none_30 (iter iter1 : core.ops.range.Range Usize)
    (he : iter.end.val = 30) (hs : iter.start.val ≤ 30)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none,iter1)) :
    30 ≤ iter.start.val := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h
  · simp at h
  · rename_i hl
    omega

theorem loop_unfold (base : Usize) (amount : U32) (iter : core.ops.range.Range Usize)
    (a a' : Bank)
    (h : fee_conservation.write_partial_bits_loop iter a base amount = ok a') :
    (∃ iter1, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none,iter1) ∧
      a' = a) ∨
    (∃ bit iter1 a1, core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
        ok (some bit,iter1) ∧
      fee_conservation.write_partial_bit a base bit amount = ok a1 ∧
      fee_conservation.write_partial_bits_loop iter1 a1 base amount = ok a') := by
  unfold fee_conservation.write_partial_bits_loop at h
  unfold loop at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  unfold fee_conservation.write_partial_bits_loop.body at hr
  obtain ⟨⟨o,iter1⟩,hnext,hr⟩ := I1.bind_returns _ _ _ hr
  cases o with
  | none =>
    cases Result.ok_injective hr
    left
    exact ⟨iter1,hnext,(Result.ok_injective h).symm⟩
  | some bit =>
    obtain ⟨a1,hw,hr⟩ := I1.bind_returns _ _ _ hr
    cases Result.ok_injective hr
    right
    exact ⟨bit,iter1,a1,hnext,hw,h⟩

theorem write_partial_loop_agree (L : Nat) (base : Usize) (amount : U32)
    (hrow : ∀ bit r c : Usize, bit.val < 30 →
      fee_conservation.partial_bit_cell base bit = ok (r,c) → L ≤ r.val) :
    ∀ (n : Nat) (iter : core.ops.range.Range Usize) (a b a' b' : Bank),
      iter.end.val = 30 → iter.start.val ≤ 30 → 30 - iter.start.val = n → Agree L a b →
      fee_conservation.write_partial_bits_loop iter a base amount = ok a' →
      fee_conservation.write_partial_bits_loop iter b base amount = ok b' →
      Agree L a' b' := by
  intro n
  induction n with
  | zero =>
    intro iter a b a' b' he hs hn hab ha hb
    rcases loop_unfold base amount iter a a' ha with ⟨i1,hn1,e1⟩ | ⟨bit,i1,a1,hn1,_,_⟩
    · rcases loop_unfold base amount iter b b' hb with ⟨i2,hn2,e2⟩ | ⟨bit,i2,b1,hn2,_,_⟩
      · subst e1 e2; exact hab
      · rw [hn1] at hn2; cases Result.ok_injective hn2
    · have := (next_some_30 iter i1 bit he hs hn1).2.2.2
      omega
  | succ n ih =>
    intro iter a b a' b' he hs hn hab ha hb
    rcases loop_unfold base amount iter a a' ha with ⟨i1,hn1,e1⟩ | ⟨bit,i1,a1,hn1,hw,hl⟩
    · rcases loop_unfold base amount iter b b' hb with ⟨i2,hn2,e2⟩ | ⟨bit,i2,b1,hn2,_,_⟩
      · subst e1 e2; exact hab
      · rw [hn1] at hn2; cases Result.ok_injective hn2
    · rcases loop_unfold base amount iter b b' hb with ⟨i2,hn2,e2⟩ | ⟨bit',i2,b1,hn2,hw',hl'⟩
      · rw [hn1] at hn2; cases Result.ok_injective hn2
      · rw [hn1] at hn2
        have e := Result.ok_injective hn2
        simp only [Prod.mk.injEq,Option.some.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨hk,hs1,he1,hlt⟩ := next_some_30 iter i1 bit he hs hn1
        have hag := write_partial_bit_agree L a b a1 b1 base bit amount
          (fun r c => hrow bit r c (by rw [hk]; exact hlt)) hab hw hw'
        exact ih i1 a1 b1 a' b' (by rw [he1]; exact he) (by omega) (by omega) hag hl hl'

theorem write_partial_bits_agree1008 (platform : I1.PlatformWord64) (L : Nat) (hL : L ≤ 1014)
    (a b a' b' : Bank)
    (hpartial : (a[2]!).val[1014]! = (b[2]!).val[1014]!)
    (hab : Agree L a b)
    (ha : fee_conservation.write_partial_bits a 1008#usize = ok a')
    (hb : fee_conservation.write_partial_bits b 1008#usize = ok b') : Agree L a' b' := by
  unfold fee_conservation.write_partial_bits at ha hb
  obtain ⟨v,hv,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨v',hv',hb⟩ := I1.bind_returns _ _ _ hb
  simp only [lift,bind_ok] at ha hb
  obtain ⟨m,hm,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨m',hm',hb⟩ := I1.bind_returns _ _ _ hb
  have rv := array_read_of_index _ _ _ hv
  have rv' := array_read_of_index _ _ _ hv'
  have wr := wrap_add_small platform 1008#usize 6#usize (by decide)
  have rm := vec_read_of_index _ _ _ hm
  have rm' := vec_read_of_index _ _ _ hm'
  have hmm : m = m' := by
    rw [rm,rm',rv,rv']
    rw [wr]
    exact hpartial
  subst hmm
  exact write_partial_loop_agree L 1008#usize m
    (fun bit r c hb hcell => by
      have hs := cell_shape platform bit r c hb hcell
      omega) 30 { start := 0#usize, «end» := 30#usize } a b a' b'
    (by decide) (by decide) (by decide) hab ha hb

/-- Every column of a successful `columns` call has exactly 1024 cells. -/
theorem columns_length (flat : Array U32 16384#usize) (bank : Bank)
    (h : columns flat = ok bank) : ∀ c, c < 16 → (bank[c]!).val.length = 1024 := by
  apply from_fn_indexed 16#usize
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
    (fun c v => v.val.length = 1024)
    (fun a => a = flat) flat bank rfl ?_ h
  intro a i v a' ha hi hh
  subst a
  simp only [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut,
    lift, bind_ok] at hh
  obtain ⟨s, hs, hh⟩ := I1.bind_returns _ _ _ hh
  have reads := column_slice_read flat i s (by simpa using hi) hs
  obtain ⟨col, hl, hh⟩ := I1.bind_returns _ _ _ hh
  have cl := column_loop_read s _ col 0#usize (by omega) (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) hl
  cases Result.ok_injective hh
  refine ⟨?_, rfl⟩
  rw [cl]
  exact reads.1

#print axioms write_partial_bit_agree
#print axioms write_partial_bits_agree1008
#print axioms columns_length
end I2.PartialWriterAgreeS7Core
