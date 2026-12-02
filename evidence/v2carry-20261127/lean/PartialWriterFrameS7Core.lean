import EntryPartialBitsS5Core

/-! Successful-return frame of the literal emitted partial-bit writer.
The protected set is defined by actual partial_bit_cell returns, so the
generic theorem needs neither a platform-width premise nor concrete reduction.
No old NativeStorage conclusion or real-payment instance is asserted. -/
namespace I2.PartialWriterFrameS7Core
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

abbrev Bank := Array (alloc.vec.Vec aspis_core.field.M31) 16#usize

def Touched (base : Usize) (column row : Nat) : Prop :=
  ∃ (bit r c : Usize), bit.val < 30 ∧
    fee_conservation.partial_bit_cell base bit = ok (r,c) ∧
    c.val = column ∧ r.val = row

def Frame (base : Usize) (a b : Bank) : Prop :=
  (∀ c : Nat, (b[c]!).val.length = (a[c]!).val.length) ∧
  ∀ c r : Nat, ¬ Touched base c r → (b[c]!).val[r]! = (a[c]!).val[r]!

theorem frame_refl (base : Usize) (a : Bank) : Frame base a a :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem frame_trans {base : Usize} {a b c : Bank}
    (hab : Frame base a b) (hbc : Frame base b c) : Frame base a c :=
  ⟨fun i => (hbc.1 i).trans (hab.1 i),
    fun i r hn => (hbc.2 i r hn).trans (hab.2 i r hn)⟩

private theorem list_set_read_ne {α : Type} [Inhabited α]
    (xs : List α) (i j : Nat) (x : α) (hne : i ≠ j) :
    (xs.set i x)[j]! = xs[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]

-- Pure return facts extracted from the selected generic frame helpers.
-- They are local here because the original helper imports the storage bridge
-- whose postwriter frame this core is intended to supply.
private theorem array_index_read {α : Type} [Inhabited α] {n : Usize}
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

private theorem array_mut_return {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (x : α) (back : α → Array α n)
    (h : Array.index_mut_usize a i = ok (x,back)) :
    x = a[i.val]! ∧ back = a.set i ∧ i.val < a.val.length := by
  unfold Array.index_mut_usize at h
  obtain ⟨y,hy,h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1,e2⟩ := e
  subst e1; subst e2
  refine ⟨array_index_read _ _ _ hy,rfl,?_⟩
  unfold Array.index_usize at hy
  split at hy
  · simp at hy
  · rename_i z hz
    have hi : a.val[i.val]? = some z := by
      simpa only [Array.getElem?_Usize_eq] using hz
    exact (List.getElem?_eq_some_iff.mp hi).1

private theorem vec_mut_return {α : Type} [Inhabited α]
    (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (back : α → alloc.vec.Vec α)
    (h : alloc.vec.Vec.index_mut_usize v i = ok (x,back)) :
    back = alloc.vec.Vec.set v i := by
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y,hy,h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact e.2.symm

theorem write_partial_bit_frame (a b : Bank) (base bit : Usize) (amount : U32)
    (hbit : bit.val < 30)
    (h : fee_conservation.write_partial_bit a base bit amount = ok b) :
    Frame base a b := by
  unfold fee_conservation.write_partial_bit at h
  obtain ⟨⟨row,column⟩,hcell,h⟩ := I1.bind_returns _ _ _ h
  simp only [lift,bind_ok] at h
  obtain ⟨⟨v,back⟩,hv,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨x,vback⟩,hx,h⟩ := I1.bind_returns _ _ _ h
  rw [alloc.vec.Vec.index_mut_slice_index] at hx
  obtain ⟨hread,hback,hbound⟩ := array_mut_return _ _ _ _ hv
  have hvback := vec_mut_return _ _ _ _ hx
  cases Result.ok_injective h
  subst hback
  subst hvback
  constructor
  · intro i
    by_cases hi : column.val = i
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi,by rw [← hi]; exact hbound⟩]
      rw [alloc.vec.Vec.set_val_eq,List.length_set,hread,hi]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ hi]
  · intro i r hn
    by_cases hi : column.val = i
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi,by rw [← hi]; exact hbound⟩]
      rw [alloc.vec.Vec.set_val_eq]
      have hr : row.val ≠ r := by
        intro hr
        exact hn ⟨bit,row,column,hbit,hcell,hi,hr⟩
      rw [list_set_read_ne _ _ _ _ hr,hread,hi]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ hi]

-- Pure bounded iterator fact, separated from I3BoundedRange's storage cone.
private theorem next_some_30 (iter iter1 : core.ops.range.Range Usize) (k : Usize)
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

theorem write_partial_loop_frame (original a b : Bank)
    (iter : core.ops.range.Range Usize) (base : Usize) (amount : U32)
    (he : iter.end.val = 30) (hs : iter.start.val ≤ 30)
    (ha : Frame base original a)
    (h : fee_conservation.write_partial_bits_loop iter a base amount = ok b) :
    Frame base original b := by
  apply I1.loop_return_invariant
    (fun p => fee_conservation.write_partial_bits_loop.body base amount p.1 p.2)
    (fun p => p.1.end.val = 30 ∧ p.1.start.val ≤ 30 ∧ Frame base original p.2)
    (Frame base original) ?_ (iter,a) ⟨he,hs,ha⟩ b h
  rintro ⟨iter,a⟩ ⟨he,hs,ha⟩ r hr
  unfold fee_conservation.write_partial_bits_loop.body at hr
  obtain ⟨⟨o,iter1⟩,hnext,hr⟩ := I1.bind_returns _ _ _ hr
  cases o with
  | none =>
    cases Result.ok_injective hr
    exact ha
  | some bit =>
    obtain ⟨hk,hs1,he1,hlt⟩ := next_some_30 iter iter1 bit he hs hnext
    obtain ⟨b,hw,hr⟩ := I1.bind_returns _ _ _ hr
    have hf := write_partial_bit_frame a b base bit amount (by rw [hk]; exact hlt) hw
    cases Result.ok_injective hr
    refine ⟨?_,?_,frame_trans ha hf⟩
    · rw [he1]; exact he
    · change iter1.start.val ≤ 30
      rw [hs1]
      omega

theorem write_partial_bits_frame (a b : Bank) (base : Usize)
    (h : fee_conservation.write_partial_bits a base = ok b) : Frame base a b := by
  unfold fee_conservation.write_partial_bits at h
  obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h
  simp only [lift,bind_ok] at h
  obtain ⟨amount,hm,h⟩ := I1.bind_returns _ _ _ h
  exact write_partial_loop_frame a a b _ base amount (by decide) (by decide)
    (frame_refl base a) h

#check write_partial_bits_frame
#print axioms write_partial_bit_frame
#print axioms write_partial_loop_frame
#print axioms write_partial_bits_frame
end I2.PartialWriterFrameS7Core
