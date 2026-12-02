import PartialWriterAgreeS7Core

/-! Value written at each touched cell of the emitted partial-bit writer.  The cell of bit k is
`cellOf k` (exact, from the emitted `partial_bit_cell`), the cell map is injective on k < 30, and
the loop leaves in cell k exactly `(partial >>> k) &&& 1`.  Booleanity is the code's own mask. -/
namespace I2.PartialWriterValueS7Core
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open PartialWriterFrameS7Core PartialWriterCellsS7Core PartialWriterAgreeS7Core
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- (row, column) of bit k at base 1008. -/
def cellOf (k : Nat) : Nat × Nat :=
  if k < 10 then (1014, 3 + k) else if k < 24 then (1015, k - 8) else (1018, k - 14)

theorem cellOf_injective (a b : Nat) (ha : a < 30) (hb : b < 30) (h : cellOf a = cellOf b) : a = b := by
  unfold cellOf at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem cell_exact (platform : I1.PlatformWord64) (bit row column : Usize)
    (hb : bit.val < 30)
    (h : fee_conservation.partial_bit_cell 1008#usize bit = ok (row,column)) :
    (row.val, column.val) = cellOf bit.val := by
  have hs := cell_shape platform bit row column hb h
  unfold cellOf
  unfold fee_conservation.partial_bit_cell at h
  split at h
  · rename_i h10
    change bit.val < 10 at h10
    simp only [lift,bind_ok] at h
    have e := Result.ok_injective h
    have er := congrArg (fun p : Usize × Usize => p.1.val) e
    have ec := congrArg (fun p : Usize × Usize => p.2.val) e
    have vr := wrap_add_small platform 1008#usize 6#usize (by decide)
    have vc := wrap_add_small platform 3#usize bit (by change 3+bit.val<65536; omega)
    change (Usize.wrapping_add 1008#usize 6#usize).val = row.val at er
    change (Usize.wrapping_add 3#usize bit).val = column.val at ec
    rw [vr] at er; rw [vc] at ec
    rw [if_pos h10]
    simp only [Prod.mk.injEq]
    constructor
    · change 1008+6 = row.val at er; omega
    · change 3+bit.val = column.val at ec; omega
  · rename_i hn10
    change ¬bit.val < 10 at hn10
    split at h
    · rename_i h24
      change bit.val < 24 at h24
      simp only [lift,bind_ok] at h
      have e := Result.ok_injective h
      have er := congrArg (fun p : Usize × Usize => p.1.val) e
      have ec := congrArg (fun p : Usize × Usize => p.2.val) e
      have vr := wrap_add_small platform 1008#usize 7#usize (by decide)
      have vc := wrap_add_small platform 2#usize bit (by change 2+bit.val<65536; omega)
      have vs := wrap_sub_small platform (Usize.wrapping_add 2#usize bit) 10#usize
        (by rw [vc]; change 10≤2+bit.val; omega)
      change (Usize.wrapping_add 1008#usize 7#usize).val = row.val at er
      change (Usize.wrapping_sub (Usize.wrapping_add 2#usize bit) 10#usize).val = column.val at ec
      rw [vr] at er; rw [vs,vc] at ec
      rw [if_neg hn10, if_pos h24]
      simp only [Prod.mk.injEq]
      constructor
      · change 1008+7 = row.val at er; omega
      · change 2+bit.val-10 = column.val at ec; omega
    · rename_i h24
      change ¬bit.val < 24 at h24
      simp only [lift,bind_ok] at h
      have e := Result.ok_injective h
      have er := congrArg (fun p : Usize × Usize => p.1.val) e
      have ec := congrArg (fun p : Usize × Usize => p.2.val) e
      have vr := wrap_add_small platform 1008#usize 10#usize (by decide)
      have vc := wrap_add_small platform 10#usize bit (by change 10+bit.val<65536; omega)
      have vs := wrap_sub_small platform (Usize.wrapping_add 10#usize bit) 24#usize
        (by rw [vc]; change 24≤10+bit.val; omega)
      change (Usize.wrapping_add 1008#usize 10#usize).val = row.val at er
      change (Usize.wrapping_sub (Usize.wrapping_add 10#usize bit) 24#usize).val = column.val at ec
      rw [vr] at er; rw [vs,vc] at ec
      rw [if_neg hn10, if_neg h24]
      simp only [Prod.mk.injEq]
      constructor
      · change 1008+10 = row.val at er; omega
      · change 10+bit.val-24 = column.val at ec; omega



/-- The M31 value the emitted writer stores for bit `bit` of `amount`. -/
def storedBit (amount : U32) (bit : Usize) : U32 :=
  (U32.wrapping_shr amount (UScalar.cast .U32 bit)) &&& 1#u32

theorem write_partial_bit_value (a a1 : Bank) (bit : Usize) (amount : U32)
    (ha : fee_conservation.write_partial_bit a 1008#usize bit amount = ok a1) :
    ∃ row column : Usize, fee_conservation.partial_bit_cell 1008#usize bit = ok (row,column) ∧
      row.val < (a[column.val]!).val.length ∧
      (a1[column.val]!).val[row.val]! = storedBit amount bit ∧
      (∀ c r : Nat, ¬ (c = column.val ∧ r = row.val) → (a1[c]!).val[r]! = (a[c]!).val[r]!) := by
  unfold fee_conservation.write_partial_bit at ha
  obtain ⟨⟨row,column⟩,hcell,ha⟩ := I1.bind_returns _ _ _ ha
  simp only [lift,bind_ok] at ha
  obtain ⟨⟨v,back⟩,hv,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨⟨x,vback⟩,hx,ha⟩ := I1.bind_returns _ _ _ ha
  rw [alloc.vec.Vec.index_mut_slice_index] at hx
  obtain ⟨hread,hback,hbound⟩ := array_mut_return _ _ _ _ hv
  have hvback := vec_mut_return _ _ _ _ hx
  have hrow : row.val < v.val.length := by
    unfold alloc.vec.Vec.index_mut_usize at hx
    obtain ⟨y,hy,_⟩ := I1.bind_returns _ _ _ hx
    unfold alloc.vec.Vec.index_usize at hy
    split at hy
    · simp at hy
    · rename_i z hz
      exact (List.getElem?_eq_some_iff.mp hz).1
  cases Result.ok_injective ha
  subst hback hvback hread
  refine ⟨row,column,hcell,hrow,?_,?_⟩
  · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl,hbound⟩, alloc.vec.Vec.set_val_eq]
    have h' : row.val < (((a.val)[column.val]?).getD default).val.length := by
      simpa [List.getElem!_eq_getElem?_getD, Array.getElem!_Nat_eq] using hrow
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, h', storedBit]
  · intro c r hne
    by_cases hc : column.val = c
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hc,by rw [← hc]; exact hbound⟩, alloc.vec.Vec.set_val_eq]
      subst hc
      have hr : row.val ≠ r := fun e => hne ⟨rfl,e.symm⟩
      rw [list_set_read_ne _ _ _ _ hr]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ hc]



theorem storedBit_val (amount : U32) (bit : Usize) (hb : bit.val < 32) :
    (storedBit amount bit).val = (amount.val >>> bit.val) % 2 := by
  unfold storedBit
  rw [UScalar.val_and]
  have hc : (UScalar.cast .U32 bit).val = bit.val := by
    simp [UScalar.cast_val_eq, UScalarTy.numBits]
    omega
  have hs : (U32.wrapping_shr amount (UScalar.cast .U32 bit)).val = amount.val >>> bit.val := by
    change (amount.bv >>> ((UScalar.cast .U32 bit).val % UScalarTy.U32.numBits)).toNat = _
    rw [BitVec.toNat_ushiftRight, hc]
    have h32 : UScalarTy.U32.numBits = 32 := by decide
    rw [h32, Nat.mod_eq_of_lt hb]
    rfl
  rw [hs]
  have h1 : (1#u32).val = 1 := rfl
  rw [h1, Nat.and_one_is_mod]

/-- Bit `b` sits in its cell. -/
def CellHolds (amount : U32) (a : Bank) (b : Nat) : Prop :=
  (((a[(cellOf b).2]!).val[(cellOf b).1]!).val) = (amount.val >>> b) % 2

theorem write_partial_loop_value (platform : I1.PlatformWord64) (amount : U32) :
    ∀ (n : Nat) (iter : core.ops.range.Range Usize) (a a' : Bank),
      iter.end.val = 30 → iter.start.val ≤ 30 → 30 - iter.start.val = n →
      (∀ b, b < iter.start.val → CellHolds amount a b) →
      fee_conservation.write_partial_bits_loop iter a 1008#usize amount = ok a' →
      ∀ b, b < 30 → CellHolds amount a' b := by
  intro n
  induction n with
  | zero =>
    intro iter a a' he hs hn inv ha
    rcases loop_unfold 1008#usize amount iter a a' ha with ⟨i1,hn1,e1⟩ | ⟨bit,i1,a1,hn1,_,_⟩
    · subst e1; intro b hb; exact inv b (by omega)
    · have := (next_some_30 iter i1 bit he hs hn1).2.2.2
      omega
  | succ n ih =>
    intro iter a a' he hs hn inv ha
    rcases loop_unfold 1008#usize amount iter a a' ha with ⟨i1,hn1,e1⟩ | ⟨bit,i1,a1,hn1,hw,hl⟩
    · subst e1
      have := next_none_30 iter i1 he hs hn1
      intro b hb; exact inv b (by omega)
    · obtain ⟨hk,hs1,he1,hlt⟩ := next_some_30 iter i1 bit he hs hn1
      obtain ⟨row,column,hcell,hrow,hval,hfr⟩ := write_partial_bit_value a a1 bit amount hw
      have ce := cell_exact platform bit row column (by rw [hk]; exact hlt) hcell
      have bk : bit.val = iter.start.val := by rw [hk]
      refine ih i1 a1 a' (by rw [he1]; exact he) (by omega) (by omega) ?_ hl
      intro b hb
      by_cases hbe : b = iter.start.val
      · subst hbe
        unfold CellHolds
        rw [← bk, ← ce]
        simp only []
        rw [hval, storedBit_val _ _ (by omega), bk]
      · have hb' : b < iter.start.val := by omega
        have hne : ¬ ((cellOf b).2 = column.val ∧ (cellOf b).1 = row.val) := by
          rintro ⟨h1,h2⟩
          have : cellOf b = cellOf bit.val := by
            rw [← ce]; exact Prod.ext h2 h1
          have := cellOf_injective b bit.val (by omega) (by omega) this
          omega
        unfold CellHolds
        rw [hfr _ _ hne]
        exact inv b hb'



theorem write_partial_bits_value1008 (platform : I1.PlatformWord64) (a a' : Bank)
    (ha : fee_conservation.write_partial_bits a 1008#usize = ok a') :
    ∀ b, b < 30 → CellHolds ((a[2]!).val[1014]!) a' b := by
  unfold fee_conservation.write_partial_bits at ha
  obtain ⟨v,hv,ha⟩ := I1.bind_returns _ _ _ ha
  simp only [lift,bind_ok] at ha
  obtain ⟨m,hm,ha⟩ := I1.bind_returns _ _ _ ha
  have rv := array_read_of_index _ _ _ hv
  have wr := wrap_add_small platform 1008#usize 6#usize (by decide)
  have rm := vec_read_of_index _ _ _ hm
  have hmm : m = (a[2]!).val[1014]! := by
    rw [rm, rv, wr]; rfl
  subst hmm
  exact write_partial_loop_value platform _ 30 { start := 0#usize, «end» := 30#usize } a a'
    (by decide) (by decide) (by decide) (by intro b hb; simp at hb) ha

/-- Reconstruction: thirty low bits sum back to the value modulo 2^30. -/
theorem bits_sum_mod (n : Nat) : ∀ k, (∑ b ∈ Finset.range k, 2 ^ b * ((n >>> b) % 2)) = n % 2 ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.shiftRight_eq_div_pow]

theorem bits_sum_exact (n : Nat) (h : n < 2 ^ 30) : (∑ b ∈ Finset.range 30, 2 ^ b * ((n >>> b) % 2)) = n := by
  rw [bits_sum_mod]; exact Nat.mod_eq_of_lt h

#print axioms write_partial_bits_value1008
#print axioms bits_sum_exact
end I2.PartialWriterValueS7Core
