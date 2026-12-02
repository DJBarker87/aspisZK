import ColumnsFinal

/-! Symbolic preservation for the newly emitted partial-bit writer.
No30-step concrete reduction or canonicality assumption on the sampled amount. -/
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

def PartialVecShapeS5 (v : alloc.vec.Vec aspis_core.field.M31) : Prop :=
  v.val.length = 1024 ∧ ∀ x ∈ v.val, CanonM x

theorem array_mut_preservesS5 {α : Type} {n : Usize} (P : α → Prop)
    (a : Array α n) (i : Usize) (x : α) (back : α → Array α n)
    (ha : ∀ y ∈ a.val, P y) (h : Array.index_mut_usize a i = ok (x,back)) :
    P x ∧ ∀ y, P y → ∀ z ∈ (back y).val, P z := by
  unfold Array.index_mut_usize at h
  obtain ⟨v,hv,h⟩ := bind_returns _ _ _ h
  cases Result.ok_injective h
  constructor
  · exact array_index_preserves P a ha i _ hv
  · intro y hy
    simpa only [Array.set_val_eq] using list_set_preserves P a.val ha i.val y hy

theorem vec_mut_preservesS5 (v : alloc.vec.Vec aspis_core.field.M31) (i : Usize)
    (x : aspis_core.field.M31) (back : aspis_core.field.M31 → alloc.vec.Vec aspis_core.field.M31)
    (hv : PartialVecShapeS5 v)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v i = ok (x,back)) :
    ∀ y, CanonM y → PartialVecShapeS5 (back y) := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z,_,h⟩ := bind_returns _ _ _ h
  cases Result.ok_injective h
  intro y hy
  constructor
  · simpa only [alloc.vec.Vec.set_val_eq,List.length_set] using hv.1
  · simpa only [alloc.vec.Vec.set_val_eq] using list_set_preserves CanonM v.val hv.2 i.val y hy

theorem partial_bit_bank_shapeS5
    (columns out : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (base bit : Usize) (amount : U32) (hc : BankShape columns)
    (h : fee_conservation.write_partial_bit columns base bit amount = ok out) : BankShape out := by
  unfold fee_conservation.write_partial_bit at h
  obtain ⟨⟨row,column⟩,_,h⟩ := bind_returns _ _ _ h
  simp only [lift,bind_ok] at h
  obtain ⟨⟨v,back⟩,hv,h⟩ := bind_returns _ _ _ h
  have hb := array_mut_preservesS5 PartialVecShapeS5 columns column v back hc hv
  obtain ⟨⟨x,vback⟩,hx,h⟩ := bind_returns _ _ _ h
  have canon : CanonM ((U32.wrapping_shr amount (UScalar.cast .U32 bit)) &&& 1#u32) := by
    have bound := masked32_bound (U32.wrapping_shr amount (UScalar.cast .U32 bit))
    unfold CanonM
    omega
  have cv := vec_mut_preservesS5 v row x vback hb.1 hx _ canon
  cases Result.ok_injective h
  exact hb.2 _ cv

theorem partial_loop_bank_shapeS5
    (iter : core.ops.range.Range Usize)
    (columns out : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (base : Usize) (amount : U32) (hc : BankShape columns)
    (h : fee_conservation.write_partial_bits_loop iter columns base amount = ok out) : BankShape out := by
  apply loop_return_invariant
    (fun p => fee_conservation.write_partial_bits_loop.body base amount p.1 p.2)
    (fun p => BankShape p.2) BankShape ?_ (iter,columns) hc out h
  rintro ⟨iter,columns⟩ hc r hr
  unfold fee_conservation.write_partial_bits_loop.body at hr
  obtain ⟨⟨o,iter'⟩,_,hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    cases Result.ok_injective hr
    exact hc
  | some bit =>
    obtain ⟨columns',hw,hr⟩ := bind_returns _ _ _ hr
    have hs := partial_bit_bank_shapeS5 columns columns' base bit amount hc hw
    cases Result.ok_injective hr
    exact hs

theorem partial_bits_bank_shapeS5
    (columns out : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (base : Usize) (hc : BankShape columns)
    (h : fee_conservation.write_partial_bits columns base = ok out) : BankShape out := by
  unfold fee_conservation.write_partial_bits at h
  obtain ⟨v,_,h⟩ := bind_returns _ _ _ h
  simp only [lift,bind_ok] at h
  obtain ⟨amount,_,h⟩ := bind_returns _ _ _ h
  exact partial_loop_bank_shapeS5 _ columns out base amount hc h

#print axioms array_mut_preservesS5
#print axioms vec_mut_preservesS5
#print axioms partial_bit_bank_shapeS5
#print axioms partial_loop_bank_shapeS5
#print axioms partial_bits_bank_shapeS5
end I1
