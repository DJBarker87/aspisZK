import AspisWeightsProductRows

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine.Relation

/-- Exact abort for every out-of-range typed array index. -/
theorem weights_array_bad_index {α : Type} {N : Usize} (a : Array α N) (i : Usize)
    (hi : N.val ≤ i.val) : Array.index_usize a i = .fail .arrayOutOfBounds := by
  have hlen : a.val.length ≤ i.val := by simpa only [Array.property] using hi
  simp [Array.index_usize,List.getElem?_eq_none hlen]

/-- Unsupported variants reject before inspecting alpha or doing arithmetic. -/
theorem weights_mle_variant_rejects (self : weights.Weights)
    (hv : self.variant ≠ transport.Variant.S2)
    (alpha : Slice aspis_core.field.wide_exact.WideExact)
    (kappa : aspis_core.field.wide_exact.WideExact)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) :
    weights.Weights.mle_at self alpha kappa eq digits = .ok (.Err verifier.Error.Parse) := by
  cases he : self.variant <;>
    simp [weights.Weights.mle_at,he,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      transport.Variant.Insts.CoreCmpPartialEqVariant,
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq,transport.Variant.read_discriminant] at hv ⊢

/-- The emitted slice domain is exactly two alpha entries; all other lengths cleanly reject. -/
theorem weights_mle_alpha_rejects (self : weights.Weights)
    (alpha : Slice aspis_core.field.wide_exact.WideExact) (hlen : alpha.val.length ≠ 2)
    (kappa : aspis_core.field.wide_exact.WideExact)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) :
    weights.Weights.mle_at self alpha kappa eq digits = .ok (.Err verifier.Error.Parse) := by
  have hlen' : Slice.len alpha ≠ 2#usize := by
    intro h
    have hv := congrArg UScalar.val h
    have hl : (Slice.len alpha).val = alpha.val.length := by simp [Slice.len]
    rw [hl] at hv
    exact hlen (by simpa using hv)
  cases he : self.variant <;>
    simp [weights.Weights.mle_at,he,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      transport.Variant.Insts.CoreCmpPartialEqVariant,
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq,transport.Variant.read_discriminant,hlen']

/-- k≥5 aborts at the first factors read, before any checked dot. -/
theorem weights_row_product_bad_index (self : weights.Weights) (k : Usize) (hk : 5 ≤ k.val)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) :
    weights.Weights.row_product self k digits = .fail .arrayOutOfBounds := by
  have hn := small_range_next 0#usize 3#usize (by scalar_tac) (by scalar_tac)
  unfold weights.Weights.row_product weights.Weights.row_product_loop
  rw [loop]
  simp [weights.Weights.row_product_loop.body,hn,uncurry,
    array_index_at digits 0#usize (by scalar_tac),bind_lift,
    weights_array_bad_index self.factors k (by scalar_tac)]

/-- A base≥16 aborts on m[base] at the first term; no prior rejection can mask it. -/
theorem weights_perm_dot_bad_base
    (ap : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (m : Array aspis_core.field.QM31 16#usize) (base : Usize) (hb : 16 ≤ base.val) :
    weights.perm_dot ap m base = .fail .arrayOutOfBounds := by
  have hn := small_range_next 0#usize 4#usize (by scalar_tac) (by scalar_tac)
  have add0 : Usize.wrapping_add 0#usize base = base := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [show (0#usize).val = 0 from by scalar_tac,Nat.zero_add]
    exact Nat.mod_eq_of_lt (by have := base.hBounds; simpa [UScalar.size_def] using this)
  simp only [weights.perm_dot,fast_pairing.EbyKDot.new,fast_pairing.canonical.Dot.new,bind_ok]
  unfold weights.perm_dot_loop
  rw [loop]
  simp [weights.perm_dot_loop.body,hn,weights.PERM,uncurry,
    array_index_at ap 0#usize (by scalar_tac),bind_lift,add0,
    weights_array_bad_index m base (by scalar_tac)]

#print axioms weights_array_bad_index
#print axioms weights_mle_variant_rejects
#print axioms weights_mle_alpha_rejects
#print axioms weights_row_product_bad_index
#print axioms weights_perm_dot_bad_base
end AspisRefine
