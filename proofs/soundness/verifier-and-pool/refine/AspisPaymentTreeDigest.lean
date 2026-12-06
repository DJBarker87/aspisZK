import AspisPaymentFrontierCanonical
import AspisPoolDigestInverse

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX1 AspisRefine.Pool
open aspis_statement.pool_v1.pair_tree_profile

/-- A successful tree-digest check bounds this word and continues to the next. -/
theorem tree_digest_next (a : Array U32 8#usize) (i : Usize) (hi : i.val < 8)
    (h : digest_is_canonical_loop a i = .ok true) :
    (a.val[i.val]'(by have := a.property; scalar_tac)) < aspis_core.field.P ∧
    digest_is_canonical_loop a (Usize.wrapping_add i 1#usize) = .ok true := by
  have hl : a.val.length = 8 := by have := a.property; scalar_tac
  have hlen : Slice.len (Array.to_slice a) = 8#usize := by
    apply UScalar.val_eq_imp
    simp [Array.to_slice,Slice.len,Slice.length,hl]
  have hlt : i < 8#usize := by simpa only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq] using hi
  have hindex : Array.index_usize a i = .ok (a.val[i.val]'(by omega)) := by
    simp [Array.index_usize,hl,hi]
  unfold digest_is_canonical_loop at h
  rw [loop.eq_1] at h
  simp only [digest_is_canonical_loop.body,Aeneas.Std.lift,Aeneas.Std.bind_ok,
    hlen,hlt,ite_true,Aeneas.Std.bind_assoc] at h
  rw [hindex] at h
  simp only [Aeneas.Std.bind_ok] at h
  by_cases hm : (a.val[i.val]'(by omega)) ≥ aspis_core.field.P
  · simp only [hm,ite_true,Aeneas.Std.bind_ok] at h
    simp at h
  · simp only [hm,ite_false,Aeneas.Std.lift,Aeneas.Std.bind_ok] at h
    have hw : (a.val[i.val]'(by omega)) < aspis_core.field.P := by
      simp only [ge_iff_le,UScalar.le_equiv,UScalar.lt_equiv] at hm ⊢
      omega
    refine ⟨hw,?_⟩
    unfold digest_is_canonical_loop
    simpa only [digest_is_canonical_loop.body,Aeneas.Std.lift,Aeneas.Std.bind_ok,hlen] using h

#print axioms tree_digest_next

/-- The native verifier tree-digest loop supplies the Pool digest decoder's checked domain. -/
theorem tree_digest_pool_canonical (a : Array U32 8#usize)
    (h : digest_is_canonical a = .ok true) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true := by
  unfold digest_is_canonical at h
  obtain ⟨h0,h⟩ := tree_digest_next a 0#usize (by scalar_tac) h
  rw [usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)] at h
  have hc0 : digestAt a 0 < AspisX2.aspis_core.field.P := by
    change (a.val[0]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h0
  obtain ⟨h1,h⟩ := tree_digest_next a 1#usize (by scalar_tac) h
  rw [usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)] at h
  have hc1 : digestAt a 1 < AspisX2.aspis_core.field.P := by
    change (a.val[1]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h1
  obtain ⟨h2,h⟩ := tree_digest_next a 2#usize (by scalar_tac) h
  rw [usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)] at h
  have hc2 : digestAt a 2 < AspisX2.aspis_core.field.P := by
    change (a.val[2]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h2
  obtain ⟨h3,h⟩ := tree_digest_next a 3#usize (by scalar_tac) h
  rw [usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)] at h
  have hc3 : digestAt a 3 < AspisX2.aspis_core.field.P := by
    change (a.val[3]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h3
  obtain ⟨h4,h⟩ := tree_digest_next a 4#usize (by scalar_tac) h
  rw [usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)] at h
  have hc4 : digestAt a 4 < AspisX2.aspis_core.field.P := by
    change (a.val[4]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h4
  obtain ⟨h5,h⟩ := tree_digest_next a 5#usize (by scalar_tac) h
  rw [usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)] at h
  have hc5 : digestAt a 5 < AspisX2.aspis_core.field.P := by
    change (a.val[5]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h5
  obtain ⟨h6,h⟩ := tree_digest_next a 6#usize (by scalar_tac) h
  rw [usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)] at h
  have hc6 : digestAt a 6 < AspisX2.aspis_core.field.P := by
    change (a.val[6]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h6
  obtain ⟨h7,h⟩ := tree_digest_next a 7#usize (by scalar_tac) h
  rw [usize_add_eq 7#usize 1#usize 8#usize (by scalar_tac)] at h
  have hc7 : digestAt a 7 < AspisX2.aspis_core.field.P := by
    change (a.val[7]'(by have := a.property; scalar_tac)) < AspisX2.aspis_core.field.P
    simpa only [UScalar.ofNatCore_val_eq,AspisX1.aspis_core.field.P,AspisX2.aspis_core.field.P] using h7
  rw [digest_eight a]
  exact (digest_check_eight _ _ _ _ _ _ _ _).2 ⟨hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7⟩

#print axioms tree_digest_pool_canonical
end AspisRefine.Payment.Codecs
