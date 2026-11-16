import BindPublicEmission
set_option autoImplicit false
namespace AspisRefine.Semantic.BindValidation
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1

/-- The unrolled payment digest check admits only canonical coordinates. -/
theorem payment_digest_canonical (a : Array aspis_core.field.M31 8#usize)
    (h : payment_relation.digest_is_canonical a = .ok true) :
    ∀ x ∈ a.val, CanonM31 x := by
  simp only [payment_relation.digest_is_canonical,
    array_index_at a 0#usize (by decide),
    array_index_at a 1#usize (by decide),
    array_index_at a 2#usize (by decide),
    array_index_at a 3#usize (by decide),
    array_index_at a 4#usize (by decide),
    array_index_at a 5#usize (by decide),
    array_index_at a 6#usize (by decide),
    array_index_at a 7#usize (by decide), bind_ok] at h
  simp only [UScalar.lt_equiv] at h
  split_ifs at h <;> simp_all only [bind_ok, Result.ok.injEq, Bool.false_eq_true, decide_eq_true_eq]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj8 : j < 8 := by have ha := a.property; change a.val.length = 8 at ha; omega
  interval_cases j <;> simp_all [arrayAt, CanonM31, UScalar.lt_equiv, aspis_core.field.P,
    AspisV8R15.ExactTowerBase.P]

/-- Bounded increment, proved without fixing the platform word width. -/
theorem small_increment (i : Usize) (hi : i.val < 20) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hs : 32 < Usize.size := by simpa using (32#usize).hSize
  simpa using (show i.val + 1 < Usize.size by omega)

/-- Successful completion of the digest loop checks every remaining limb. -/
theorem tree_digest_suffix (a : Array aspis_core.field.M31 8#usize)
    (n : Nat) (i : Usize) (hi : i.val + n = 8)
    (h : pair_tree_profile.digest_is_canonical_loop a i = .ok true) :
    ∀ j : Fin 8, i.val ≤ j.val → CanonM31 (arrayAt a j) := by
  induction n generalizing i with
  | zero => intro j hj; omega
  | succ n ih =>
    have hb : i.val < 8 := by omega
    have hidx := array_index_at a i hb
    have hlen : Slice.len (Array.to_slice a) = 8#usize := by
      apply UScalar.val_eq_imp
      simpa using a.property
    have hg : i < 8#usize := by change i.val < 8; exact hb
    unfold pair_tree_profile.digest_is_canonical_loop at h
    rw [loop.eq_1] at h
    simp only [pair_tree_profile.digest_is_canonical_loop.body, bind_lift,
      hlen, hg, ↓reduceIte,
      hidx, bind_ok] at h
    split at h
    · simp at h
    · rename_i hc
      have hc' : CanonM31 (arrayAt a ⟨i.val,hb⟩) := by
        simpa [CanonM31, UScalar.le_equiv, aspis_core.field.P,
          AspisV8R15.ExactTowerBase.P] using hc
      simp only [bind_lift, bind_ok] at h
      have hn := small_increment i (by omega)
      have ht : pair_tree_profile.digest_is_canonical_loop a (Usize.wrapping_add i 1#usize) = .ok true := by
        simpa only [pair_tree_profile.digest_is_canonical_loop,
          pair_tree_profile.digest_is_canonical_loop.body, bind_lift, bind_ok, hlen] using h
      have tail := ih (Usize.wrapping_add i 1#usize) (by omega) ht
      intro j hj
      by_cases he : j.val = i.val
      · have : j = ⟨i.val,hb⟩ := Fin.ext he
        simpa only [this] using hc'
      · exact tail j (by omega)

theorem tree_digest_canonical (a : Array aspis_core.field.M31 8#usize)
    (h : pair_tree_profile.digest_is_canonical a = .ok true) :
    ∀ x ∈ a.val, CanonM31 x := by
  have hs := tree_digest_suffix a 8 0#usize (by decide) h
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  exact hs ⟨j, by have ha := a.property; change a.val.length = 8 at ha; omega⟩ (by change 0 ≤ j; omega)

#print axioms small_increment
#print axioms tree_digest_suffix
#print axioms tree_digest_canonical
#print axioms payment_digest_canonical
end AspisRefine.Semantic.BindValidation
