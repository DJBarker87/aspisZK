import poolswap.CratePool

/-!
# The full-swap Pool permutation computes the crate's Poseidon2

In the full-swap Pool (`overlay_poolswap.py`), `pair_forest_w24::permute24_pool` reduces each of
its 24 `u32` lanes with `solmath_fields::M31::reduce` (`x % p`), calls
`solmath_fields::poseidon2::permute`, and copies the 24 canonical results back.  The Pool
translation (`AspisV2Pool.Funs`, emitted with `--include solmath_fields`) carries the crate's
function bodies under `AspisV2Pool.solmath_fields`, and `poolswap.CratePool` is the crate's own
proof of `permute_correct` re-targeted to those bodies by a namespace rename.

`permute24_pool_crate` below holds for every input array, including lanes that are not below
`p`: the input is read modulo `p`, the call never fails, every output lane is below `p`, and the
output is the crate's mathematical permutation of the input.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace V2.PoolSwap.PoolPermute

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open AspisV2Pool.solmath_fields.Correct

theorem con_out (a : Array U32 24#usize) (k : ℕ) (hk : 24 ≤ k) : con a k = 0 := by
  unfold con
  have h : a.val.length = 24 := by have h := a.property; simpa using h
  rw [List.getD_eq_default _ _ (by omega)]
  rfl

theorem con_get (a : Array U32 24#usize) (i : Usize) (hi : i.val < 24) :
    (a.val[i.val]'(by have h := a.property; have : (24#usize).val = 24 := rfl; omega)).val = con a i.val := by
  unfold con; rw [List.getD_eq_getElem]

theorem con_set (a : Array U32 24#usize) (a' : Array U32 24#usize) (i : Usize) (x : U32)
    (hi : i.val < 24) (h : a'.val = a.val.set i.val x) (k : ℕ) :
    con a' k = if k = i.val then x.val else con a k := by
  have hl : a.val.length = 24 := by have h := a.property; simpa using h
  unfold con; rw [h]
  by_cases hk : k = i.val
  · subst hk
    rw [if_pos rfl, List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hi), List.getElem_set_self]
  · rw [if_neg hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem lt24 {i : Usize} (h : i.val < 24) : i < 24#usize := by
  change i.val < (24#usize).val; exact h

theorem not_lt24 {i : Usize} (h : i.val = 24) : ¬ i < 24#usize := by
  change ¬ i.val < (24#usize).val; change ¬ i.val < 24; omega

theorem reduce_ok (x : U64) :
    ∃ r : U32, solmath_fields.m31.M31.reduce x = .ok r ∧ r.val = x.val % p := by
  unfold solmath_fields.m31.M31.reduce
  rw [p64_ok, bind_ok]
  obtain ⟨r, hr, hv⟩ := modp x
  rw [hr, bind_ok]
  have hlt : r.val < 2 ^ 32 := by rw [hv]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact ⟨UScalar.cast .U32 r, by simp [lift], by rw [cast32 hlt, hv]⟩

/-- Loop 0 of `permute24_pool`: lane `k` of the scratch array becomes `st[k] mod p`. -/
theorem loop0_spec (st : Array aspis_core.field.M31 24#usize) :
    ∃ t : Array solmath_fields.m31.M31 24#usize,
      pair_forest_w24.permute24_pool_loop0 st (Array.repeat 24#usize solmath_fields.m31.M31.ZERO) 0#usize = .ok t ∧
      ∀ k < 24, con t k = con st k % p := by
  unfold pair_forest_w24.permute24_pool_loop0
  refine loop_spec _ (fun n (x : Array solmath_fields.m31.M31 24#usize × Usize) =>
      x.2.val + n = 24 ∧ ∀ k < x.2.val, con x.1 k = con st k % p) _ ?_ ?_ 24
    (Array.repeat 24#usize solmath_fields.m31.M31.ZERO, 0#usize) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hi : i.val < 24 := by omega
    unfold pair_forest_w24.permute24_pool_loop0.body
    have hc := index_ok st i hi
    obtain ⟨r, hr, hv⟩ := reduce_ok (UScalar.cast .U64 (st.val[i.val]'(by have := st.property; have : (24#usize).val = 24 := rfl; omega)))
    obtain ⟨u', h', w'⟩ := update_ok u i r hi
    simp only [lt24 hi, ↓reduceIte, hc, lift, bind_ok, hr, h']
    refine ⟨_, rfl, by dsimp only; rw [next i hi]; omega, fun k hk => ?_⟩
    dsimp only at hk ⊢
    rw [next i hi] at hk
    rw [con_set u u' i r hi w' k]
    by_cases h : k = i.val
    · rw [if_pos h, hv, cast64, h, con_get st i hi]
    · rw [if_neg h]; exact hd k (by omega)
  · rintro ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hi : i.val = 24 := by omega
    unfold pair_forest_w24.permute24_pool_loop0.body
    simp only [not_lt24 hi, ↓reduceIte]
    exact ⟨u, rfl, fun k hk => hd k (by omega)⟩

/-- Loop 1 of `permute24_pool`: the output takes every lane of the permuted scratch array. -/
theorem loop1_spec (st : Array aspis_core.field.M31 24#usize) (t : Array solmath_fields.m31.M31 24#usize) :
    ∃ out : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.permute24_pool_loop1 st t 0#usize = .ok out ∧ ∀ k < 24, con out k = con t k := by
  unfold pair_forest_w24.permute24_pool_loop1
  refine loop_spec _ (fun n (x : Array aspis_core.field.M31 24#usize × Usize) =>
      x.2.val + n = 24 ∧ ∀ k < x.2.val, con x.1 k = con t k) _ ?_ ?_ 24
    (st, 0#usize) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · rintro n ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hi : i.val < 24 := by omega
    unfold pair_forest_w24.permute24_pool_loop1.body
    have hc := index_ok t i hi
    obtain ⟨u', h', w'⟩ := update_ok u i (t.val[i.val]'(by have := t.property; have : (24#usize).val = 24 := rfl; omega)) hi
    simp only [lt24 hi, ↓reduceIte, hc, solmath_fields.m31.M31.get, bind_ok, h', lift]
    refine ⟨_, rfl, by dsimp only; rw [next i hi]; omega, fun k hk => ?_⟩
    dsimp only at hk ⊢
    rw [next i hi] at hk
    rw [con_set u u' i _ hi w' k]
    by_cases h : k = i.val
    · rw [if_pos h, h, con_get t i hi]
    · rw [if_neg h]; exact hd k (by omega)
  · rintro ⟨u, i⟩ ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    have hi : i.val = 24 := by omega
    unfold pair_forest_w24.permute24_pool_loop1.body
    simp only [not_lt24 hi, ↓reduceIte]
    exact ⟨u, rfl, fun k hk => hd k (by omega)⟩

/-- **The full-swap `permute24_pool` is the crate's Poseidon2, on every input.** -/
theorem permute24_pool_crate (st : Array aspis_core.field.M31 24#usize) :
    ∃ out : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.permute24_pool st = .ok out ∧ (∀ k < 24, con out k < p) ∧
      ∀ k < 24, (con out k : F) = permutation (fun j => (con st j : F)) k := by
  obtain ⟨t, ht, vt⟩ := loop0_spec st
  have hB : ∀ k < 24, con t k < p := fun k hk => by rw [vt k hk]; exact Nat.mod_lt _ (by decide)
  obtain ⟨u, hu, Bu, Vu⟩ := permute_correct t hB
  obtain ⟨out, ho, vo⟩ := loop1_spec st u
  have hz : (fun j => (con t j : F)) = (fun j => (con st j : F)) := by
    funext j
    by_cases hj : j < 24
    · rw [vt j hj, cast_mod]
    · rw [con_out t j (by omega), con_out st j (by omega)]
  refine ⟨out, ?_, fun k hk => by rw [vo k hk]; exact Bu k hk, fun k hk => ?_⟩
  · unfold pair_forest_w24.permute24_pool
    dsimp only
    rw [ht, bind_ok, hu, bind_ok, ho]
  · rw [vo k hk, Vu k hk, hz]

#print axioms permute24_pool_crate

end V2.PoolSwap.PoolPermute
