import CompilerRowPoseidonExtLoop25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Lane values of a sixteen-lane state. -/
def st25 (state : Array U32 16#usize) (j : Nat) : Nat := (state[j]!).val

/-- Sum of s 1 .. s n. -/
def sumFrom25 (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumFrom25 s n + s (n + 1)

theorem sumFrom25_le (s : Nat → Nat) (hb : ∀ k, s k ≤ 4294967295) (n : Nat) :
    sumFrom25 s n ≤ n * 4294967295 := by
  induction n with
  | zero => simp [sumFrom25]
  | succ n ih =>
    unfold sumFrom25
    have := hb (n + 1)
    nlinarith

theorem part_loop_val25 (platform : I1.PlatformWord64) (state : Array U32 16#usize) (acc : U64) (i : Usize)
    (res : U64) (h0 : acc.val = 0) (hi0 : i.val = 1)
    (h : aspis_r0_poseidon_copy.int_part_sum_loop state acc i = ok res) :
    res.val = sumFrom25 (st25 state) 15 := by
  have hb : ∀ k, st25 state k ≤ 4294967295 := fun k => by
    have := U32.le_max (state[k]!); unfold st25; omega
  have := I1.loop_return_invariant
    (fun p : U64 × Usize => aspis_r0_poseidon_copy.int_part_sum_loop.body state p.1 p.2)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ 16 ∧ p.1.val = sumFrom25 (st25 state) (p.2.val - 1))
    (fun b => b.val = sumFrom25 (st25 state) 15)
    ?_ (acc, i) ⟨by show 1 ≤ i.val; omega, by show i.val ≤ 16; omega,
      by show acc.val = sumFrom25 (st25 state) (i.val - 1); rw [h0, hi0]; simp [sumFrom25]⟩ res h
  · exact this
  · rintro ⟨a, k⟩ ⟨hk1, hk2, hk3⟩ r hr
    dsimp only at hk1 hk2 hk3 ⊢
    unfold aspis_r0_poseidon_copy.int_part_sum_loop.body at hr
    by_cases hl : k.val < 16
    · have hl' : k < 16#usize := hl
      simp only [hl', ↓reduceIte, lift, bind_ok] at hr
      obtain ⟨x, hx, hr⟩ := I1.bind_returns _ _ _ hr
      have hr' := (Result.ok_injective hr).symm
      subst hr'
      show 1 ≤ (Usize.wrapping_add k 1#usize).val ∧ (Usize.wrapping_add k 1#usize).val ≤ 16 ∧
        (U64.wrapping_add a (UScalar.cast .U64 x)).val = sumFrom25 (st25 state)
          ((Usize.wrapping_add k 1#usize).val - 1)
      have hn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        wrap_add_small platform k 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
      rw [hn]
      have rx := index_read _ _ _ hx
      have bnd := sumFrom25_le _ hb (k.val - 1)
      have c1 := cast64_25 x
      have ux := U32.le_max x
      have hs := wadd64_25 a (UScalar.cast .U64 x) (by rw [c1, hk3]; omega)
      refine ⟨by omega, by omega, ?_⟩
      rw [hs, c1, hk3, rx]
      obtain ⟨n, hn'⟩ : ∃ n, k.val = n + 1 := ⟨k.val - 1, by omega⟩
      rw [hn']
      simp only [Nat.add_sub_cancel]
      rfl
    · have hl' : ¬ k < 16#usize := hl
      simp only [hl', ↓reduceIte] at hr
      have hr' := (Result.ok_injective hr).symm
      subst hr'
      show a.val = _
      have : k.val = 16 := by omega
      rw [hk3, this]

theorem int_part_sum_val25 (platform : I1.PlatformWord64) (state : Array U32 16#usize) (z : U32)
    (h : aspis_r0_poseidon_copy.int_part_sum state = ok z) :
    z.val = sumFrom25 (st25 state) 15 % pM25 := by
  unfold aspis_r0_poseidon_copy.int_part_sum at h
  simp only [lift, bind_ok] at h
  obtain ⟨acc, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  have va := part_loop_val25 platform state 0#u64 1#usize acc rfl rfl ha
  have vr := rem_p_val25 _ _ r castP25 hr
  have hb : r.val < 2147483647 := by rw [vr]; exact Nat.mod_lt _ (by omega)
  have he := Result.ok_injective h
  rw [← he, cast_small25 r hb, vr, va]

end I2
