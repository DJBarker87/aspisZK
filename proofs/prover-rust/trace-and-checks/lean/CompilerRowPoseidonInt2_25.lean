import CompilerRowPoseidonInt25
import PathChildren
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem wsub64_25 (x y : U64) (h : y.val ≤ x.val) : (U64.wrapping_sub x y).val = x.val - y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  have e : (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 := by norm_num [UScalarTy.numBits]
  have hx := U64.le_max x
  rw [e]
  omega

theorem shl64_val25 (x : U64) (s : U32) :
    (U64.wrapping_shl x s).val = (x.val <<< (s.val % 64)) % 18446744073709551616 := by
  first
  | rfl
  | (simp [U64.wrapping_shl, UScalar.wrapping_shl, UScalar.val, BitVec.toNat_shiftLeft, UScalarTy.numBits])

theorem shl64_small25 (x : U64) (s : U32) (hx : x.val ≤ 4294967295) (hs : s.val ≤ 16) :
    (U64.wrapping_shl x s).val = x.val * 2 ^ s.val := by
  rw [shl64_val25, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : s.val < 64), Nat.mod_eq_of_lt]
  · have p2 : 2 ^ s.val ≤ 65536 := by
      calc 2 ^ s.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hs
        _ = 65536 := by norm_num
    have := Nat.mul_le_mul hx p2
    omega

theorem int_lin_step25 (platform : I1.PlatformWord64) (state : Array U32 16#usize) (shifts : Array U32 15#usize)
    (full : U32) (out : Array U32 16#usize) (i : Usize) r' (hl : i.val < 16) (hi1 : 1 ≤ i.val)
    (hsh : ∀ k, k < 15 → (shifts[k]!).val ≤ 16)
    (hh : aspis_r0_poseidon_copy.internal_linear_loop.body state shifts full out i = ok r') :
    ∃ r, r' = .cont r ∧ r.2 = Usize.wrapping_add i 1#usize ∧ (∀ k, k ≠ i.val → r.1[k]! = out[k]!) ∧
      (r.1[i.val]!).val = (full.val + (state[i.val]!).val * 2 ^ (shifts[i.val - 1]!).val) % pM25 := by
  unfold aspis_r0_poseidon_copy.internal_linear_loop.body at hh
  simp only [show i < 16#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨sh, hsh', hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨rm, hrm, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨o1, ho1, hh⟩ := I1.bind_returns _ _ _ hh
  have hr : r' = .cont (o1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hh).symm
  have e1 : (Usize.wrapping_sub i 1#usize).val = i.val - 1 :=
    wrap_sub_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
  have rx := index_read _ _ _ hx
  have rs := index_read _ _ _ hsh'
  rw [e1] at rs
  have hsb : sh.val ≤ 16 := by rw [rs]; exact hsh _ (by omega)
  have ux := U32.le_max x
  have uf := U32.le_max full
  have c1 := cast64_25 x
  have c2 := cast64_25 full
  have sl := shl64_small25 (UScalar.cast .U64 x) sh (by omega) hsb
  have p2 : 2 ^ sh.val ≤ 65536 := by
    calc 2 ^ sh.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hsb
      _ = 65536 := by norm_num
  have mm := Nat.mul_le_mul ux p2
  have ad := wadd64_25 (UScalar.cast .U64 full) (U64.wrapping_shl (UScalar.cast .U64 x) sh)
    (by rw [sl, c1, c2]; omega)
  have vr := rem_p_val25 _ _ rm castP25 hrm
  rw [ad, sl, c1, c2] at vr
  have hb : rm.val < 2147483647 := by rw [vr]; exact Nat.mod_lt _ (by omega)
  have u1 := upd_val25 _ _ _ _ ho1
  subst hr
  refine ⟨(o1, Usize.wrapping_add i 1#usize), rfl, rfl, ?_, ?_⟩
  · intro k hk
    dsimp only
    rw [u1, if_neg hk]
  · dsimp only
    rw [u1, if_pos rfl, cast_small25 rm hb, vr, rx, rs]

theorem int_lin_done25 (state : Array U32 16#usize) (shifts : Array U32 15#usize)
    (full : U32) (out : Array U32 16#usize) (i : Usize) r
    (hl : ¬ i.val < 16)
    (hh : aspis_r0_poseidon_copy.internal_linear_loop.body state shifts full out i = ok r) : r = .done out := by
  unfold aspis_r0_poseidon_copy.internal_linear_loop.body at hh
  have hn : ¬ i < 16#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem int_lin_loop_val25 (platform : I1.PlatformWord64) (state : Array U32 16#usize)
    (shifts : Array U32 15#usize) (full : U32) (out res : Array U32 16#usize)
    (hsh : ∀ k, k < 15 → (shifts[k]!).val ≤ 16)
    (h : aspis_r0_poseidon_copy.internal_linear_loop state shifts full out 1#usize = ok res) :
    res[0]! = out[0]! ∧ ∀ i, 1 ≤ i → i < 16 →
      (res[i]!).val = (full.val + (state[i]!).val * 2 ^ (shifts[i - 1]!).val) % pM25 := by
  apply writer_read_invariant
    (fun p => aspis_r0_poseidon_copy.internal_linear_loop.body state shifts full p.1 p.2)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ 16 ∧ p.1[0]! = out[0]! ∧ ∀ k, 1 ≤ k → k < p.2.val →
      (p.1[k]!).val = (full.val + (state[k]!).val * 2 ^ (shifts[k - 1]!).val) % pM25)
    (fun b => b[0]! = out[0]! ∧ ∀ k, 1 ≤ k → k < 16 →
      (b[k]!).val = (full.val + (state[k]!).val * 2 ^ (shifts[k - 1]!).val) % pM25)
    ?_ out 1#usize res ⟨by change 1 ≤ 1; omega, by change 1 ≤ 16; omega, rfl,
      by intro k hk hk'; change k < 1 at hk'; omega⟩ h
  intro a i r hi hh
  dsimp only at hi
  by_cases hl : i.val < 16
  · obtain ⟨q, hq, h2, h3, h4⟩ := int_lin_step25 platform state shifts full a i r hl hi.1 hsh hh
    subst hq
    show 1 ≤ q.2.val ∧ q.2.val ≤ 16 ∧ q.1[0]! = out[0]! ∧ ∀ k, 1 ≤ k → k < q.2.val → _
    have hn : q.2.val = i.val + 1 := by
      rw [h2, wrap_add_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)]; rfl
    rw [hn]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [h3 0 (by omega)]; exact hi.2.2.1
    · intro k hk1 hk2
      by_cases he : k = i.val
      · subst he; exact h4
      · rw [h3 k he]; exact hi.2.2.2 k hk1 (by omega)
  · have := int_lin_done25 state shifts full a i r hl hh
    subst this
    show a[0]! = out[0]! ∧ ∀ k, 1 ≤ k → k < 16 → _
    have : i.val = 16 := by omega
    exact ⟨hi.2.2.1, fun k hk1 hk2 => hi.2.2.2 k hk1 (by omega)⟩

/-- The internal linear layer on lane values. -/
def intPart25 (s : Nat → Nat) : Nat := sumFrom25 s 15 % pM25
def intFull25 (s : Nat → Nat) : Nat := (intPart25 s + s 0) % pM25

theorem internal_linear_val25 (platform : I1.PlatformWord64) (state : Array U32 16#usize)
    (shifts : Array U32 15#usize) (res : Array U32 16#usize)
    (hs0 : (state[0]!).val < pM25) (hsh : ∀ k, k < 15 → (shifts[k]!).val ≤ 16)
    (h : aspis_r0_poseidon_copy.internal_linear state shifts = ok res) :
    (res[0]!).val = (intPart25 (st25 state) + pM25 - st25 state 0) % pM25 ∧
    ∀ i, 1 ≤ i → i < 16 →
      (res[i]!).val = (intFull25 (st25 state) + st25 state i * 2 ^ (shifts[i - 1]!).val) % pM25 := by
  unfold aspis_r0_poseidon_copy.internal_linear at h
  simp only [lift, bind_ok] at h
  obtain ⟨part, hp, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s0, hs0', h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨full, hf, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r7, hr7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  have vp := int_part_sum_val25 platform state part hp
  have rs0 := index_read _ _ _ hs0'
  simp only [show (0#usize).val = 0 from rfl] at rs0
  have vf := poseidon_add_val25 _ _ _ hf
  have loop := int_lin_loop_val25 platform state shifts full a res hsh h
  have u1 := upd_val25 _ _ _ _ ha
  simp only [show (0#usize).val = 0 from rfl] at u1
  have hpb : part.val < 2147483647 := by rw [vp]; exact Nat.mod_lt _ (by omega)
  have c1 := cast64_25 part
  have c2 := castP25
  have c3 := cast64_25 s0
  have hp25 : pM25 = 2147483647 := rfl
  have hs0v : s0.val < 2147483647 := by rw [rs0]; exact hs0
  have ad := wadd64_25 (UScalar.cast .U64 part) (UScalar.cast .U64 aspis_r0_poseidon_copy.P)
    (by rw [c1, c2]; omega)
  have sb := wsub64_25 (U64.wrapping_add (UScalar.cast .U64 part) (UScalar.cast .U64 aspis_r0_poseidon_copy.P))
    (UScalar.cast .U64 s0) (by rw [ad, c1, c2, c3]; omega)
  have v7 := rem_p_val25 _ _ r7 castP25 hr7
  rw [sb, ad, c1, c2, c3] at v7
  have hb7 : r7.val < 2147483647 := by rw [v7]; exact Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_⟩
  · rw [loop.1, u1, if_pos rfl, cast_small25 r7 hb7, v7, rs0, vp]
    unfold intPart25 st25
    rfl
  · intro i hi1 hi2
    rw [loop.2 i hi1 hi2, vf, vp, rs0]
    unfold intFull25 intPart25 st25
    rfl

end I2
