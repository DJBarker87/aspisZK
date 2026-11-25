import Material37c
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! cref37: the schedule-to-masks link.  The layout's `active` array and the `u16` row masks are both computed from the
same constant `Ok` return of `pool_v1_pair_forest_copy_active_rows_v1`; this file proves that their bits agree.  No std
row is used: the two computations are loops over that one returned vector, and a loop over an arbitrary vector of `u16`
whose updates succeed is read back exactly. -/

theorem and32_val37 (a b : U32) : (a &&& b).val = a.val &&& b.val := by simp
theorem and16_val37 (a b : U16) : (a &&& b).val = a.val &&& b.val := by simp
theorem or16_val37 (a b : U16) : (a ||| b).val = a.val ||| b.val := by simp

theorem shl16_val37 (s : U32) : (U16.wrapping_shl 1#u16 s).val = (1 <<< (s.val % 16)) % 65536 := by
  first
  | rfl
  | (simp [U16.wrapping_shl, UScalar.wrapping_shl, UScalar.val, BitVec.toNat_shiftLeft, UScalarTy.numBits])

theorem shl16_one37 (s : U32) : (U16.wrapping_shl 1#u16 s).val = 2 ^ (s.val % 16) := by
  rw [shl16_val37, Nat.shiftLeft_eq]
  have h16 : s.val % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h : 2 ^ (s.val % 16) < 65536 := by
    calc 2 ^ (s.val % 16) < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) h16
      _ = 65536 := by norm_num
  simp [Nat.mod_eq_of_lt h]

theorem shr4_val37 (platform : I1.PlatformWord64) (r : Usize) : (Usize.wrapping_shr r 4#u32).val = r.val / 16 := by
  have hp : System.Platform.numBits = 64 := platform
  unfold Usize.wrapping_shr UScalar.wrapping_shr
  show (r.bv >>> ((4#u32).val % UScalarTy.Usize.numBits)).toNat = r.val / 16
  have h4 : (4#u32).val = 4 := rfl
  have hlt : (4#u32).val % UScalarTy.Usize.numBits = 4 := by
    rw [h4, UScalarTy.Usize_numBits_eq, hp]
  rw [hlt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem and15_val37 (a : U32) : (a &&& 15#u32).val = a.val % 16 := by
  rw [and32_val37]
  have h15 : (15#u32).val = 15 := rfl
  rw [h15]
  have := Nat.and_two_pow_sub_one_eq_mod a.val 4
  simpa using this

theorem and_pow_zero37 (x k : Nat) : (x &&& 2 ^ k = 0) ↔ x.testBit k = false := by
  constructor
  · intro h
    have h1 : (x &&& 2 ^ k).testBit k = false := by rw [h]; simp
    rw [Nat.testBit_and, Nat.testBit_two_pow] at h1
    simpa using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hjk : k = j
    · subst hjk; simp [h]
    · simp [hjk]

theorem eq_zero16_37 (z : U16) : (z = 0#u16) ↔ z.val = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- The probe `x & (1 << (amt & 15))` with `amt % 16 = j`: zero iff bit `j` of `x` is clear. -/
theorem bit_probe_37 (x : U16) (amt : U32) (j : Nat) (hj : amt.val % 16 = j) :
    (x &&& U16.wrapping_shl 1#u16 (amt &&& 15#u32)).val = x.val &&& 2 ^ j := by
  rw [and16_val37, shl16_one37, and15_val37]
  have hj16 : j < 16 := by rw [← hj]; exact Nat.mod_lt _ (by norm_num)
  have : amt.val % 16 % 16 = j := by rw [hj]; exact Nat.mod_eq_of_lt hj16
  rw [this]

theorem probe_zero_iff37 (x : U16) (amt : U32) (j : Nat) (hj : amt.val % 16 = j) :
    ((x &&& U16.wrapping_shl 1#u16 (amt &&& 15#u32)) = 0#u16) ↔ x.val.testBit j = false := by
  rw [eq_zero16_37, bit_probe_37 x amt j hj, and_pow_zero37]

theorem probe_ne_iff37 (x : U16) (amt : U32) (j : Nat) (hj : amt.val % 16 = j) :
    ((x &&& U16.wrapping_shl 1#u16 (amt &&& 15#u32)) != 0#u16) = x.val.testBit j := by
  have h := probe_zero_iff37 x amt j hj
  by_cases hb : x.val.testBit j = true
  · have : ¬ ((x &&& U16.wrapping_shl 1#u16 (amt &&& 15#u32)) = 0#u16) := by
      intro h0; have := h.mp h0; simp [hb] at this
    simp [hb, bne_iff_ne, this]
  · have hb' : x.val.testBit j = false := by simpa using hb
    have := h.mpr hb'
    simp [hb', this]

/-- Bit `r` of a mask array: word `r / 16`, bit `r % 16`. -/
def maskBitB37 (m : Array U16 64#usize) (r : Nat) : Bool := (m.val[r / 16]!).val.testBit (r % 16)

/-- Membership of a row number in a list of `u16` rows, as a Boolean. -/
def inRows37 (l : List U16) (r : Nat) : Bool := l.any (fun x => decide (x.val = r))

theorem inRows_snoc37 (l : List U16) (x : U16) (r : Nat) :
    inRows37 (l ++ [x]) r = (inRows37 l r || decide (x.val = r)) := by
  simp [inRows37, List.any_append]

theorem inRows_take_succ37 (l : List U16) (j : Nat) (hj : j < l.length) (r : Nat) :
    inRows37 (l.take (j + 1)) r = (inRows37 (l.take j) r || decide ((l[j]!).val = r)) := by
  have : l.take (j + 1) = l.take j ++ [l[j]!] := by
    rw [List.take_succ, List.getElem?_eq_getElem hj]
    simp [getElem!_pos l j hj]
  rw [this, inRows_snoc37]

/-- A successful `update` of an array: the read-back of every cell. -/
theorem array_update_get37 {α : Type} {n : Usize} (a b : Array α n) (i : Usize) (x : α)
    (h : Array.update a i x = ok b) (k : Nat) :
    i.val < a.val.length ∧ b.val[k]? = (if k = i.val then (if k < a.val.length then some x else none) else a.val[k]?) := by
  obtain ⟨hb, hs⟩ := array_update_read26 a i x b h
  refine ⟨hb, ?_⟩
  rw [hs]
  by_cases hk : k = i.val
  · subst hk
    rw [List.getElem?_set_self hb]
    have hbn : i.val < n.val := by rw [← a.property]; exact hb
    simp [hb, hbn]
  · rw [List.getElem?_set_ne (Ne.symm hk)]
    simp [hk]

theorem getb37 {α : Type} [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length) (x : α) (h : l[i]? = some x) :
    l[i]! = x := by
  rw [getElem!_pos l i hi]
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

/-- The active array read back from the masks. -/
theorem active_from_masks_37 (platform : I1.PlatformWord64) (masks : Array U16 64#usize) (a : Array Bool 1024#usize)
    (h : aspis_prover.state_only_entropy.pool_v1_active_rows_from_masks masks = ok a) :
    ∀ r, r < 1024 → a.val[r]? = some (maskBitB37 masks r) := by
  unfold aspis_prover.state_only_entropy.pool_v1_active_rows_from_masks
    aspis_prover.state_only_entropy.pool_v1_active_rows_from_masks_loop at h
  dsimp only at h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => aspis_prover.state_only_entropy.pool_v1_active_rows_from_masks_loop.body masks p.1 p.2.1 p.2.2)
    (fun p => p.2.1.val ≤ 1024 ∧ p.2.2.val = p.2.1.val ∧
      ∀ k, k < 1024 → p.1.val[k]? = some (if k < p.2.1.val then maskBitB37 masks k else false))
    (fun out => ∀ k, k < 1024 → out.val[k]? = some (maskBitB37 masks k))
    (by
      rintro ⟨act, row, amt⟩ ⟨hle, hamt, hact⟩ r hr
      dsimp only at hle hamt hact hr
      unfold aspis_prover.state_only_entropy.pool_v1_active_rows_from_masks_loop.body at hr
      obtain ⟨i, hi, hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hlt : row < i
      · simp only [hlt, ite_true] at hr
        have hrow : row.val < 1024 := by
          have := (UScalar.lt_equiv row i).mp hlt; omega
        simp only [lift, bind_ok] at hr
        obtain ⟨i2, hi2, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨a2, ha2, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have hs := shr4_val37 platform row
        have hi2' := I2.index_read masks _ _ hi2
        have hmlen : masks.val.length = 64 := masks.property
        have hq2 := and15_val37 amt
        have hu := array_update_get37 act _ row _ ha2
        have h1 : (1#usize).val = 1 := by simp
        have hw := I2.wrap_add_small platform row 1#usize (by rw [h1]; omega)
        have hamw : (U32.wrapping_add amt 1#u32).val = amt.val + 1 := by
          rw [U32.wrapping_add_val_eq]
          have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
            have hb : UScalarTy.U32.numBits = 32 := rfl
            rw [UScalar.size_def, hb]; norm_num
          have h1u : (1#u32).val = 1 := by simp
          have : amt.val + (1#u32).val < UScalar.size UScalarTy.U32 := by rw [h32, h1u]; omega
          rw [Nat.mod_eq_of_lt this, h1u]
        refine ⟨by rw [hw, h1]; omega, by rw [hamw, hw, h1, hamt], ?_⟩
        intro k hk
        rw [(hu k).2, hw, h1]
        by_cases hkr : k = row.val
        · have hkl : k < act.val.length := by rw [act.property]; exact hk
          rw [if_pos hkr, if_pos hkl, if_pos (show k < row.val + 1 by omega)]
          congr 1
          have hm : i2 = masks.val[k / 16]! := by
            rw [hi2', Array.getElem!_Nat_eq, hs, hkr]
          simp only [maskBitB37]
          rw [← hm]
          exact probe_ne_iff37 i2 amt (k % 16) (by rw [hamt, hkr])
        · have hne : ¬ (k = row.val) := hkr
          simp only [hne, ite_false]
          rw [hact k hk]
          by_cases hk2 : k < row.val
          · simp [hk2, show k < row.val + 1 from by omega]
          · simp [hk2, show ¬ k < row.val + 1 from by omega]
      · simp only [hlt, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro k hk
        have hge : 1024 ≤ row.val := by
          have := (UScalar.le_equiv i row).mp (not_lt.mp hlt); omega
        rw [hact k hk]
        simp [show k < row.val from by omega])
    (Array.repeat 1024#usize false, 0#usize, 0#u32) ⟨by simp, by simp, ?_⟩ a h
  · intro r hr
    have := key r hr
    exact this
  · intro k hk
    rw [Array.repeat_val, List.getElem?_replicate]
    have h1024 : (1024#usize).val = 1024 := by simp
    simp [h1024, hk]

end I3
