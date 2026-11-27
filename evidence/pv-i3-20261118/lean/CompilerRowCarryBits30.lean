import CompilerRowPoseidonStmtEmpty29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- Total loop principle: a loop whose body returns on every invariant state, strictly decreasing a measure on
`cont`, returns, and the returned value satisfies `post`. -/
theorem loop_ok_inv30 {α β : Type} (body : α → Result (ControlFlow α β)) (meas : α → Nat)
    (inv : α → Prop) (post : β → Prop) (x0 : α) (h0 : inv x0)
    (hstep : ∀ x, inv x → ∃ r, body x = ok r ∧ match r with
      | .cont y => inv y ∧ meas y < meas x
      | .done z => post z) :
    ∃ y, loop body x0 = ok y ∧ post y := by
  have hspec := loop.spec_decr_nat meas inv post body x0 ?_ h0
  · exact spec_to_ok29 hspec
  · intro x hx
    obtain ⟨r, hr, hf⟩ := hstep x hx
    show WP.spec _ _
    rw [hr]
    refine (WP.spec_ok r).mpr ?_
    cases r with
    | cont y => exact hf
    | done z => exact hf

/-- Bit `j` of `n`. -/
def bit30 (n j : Nat) : Nat := (n / 2 ^ j) % 2

/-- `t` is where the trailing-ones scan of `n` started at level `l` stops (at level 20 at the latest). -/
def Stop30 (n l t : Nat) : Prop :=
  l ≤ t ∧ t ≤ 20 ∧ (∀ j, l ≤ j → j < t → bit30 n j = 1) ∧ (t = 20 ∨ bit30 n t = 0)

theorem stop_unique30 {n l t t' : Nat} (h : Stop30 n l t) (h' : Stop30 n l t') : t = t' := by
  obtain ⟨hl, ht, hb, he⟩ := h
  obtain ⟨hl', ht', hb', he'⟩ := h'
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · have h1 := hb' t hl hlt
    rcases he with h20 | h0
    · omega
    · omega
  · exact heq
  · have h1 := hb t' hl' hgt
    rcases he' with h20 | h0
    · omega
    · omega

theorem stop_here30 (n l : Nat) (hl : l ≤ 20) (hstop : ¬ (l < 20 ∧ bit30 n l = 1)) : Stop30 n l l := by
  refine ⟨le_refl _, hl, fun j h1 h2 => by omega, ?_⟩
  by_cases h : l < 20
  · right
    have : bit30 n l ≠ 1 := fun e => hstop ⟨h, e⟩
    unfold bit30 at *
    omega
  · left; omega

theorem stop_cons30 (n l t : Nat) (h1 : l ≤ t) (h2 : t ≤ 20) (h5 : ∀ j, l ≤ j → j < t → bit30 n j = 1)
    (hl : t < 20) (hb : bit30 n t ≠ 1) : Stop30 n l t := by
  refine ⟨h1, h2, h5, Or.inr ?_⟩
  have : bit30 n t < 2 := by unfold bit30; exact Nat.mod_lt _ (by decide)
  omega

theorem stop_step30 (n l t : Nat) (hl : l < 20) (hb : bit30 n l = 1) (h : Stop30 n (l + 1) t) : Stop30 n l t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, h2, fun j hj1 hj2 => ?_, h4⟩
  by_cases hjl : j = l
  · subst hjl; exact hb
  · exact h3 j (by omega) hj2

theorem u64_shr_val30 (x : U64) (j : U32) (hj : j.val < 64) :
    (U64.wrapping_shr x j).val = x.val / 2 ^ j.val := by
  have hmod : j.val % 64 = j.val := Nat.mod_eq_of_lt hj
  change (x.bv.ushiftRight (j.val % 64)).toNat = _
  rw [hmod, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem u64_and1_val30 (e : U64) : (e &&& 1#u64).val = e.val % 2 := by
  rw [UScalar.val_and]
  change e.val &&& 1 = _
  exact Nat.and_one_is_mod _

theorem u64_bit_val30 (x : U64) (j : U32) (hj : j.val < 64) :
    (U64.wrapping_shr x j &&& 1#u64).val = bit30 x.val j.val := by
  rw [u64_and1_val30, u64_shr_val30 x j hj]
  rfl

theorem usize_succ30 (platform : I1.PlatformWord64) (c : Usize) (h : c.val < 1000) :
    (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hs : UScalar.size .Usize = 18446744073709551616 := by
    simp [UScalar.size, Usize.size, Usize.numBits, platform, I1.PlatformWord64]
  rw [hs]
  change (c.val + 1) % 18446744073709551616 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_cast_u32_30 (platform : I1.PlatformWord64) (c : Usize) (h : c.val < 1000) :
    (UScalar.cast .U32 c).val = c.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- The bounded append carry word of the semantic terminal: total, and the stopping level of the trailing ones
(capped at 20). -/
theorem bounded_append_carry_loop30 (platform : I1.PlatformWord64) (n : Nat) (index : U64) (carry : Usize)
    (hc : carry.val ≤ 20) (hi : index.val = n / 2 ^ carry.val) :
    ∃ t, aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop index carry = ok t ∧
      Stop30 n carry.val t.val := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
  refine loop_ok_inv30
    (fun p : U64 × Usize =>
      aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body p.1 p.2)
    (fun p => 20 - p.2.val) (fun p => carry.val ≤ p.2.val ∧ p.2.val ≤ 20 ∧ p.1.val = n / 2 ^ p.2.val ∧
      ∀ j, carry.val ≤ j → j < p.2.val → bit30 n j = 1)
    (fun t => Stop30 n carry.val t.val) (index, carry) ⟨le_refl _, hc, hi, fun j h1 h2 => by dsimp only at h2; omega⟩ ?_
  rintro ⟨idx, cur⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
  by_cases hlt : cur < 20#usize
  · have hl20 : cur.val < 20 := by simpa using hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hbit : (idx &&& 1#u64).val = bit30 n cur.val := by
      rw [u64_and1_val30, h3]; rfl
    by_cases hz : (idx &&& 1#u64) = 0#u64
    · simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      show Stop30 n carry.val cur.val
      have hb0 : bit30 n cur.val = 0 := by
        have := congrArg UScalar.val hz
        rw [hbit] at this
        simpa using this
      refine ⟨h1, h2, h4, Or.inr hb0⟩
    · simp only [hz, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have hb1 : bit30 n cur.val = 1 := by
        have hne : (idx &&& 1#u64).val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by simpa using e))
        rw [hbit] at hne
        have : bit30 n cur.val < 2 := by unfold bit30; exact Nat.mod_lt _ (by decide)
        omega
      have hsh : (U64.wrapping_shr idx 1#u32).val = idx.val / 2 := by
        change (idx.bv.ushiftRight (1 % 64)).toNat = _
        rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rfl
      have hs1 := usize_succ30 platform cur (by omega)
      show (carry.val ≤ (Usize.wrapping_add cur 1#usize).val ∧ (Usize.wrapping_add cur 1#usize).val ≤ 20 ∧
        (U64.wrapping_shr idx 1#u32).val = n / 2 ^ (Usize.wrapping_add cur 1#usize).val ∧
        ∀ j, carry.val ≤ j → j < (Usize.wrapping_add cur 1#usize).val → bit30 n j = 1) ∧
        20 - (Usize.wrapping_add cur 1#usize).val < 20 - cur.val
      rw [hs1, hsh, h3]
      refine ⟨⟨by omega, by omega, ?_, fun j hj1 hj2 => ?_⟩, by omega⟩
      · rw [Nat.div_div_eq_div_mul, pow_succ]
      · by_cases hjc : j = cur.val
        · subst hjc; exact hb1
        · exact h4 j hj1 (by omega)
  · have hl20 : ¬ cur.val < 20 := by simpa using hlt
    simp only [hlt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    show Stop30 n carry.val cur.val
    exact ⟨h1, h2, h4, Or.inl (by omega)⟩

theorem POOL_DEPTH_val30 : aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH = 20#usize := by
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  rfl

theorem bounded_append_carry_ok30 (platform : I1.PlatformWord64) (index : U64) :
    ∃ t, aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index = ok t ∧
      Stop30 index.val 0 t.val := by
  have := bounded_append_carry_loop30 platform index.val index 0#usize (by decide) (by simp)
  exact this

#print axioms stop_unique30
#print axioms u64_bit_val30
#print axioms bounded_append_carry_loop30
#print axioms bounded_append_carry_ok30
end I2
