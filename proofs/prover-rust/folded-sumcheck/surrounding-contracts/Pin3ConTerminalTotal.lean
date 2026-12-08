import Pin3ConSemanticPackedTotal

/-!
# Totality of `r0.Public.terminal_qm31`

Discharges totality of the semantic terminal evaluator
`aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31`
for every `(claims, point, c)` and every public input satisfying
`ValidPublic`.

The four checks in `ValidSemanticPublic` depend only on the public statement
(independent of the sumcheck point, claims, or challenges).
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open ProverAspis

namespace Pin3Con

private theorem usize_two_pow_ge_s : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by omega) System.Platform.le_numBits

private theorem usize_add_const (a b c : Usize) (hab : a.val + b.val = c.val)
    (hlt : c.val < 2 ^ 32) : a + b = ok c := by
  have hp := usize_two_pow_ge_s
  simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalarTy.Usize_numBits_eq]
  split_ifs with h
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    exact hab
  · exfalso
    exact h (by change a.val + b.val < 2 ^ System.Platform.numBits; omega)

private theorem selected_h1_col_eq :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN = ok 26#usize := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN
    aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
  exact usize_add_const 16#usize 10#usize 26#usize (by decide) (by decide)

private theorem selected_g_col_eq :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN = ok 27#usize := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN
  rw [selected_h1_col_eq]
  simp only [bind_tc_eq, bind_ok]
  exact usize_add_const 26#usize 1#usize 27#usize (by decide) (by decide)

private theorem selected_terminal_cols_eq :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1 =
      ok 28#usize := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1
    aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
  have h1 : 16#usize + 10#usize = ok 26#usize :=
    usize_add_const 16#usize 10#usize 26#usize (by decide) (by decide)
  have h2 : 26#usize + 2#usize = ok 28#usize :=
    usize_add_const 26#usize 2#usize 28#usize (by decide) (by decide)
  simp only [h1, h2, bind_tc_eq, bind_ok]

private theorem value_limit_eq :
    aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
  unfold aspis_statement.spend.VALUE_LIMIT
  rfl

private theorem usize_div_mod_28_total (x : Usize) (hx : x.val < 84) :
    ∃ q r : Usize, x / 28#usize = ok q ∧ x % 28#usize = ok r ∧ q.val < 3 ∧ r.val < 28 := by
  have hp := usize_two_pow_ge_s
  have h28v : (28#usize).bv.toNat = 28 := by
    change (28#usize).val = 28
    rfl
  have h28ne : (28#System.Platform.numBits) ≠ 0#System.Platform.numBits := by
    intro h
    have hv := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : 28 < 2 ^ System.Platform.numBits)] at hv
  refine ⟨⟨Div.div x.bv (28#usize).bv⟩, ⟨Mod.mod x.bv (28#usize).bv⟩, ?_, ?_, ?_, ?_⟩
  · simp [HDiv.hDiv, UScalar.div]
    exact h28ne
  · simp [HMod.hMod, UScalar.rem]
  · have hq : (⟨Div.div x.bv (28#usize).bv⟩ : Usize).val = x.val / 28 :=
      (@BitVec.toNat_udiv _ x.bv (28#usize).bv).trans (by rw [h28v]; rfl)
    omega
  · have hr : (⟨Mod.mod x.bv (28#usize).bv⟩ : Usize).val = x.val % 28 :=
      (@BitVec.toNat_umod _ x.bv (28#usize).bv).trans (by rw [h28v]; rfl)
    omega

private theorem usize_mul_val_t (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  have hp := usize_two_pow_ge_s
  change (a.bv * b.bv).toNat = a.val * b.val
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by change a.val * b.val < 2 ^ System.Platform.numBits; omega)]
  rfl

private theorem usize_add_val_t (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hp := usize_two_pow_ge_s
  change (a.bv + b.bv).toNat = a.val + b.val
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change a.val + b.val < 2 ^ System.Platform.numBits; omega)]
  rfl

private theorem usize_sub_val_t (a b : Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have hlt : a.val < 2 ^ System.Platform.numBits := a.bv.isLt
  change (a.bv - b.bv).toNat = a.val - b.val
  rw [BitVec.toNat_sub_of_le (by exact h)]
  rfl

theorem selected_claim_total
    (claims : Std.Array aspis_core.field.QM31 84#usize)
    (pt col : Usize) (h : pt.val * 28 + col.val < 84) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim claims pt col = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim
  rw [selected_terminal_cols_eq]
  set i1 : Usize := Std.Usize.wrapping_mul pt 28#usize
  have hi1 : i1.val = pt.val * 28 := usize_mul_val_t pt 28#usize (by change pt.val * 28 < 2 ^ 32; omega)
  set i2 : Usize := Std.Usize.wrapping_add i1 col
  have hi2 : i2.val = i1.val + col.val := usize_add_val_t i1 col (by change i1.val + col.val < 2 ^ 32; omega)
  obtain ⟨out, hout⟩ := array_index_total' claims i2 (by change i2.val < 84; omega)
  exact ⟨out, by simp [hout, lift, bind_tc_eq, bind_ok, i1, i2]⟩

theorem poseidon_selectors_total
    (hclone : StdRangeCloneUsizeTotal)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors
  set s := Array.to_slice (Array.make 1#usize
    [({ start := 0#usize, «end» := 57#usize } : core.ops.range.Range Std.Usize)])
  obtain ⟨q, hq⟩ := sum_high_total hclone selectors s (by
    intro r hr
    have hr' : r = { start := 0#usize, «end» := 57#usize } := by
      simpa [s, Array.to_slice, Array.make] using hr
    subst hr'
    decide)
  exact ⟨{ block := q, «local» := selectors.low }, by simp [hq, lift, bind_tc_eq, bind_ok, s]⟩

theorem copy_variant_total
    (variant : aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant variant = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant
  cases variant <;> exact ⟨_, rfl⟩

theorem equality_value_total
    (left right : Std.Array aspis_core.field.QM31 10#usize) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value left right = ok out := by
  have hcall : ∀ a b : aspis_core.field.QM31,
      ∃ q, aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call
        () (a, b) = ok q := by
    intro a b
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call
    obtain ⟨ab, hab⟩ := qm31_mul_total a b
    obtain ⟨q, hq⟩ := qm31_sub_total aspis_core.field.QM31.ONE a
    obtain ⟨q1, hq1⟩ := qm31_sub_total q b
    obtain ⟨q2, hq2⟩ := qm31_add_total q1 ab
    obtain ⟨q3, hq3⟩ := qm31_add_total q2 ab
    exact ⟨q3, by simp [hab, hq, hq1, hq2, hq3, bind_tc_eq, bind_ok]⟩
  have hloop : ∀ k : Nat, ∀ prod : aspis_core.field.QM31, ∀ idx : Usize,
      idx.val + k = 10 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
        left right prod idx = ok out := by
    intro k
    induction k with
    | zero =>
      intro prod idx hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
      refine ⟨prod, Pin3Fold.loop_done_step _ _ prod ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body
      have hge : ¬ (idx.val < 10) := by omega
      simp [hge, lift, bind_tc_eq, bind_ok]
    | succ k ih =>
      intro prod idx hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
      have hlt : idx.val < 10 := by omega
      obtain ⟨q, hq⟩ := array_index_total' left idx (by change idx.val < 10; omega)
      obtain ⟨q1, hq1⟩ := array_index_total' right idx (by change idx.val < 10; omega)
      obtain ⟨q2, hq2⟩ := hcall q q1
      obtain ⟨prod1, hprod1⟩ := qm31_mul_total prod q2
      set idx1 : Usize := Std.Usize.wrapping_add idx 1#usize
      have hidx1 : idx1.val = idx.val + 1 := usize_add_val_t idx 1#usize (by change idx.val + 1 < 2 ^ 32; omega)
      obtain ⟨out, hout⟩ := ih prod1 idx1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (prod1, idx1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body
      simp [hlt, hq, hq1, hq2, hprod1, lift, bind_tc_eq, bind_ok, idx1]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value
  obtain ⟨q, hq⟩ := array_index_total' left 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := array_index_total' right 0#usize (by decide)
  obtain ⟨prod, hprod⟩ := hcall q q1
  obtain ⟨out, hout⟩ := hloop 9 prod 1#usize (by decide)
  exact ⟨out, by simp [hq, hq1, hprod, hout, bind_tc_eq, bind_ok]⟩

theorem composition_parts_loop0_total
    (semantic : Std.Array aspis_core.field.QM31 24#usize)
    (prepared_theta : aspis_core.field.PreparedQm31Multiplier)
    (k : Nat) (comp : aspis_core.field.QM31) (idx : Usize)
    (hidx : idx.val = k) (hk : k ≤ 24) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
      semantic prepared_theta comp idx = ok out := by
  induction k generalizing comp idx with
  | zero =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
    refine ⟨comp, Pin3Fold.loop_done_step _ _ comp ?_⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body
    have hng : ¬ (idx > 0#usize) := by
      change ¬ (0 < idx.val)
      omega
    simp [hng]
  | succ k ih =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
    have hgt : idx > 0#usize := by
      change 0 < idx.val
      omega
    set idx1 : Usize := Std.Usize.wrapping_sub idx 1#usize
    have hidx1 : idx1.val = k := by
      have h : idx1.val = idx.val - (1#usize).val := usize_sub_val_t idx 1#usize (by change 1 ≤ idx.val; omega)
      have h1 : (1#usize).val = 1 := rfl
      omega
    obtain ⟨q, hq⟩ := prepared_qm31_mul_total prepared_theta comp
    obtain ⟨q1, hq1⟩ := array_index_total' semantic idx1 (by change idx1.val < 24; omega)
    obtain ⟨comp1, hcomp1⟩ := qm31_add_total q q1
    obtain ⟨out, hout⟩ := ih comp1 idx1 hidx1 (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (comp1, idx1) _ ?_ hout⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body
    simp [hgt, hq, hq1, hcomp1, lift, bind_tc_eq, bind_ok, idx1]

theorem composition_parts_loop1_total
    (poseidon : Std.Array aspis_core.field.QM31 4#usize)
    (prepared_theta : aspis_core.field.PreparedQm31Multiplier)
    (k : Nat) (comp : aspis_core.field.QM31) (idx : Usize)
    (hidx : idx.val = k) (hk : k ≤ 4) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
      poseidon prepared_theta comp idx = ok out := by
  induction k generalizing comp idx with
  | zero =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
    refine ⟨comp, Pin3Fold.loop_done_step _ _ comp ?_⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body
    have hng : ¬ (idx > 0#usize) := by
      change ¬ (0 < idx.val)
      omega
    simp [hng]
  | succ k ih =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
    have hgt : idx > 0#usize := by
      change 0 < idx.val
      omega
    set idx1 : Usize := Std.Usize.wrapping_sub idx 1#usize
    have hidx1 : idx1.val = k := by
      have h : idx1.val = idx.val - (1#usize).val := usize_sub_val_t idx 1#usize (by change 1 ≤ idx.val; omega)
      have h1 : (1#usize).val = 1 := rfl
      omega
    obtain ⟨q, hq⟩ := prepared_qm31_mul_total prepared_theta comp
    obtain ⟨q1, hq1⟩ := array_index_total' poseidon idx1 (by change idx1.val < 4; omega)
    obtain ⟨comp1, hcomp1⟩ := qm31_add_total q q1
    obtain ⟨out, hout⟩ := ih comp1 idx1 hidx1 (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (comp1, idx1) _ ?_ hout⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body
    simp [hgt, hq, hq1, hcomp1, lift, bind_tc_eq, bind_ok, idx1]

/-! ## Public statement validity predicate -/

/-- The four public-input-only checks enforced by `composition_parts`.
    None of these depend on the sumcheck point, claims, or challenges. -/
structure ValidSemanticPublic
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic) : Prop where
  hwithdraw :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount sp.withdrawal_amount = ok false
  hfee_lt : sp.fee_amount.val < 1073741824
  hfee_valid :
    aspis_statement.pool_v1.payment_relation.validate_fee sp.fee_amount sp.fee_payout_token_account =
      ok (core.result.Result.Ok ())
  htransition :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition sp =
      ok (core.result.Result.Ok ())

/-- Validity predicate on `r0.Public`. -/
def ValidPublic
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) : Prop :=
  ∃ sp, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp ∧
    ValidSemanticPublic sp

theorem composition_parts_total
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hvalid : ValidSemanticPublic pub)
    (claims : Std.Array aspis_core.field.QM31 84#usize)
    (point : Std.Array aspis_core.field.QM31 10#usize)
    (lambda chi theta : aspis_core.field.QM31) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts
      pub claims point lambda chi theta = ok (core.result.Result.Ok out) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts
  have hfee_nge : ¬ (pub.fee_amount >= 1073741824#u32) := by
    have hlt := hvalid.hfee_lt
    change ¬ (1073741824 ≤ pub.fee_amount.val)
    omega
  obtain ⟨a, ha⟩ := from_fn_total_usize 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claims (fun i hi => by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨q, hq⟩ := selected_claim_total claims 0#usize i (by change 0 * 28 + i.val < 84; change i.val < 16 at hi; omega)
      exact ⟨q, by simp [hq, bind_tc_eq, bind_ok]⟩)
  obtain ⟨a1, ha1⟩ := from_fn_total_usize 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claims (fun i hi => by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨q, hq⟩ := selected_claim_total claims 1#usize i (by change 1 * 28 + i.val < 84; change i.val < 16 at hi; omega)
      exact ⟨q, by simp [hq, bind_tc_eq, bind_ok]⟩)
  obtain ⟨a2, ha2⟩ := from_fn_total_usize 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claims (fun i hi => by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨q, hq⟩ := selected_claim_total claims 2#usize i (by change 2 * 28 + i.val < 84; change i.val < 16 at hi; omega)
      exact ⟨q, by simp [hq, bind_tc_eq, bind_ok]⟩)
  obtain ⟨mask_only, hmask⟩ := from_fn_total_usize 10#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claims (fun i hi => by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
      have hi' : i.val < 10 := hi
      set idx : Usize := Std.Usize.wrapping_add 16#usize i
      have hidx : idx.val = 16 + i.val := usize_add_val_t 16#usize i (by change 16 + i.val < 2 ^ 32; omega)
      obtain ⟨q, hq⟩ := selected_claim_total claims 0#usize idx (by change 0 * 28 + idx.val < 84; omega)
      exact ⟨q, by simp [hq, lift, bind_tc_eq, bind_ok, idx]⟩)
  obtain ⟨selectors, hsel⟩ := selectors_boxed_at_point_total point
  obtain ⟨sops, hsops⟩ := poseidon_selectors_total hclone selectors
  obtain ⟨poseidon, hpos⟩ := evaluate_state_only_poseidon_oracle_projected_total hmap
    { z := a, succ_z := a1, xor12_z := a2 } sops
  obtain ⟨semantic, hsem⟩ := semantic_packed_total hmap hclone pub
    { z := a, succ_z := a1, xor12_z := a2 } selectors
  obtain ⟨h1_z, hh1⟩ := selected_claim_total claims 0#usize 26#usize (by decide)
  obtain ⟨cv, hcv⟩ := copy_variant_total pub.variant
  obtain ⟨copy, hcopy⟩ := pair_forest_copy_evaluate_with_selectors_total hco htz
    a h1_z selectors lambda chi pub.transition.live_snapshot.next_pair_index cv
  obtain ⟨ptheta, hptheta⟩ := prepared_qm31_new_total theta
  have hlen_sem : (Slice.len (Array.to_slice semantic)).val = 24 := by
    simp [Slice.len, Array.to_slice]
  obtain ⟨comp0, hcomp0⟩ := composition_parts_loop0_total semantic ptheta 24 copy.residual
    (Slice.len (Array.to_slice semantic)) hlen_sem (by omega)
  have hlen_pos : (Slice.len (Array.to_slice poseidon)).val = 4 := by
    simp [Slice.len, Array.to_slice]
  obtain ⟨comp1, hcomp1⟩ := composition_parts_loop1_total poseidon ptheta 4 comp0
    (Slice.len (Array.to_slice poseidon)) hlen_pos (by omega)
  obtain ⟨g, hg⟩ := selected_claim_total claims 0#usize 27#usize (by decide)
  exact ⟨(comp1, a, mask_only, g, h1_z, copy.active), by
    simp [hvalid.hwithdraw, value_limit_eq, hvalid.hfee_lt, hvalid.hfee_valid, hvalid.htransition,
      core.result.Result.Insts.CoreOpsTry.branch,
      ha, ha1, ha2, hmask, hsel, hsops, hpos, hsem, selected_h1_col_eq, hh1,
      hcv, hcopy, hptheta, hcomp0, hcomp1, selected_g_col_eq, hg,
      lift, bind_tc_eq, bind_ok]⟩

theorem terminal_parts_total
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hvalid : ValidSemanticPublic pub)
    (claims : Std.Array aspis_core.field.QM31 84#usize)
    (point : Std.Array aspis_core.field.QM31 10#usize)
    (lambda chi theta : aspis_core.field.QM31)
    (zc : Std.Array aspis_core.field.QM31 10#usize)
    (mu : aspis_core.field.QM31) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
      pub claims point lambda chi theta zc mu = ok (core.result.Result.Ok out) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
  obtain ⟨⟨comp, c1, mask_only, g, h1_z, copy_active⟩, hcp⟩ :=
    composition_parts_total hmap hclone hco htz pub hvalid claims point lambda chi theta
  obtain ⟨q, hq⟩ := equality_value_total zc point
  obtain ⟨q1, hq1⟩ := qm31_mul_total q comp
  obtain ⟨q2, hq2⟩ := qm31_mul_total mu h1_z
  obtain ⟨q3, hq3⟩ := qm31_add_total q1 q2
  obtain ⟨q4, hq4⟩ := qm31_mul_total mu mu
  obtain ⟨q5, hq5⟩ := qm31_sub_total aspis_core.field.QM31.ONE copy_active
  obtain ⟨q6, hq6⟩ := qm31_mul_total q5 h1_z
  obtain ⟨q7, hq7⟩ := qm31_mul_total q4 q6
  obtain ⟨orig, horig⟩ := qm31_add_total q3 q7
  exact ⟨(orig, c1, mask_only, g), by
    simp [hcp, core.result.Result.Insts.CoreOpsTry.branch,
      hq, hq1, hq2, hq3, hq4, hq5, hq6, hq7, horig, bind_tc_eq, bind_ok]⟩

theorem public_terminal_qm31_total
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hvalid : ValidPublic self)
    (claims : Std.Array (Std.Array aspis_core.field.QM31 29#usize) 3#usize)
    (alpha : Std.Array aspis_core.field.QM31 10#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      self claims alpha c = ok (core.result.Result.Ok out) := by
  obtain ⟨sp, hsem, hsp⟩ := hvalid
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
  obtain ⟨selected, hsel⟩ := from_fn_total_usize 84#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claims (fun i hi => by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨q, r, hq, hr, hql, hrl⟩ := usize_div_mod_28_total i (by change i.val < 84; exact hi)
      obtain ⟨a, ha⟩ := array_index_total' claims q (by change q.val < 3; exact hql)
      obtain ⟨v, hv⟩ := array_index_total' a r (by change r.val < 29; omega)
      exact ⟨v, by simp [hq, hr, ha, hv, bind_tc_eq, bind_ok]⟩)
  obtain ⟨⟨orig, c1, mask_only, g⟩, htp⟩ :=
    terminal_parts_total hmap hclone hco htz sp hsp selected alpha c.lambda c.chi c.theta c.zc c.mu
  exact ⟨orig, by
    simp [hsel, hsem, htp, core.result.Result.map, core.result.Result.map_err,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once,
      bind_tc_eq, bind_ok]⟩

#print axioms Pin3Con.composition_parts_total
#print axioms Pin3Con.terminal_parts_total
#print axioms Pin3Con.public_terminal_qm31_total

end Pin3Con
