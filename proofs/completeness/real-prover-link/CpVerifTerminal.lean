import CpVerifTermCopy
import CpVerifTermPacked
import CpVerifTermPoseidonB
import AspisSemanticPublicDomains

/-!
# Closing `hTerminal`: Full Cross-Emission Equivalence for `r0.Public.terminal_qm31`

Composes:
- `CopyBridge.pa_evaluate_with_selectors_eq_x1` (`CpVerifTermCopy`)
- `PackedBridge.pa_semantic_packed_eq_x1` (`CpVerifTermPacked`)
- `PoseidonBridge.{pa_selectors_boxed_at_point_eq_x1, pa_poseidon_selectors_eq_x1,
    pa_poseidon_oracle_eq_x1, pa_equality_value_eq_x1}` (`CpVerifTermPoseidon`)

to prove that on every input in the verifier's domain (`CanonPublic pub`, canonical
`claims`, canonical `alpha`, canonical `ch`), `ProverAspis...r0.Public.terminal_qm31` and
`AspisX1...r0.Public.terminal_qm31` produce the exact same result (both `Ok` with the same
canonical `QM31`, or both `Err .Public`).

Gives BOTH directions:
- `pa_terminal_qm31_ok_implies_x1` (PA → X1, closing `hTerminal` in `verify_unobserved_pa_to_x1`)
- `x1_terminal_qm31_ok_implies_pa` (X1 → PA, needed for the reverse verifier bridge)

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase
open CpLink.VerifyBridge

namespace CpVerif
namespace TerminalBridge

open PackedBridge PoseidonBridge

def trSemTermError :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1 →
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.PoolV1PairForestSemanticTerminalErrorV1
  | .InvalidPublicAmount => .InvalidPublicAmount
  | .InvalidAppendTransition => .InvalidAppendTransition

def trPaymentErr :
    ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError →
    AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError :=
  fun _ => .InvalidFee

private theorem let_prod_do_t {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) := (a, b); f x y) = f a b := rfl

private theorem pa_value_limit_val :
    ProverAspis.aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 ∧
    AspisX1.aspis_statement.spend.VALUE_LIMIT = ok 1073741824#u32 := by
  constructor
  · unfold ProverAspis.aspis_statement.spend.VALUE_LIMIT; rfl
  · unfold AspisX1.aspis_statement.spend.VALUE_LIMIT; rfl

private theorem pa_validate_fee_eq_x1 (amount : U32) (payout : Array U8 32#usize) :
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee amount payout =
    mapRes (mapCoreRes id trPaymentErr)
      (ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee amount payout) := by
  unfold AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee
    ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee
  rw [pa_value_limit_val.1, pa_value_limit_val.2, bind_ok, bind_ok]
  by_cases hge : amount >= 1073741824#u32
  · simp [hge, mapRes_ok, mapCoreRes, trPaymentErr]
  · simp only [hge, ↓reduceIte, mapRes_bind]
    congr 1; funext b
    by_cases hne : ((amount = 0#u32) != b) = true
    · simp [hne, mapRes_ok, mapCoreRes, trPaymentErr]
    · simp [hne, mapRes_ok, mapCoreRes]

private theorem pa_invalid_withdrawal_amount_eq_x1 (wa : Option U32) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount wa =
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount wa := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount
  rfl

private theorem pa_validate_transition_eq_x1
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition (trSemanticPublic p) =
    mapRes (mapCoreRes id trSemTermError)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition p) := by
  have hcap : AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY =
      ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY := by
    unfold AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
      ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
      AspisX1.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
      ProverAspis.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH; rfl
  have hcarry : ∀ idx,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry idx =
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry idx := by
    intro idx
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
    rfl
  have hempty : ∀ lvl,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root lvl =
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root lvl := by
    intro lvl
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root
    have hroots : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 =
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 := by
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1; rfl
    rw [hroots]
    congr 1
  have hm31eq : AspisX1.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 =
      ProverAspis.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 := rfl
  have hloop : ∀ it a (a1 : ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) idx carry,
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop it a (trAfterstate a1) idx carry =
      mapRes (mapCoreRes id trSemTermError)
        (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop it a a1 idx carry) := by
    intro it a a1 idx carry
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop
    apply loop_map_eq id (mapCoreRes id trSemTermError)
    intro it1
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop.body
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition_loop.body
    simp only [trAfterstate, hempty, hm31eq, mapRes_bind, mapRes_ok]
    congr 1; funext ⟨o, it2⟩
    cases o with
    | none => simp [mapRes_ok, CpLink.VerifyBridge.mapCF2, mapCoreRes]
    | some lvl =>
      rw [let_prod_do_t, let_prod_do_t]
      dsimp only
      by_cases h1 : lvl = carry
      · simp only [h1, ↓reduceIte]
        by_cases h2 : carry < 20#usize
        · simp [h2, mapRes_ok, CpLink.VerifyBridge.mapCF2]
        · simp only [h2, ↓reduceIte, mapRes_bind]
          congr 1; funext ⟨it3, exp⟩; rw [let_prod_do_t, let_prod_do_t]
          simp only [mapRes_bind]
          congr 1; funext x; congr 1; funext b
          cases b <;> simp [mapRes_ok, CpLink.VerifyBridge.mapCF2, mapCoreRes, trSemTermError]
      · simp only [h1, ↓reduceIte, mapRes_bind]
        congr 1; funext ⟨it3, exp⟩; rw [let_prod_do_t, let_prod_do_t]
        simp only [mapRes_bind]
        congr 1; funext x; congr 1; funext b
        cases b <;> simp [mapRes_ok, CpLink.VerifyBridge.mapCF2, mapCoreRes, trSemTermError]
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition
  simp only [trSemanticPublic, trLatePublic, trLiveSnapshot, hcap, hcarry, lift, bind_tc_eq, mapRes_bind]
  congr 1; funext b; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mapRes_bind]
    congr 1; funext b1; cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (p.transition.live_snapshot.sequence != p.transition.live_snapshot.next_pair_index)
      · simp only [Bool.false_eq_true, ↓reduceIte, mapRes_bind]
        congr 1; funext cap
        by_cases hge : p.transition.live_snapshot.next_pair_index >= cap
        · simp [hge, mapRes_ok, mapCoreRes, trSemTermError]
        · simp only [hge, ↓reduceIte]
          cases U64.checked_add p.transition.live_snapshot.next_pair_index 1#u64 with
          | none => simp [mapRes_ok, mapCoreRes, trSemTermError]
          | some next =>
            simp only [bind_ok]
            change (if (next != p.transition.candidate_afterstate.next_pair_index) = true then _ else _) =
              mapRes (mapCoreRes id trSemTermError) (if (next != p.transition.candidate_afterstate.next_pair_index) = true then _ else _)
            cases (next != p.transition.candidate_afterstate.next_pair_index)
            · simp only [Bool.false_eq_true, ↓reduceIte, mapRes_bind]
              congr 1; funext carry; exact hloop _ _ _ _ carry
            · simp [mapRes_ok, mapCoreRes, trSemTermError]
      · simp [mapRes_ok, mapCoreRes, trSemTermError]
    · simp [mapRes_ok, mapCoreRes, trSemTermError]
  · simp [mapRes_ok, mapCoreRes, trSemTermError]

private theorem pa_selected_h1_col :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN = ok 26#usize := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
    ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
  obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.add_spec (x := 16#usize) (y := 10#usize) (by scalar_tac))
  rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem x1_selected_h1_col :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN = ok 26#usize := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
    AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
  obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.add_spec (x := 16#usize) (y := 10#usize) (by scalar_tac))
  rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem pa_selected_g_col :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN = ok 27#usize := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN
  rw [pa_selected_h1_col, bind_ok]
  obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.add_spec (x := 26#usize) (y := 1#usize) (by scalar_tac))
  rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem x1_selected_g_col :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN = ok 27#usize := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN
  rw [x1_selected_h1_col, bind_ok]
  obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.add_spec (x := 26#usize) (y := 1#usize) (by scalar_tac))
  rw [hr]; congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem pa_selected_cols_v1 :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1 = ok 28#usize := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
    ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
  obtain ⟨r1, hr1, hr1v⟩ := wp_to_ok_l (UScalar.add_spec (x := 16#usize) (y := 10#usize) (by scalar_tac))
  have hr1_eq : r1 = 26#usize := UScalar.eq_of_val_eq (by scalar_tac)
  subst hr1_eq
  rw [hr1, bind_ok]
  obtain ⟨r2, hr2, hr2v⟩ := wp_to_ok_l (UScalar.add_spec (x := 26#usize) (y := 2#usize) (by scalar_tac))
  rw [hr2]; congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem x1_selected_cols_v1 :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1 = ok 28#usize := by
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1
    AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
  obtain ⟨r1, hr1, hr1v⟩ := wp_to_ok_l (UScalar.add_spec (x := 16#usize) (y := 10#usize) (by scalar_tac))
  have hr1_eq : r1 = 26#usize := UScalar.eq_of_val_eq (by scalar_tac)
  subst hr1_eq
  rw [hr1, bind_ok]
  obtain ⟨r2, hr2, hr2v⟩ := wp_to_ok_l (UScalar.add_spec (x := 26#usize) (y := 2#usize) (by scalar_tac))
  rw [hr2]; congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem pa_selected_claim_eq_x1
    (claims : Array ProverAspis.aspis_core.field.QM31 84#usize)
    (pt col : Usize) (hpt : pt.val < 3) (hcol : col.val < 28) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim claims pt col =
      ok (claims.val[pt.val * 28 + col.val]'(by rw [claims.property]; scalar_tac)) ∧
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim
      (mapArray trQM31 claims) pt col =
      ok (trQM31 (claims.val[pt.val * 28 + col.val]'(by rw [claims.property]; scalar_tac))) := by
  have hc_pa := pa_selected_cols_v1
  have hc_x1 := x1_selected_cols_v1
  have hval : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul pt 28#usize) col).val = pt.val * 28 + col.val := by
    have hm := PackedBridge.usize_wrapping_mul_val pt 28#usize (by scalar_tac)
    rw [PackedBridge.usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have hpa := array_index_usize_eq claims (Std.Usize.wrapping_add (Std.Usize.wrapping_mul pt 28#usize) col) (by rw [hval]; scalar_tac)
  have hx1 := array_index_usize_eq (mapArray trQM31 claims) (Std.Usize.wrapping_add (Std.Usize.wrapping_mul pt 28#usize) col) (by rw [hval]; scalar_tac)
  constructor
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim
    simp only [hc_pa, lift, bind_tc_eq, hpa, bind_ok]
    congr 1; simp only [hval]
  · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim
    simp only [hc_x1, lift, bind_tc_eq, hx1, bind_ok]
    congr 1; simp only [mapArray_val, List.getElem_map, hval]

private theorem pa_composition_loop0_eq_x1
    (semantic : Array ProverAspis.aspis_core.field.QM31 24#usize)
    (hsem : ∀ j : Fin 24, PVQM31.CanonQM31 (semantic.val[j.val]'(by rw [semantic.property]; exact j.isLt)))
    (p : ProverAspis.aspis_core.field.PreparedQm31Multiplier)
    (hmul : ∀ y, PVQM31.CanonQM31 y → ∃ z,
      ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul p y = ok z ∧
      AspisX1.aspis_core.field.PreparedQm31Multiplier.mul (trPreparedMul p) (trQM31 y) = ok (trQM31 z) ∧
      PVQM31.CanonQM31 z) :
    ∀ (k : Nat) (idx : Usize) (hk : idx.val = k) (hle : k ≤ 24)
      (comp : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 comp →
      ∃ out : ProverAspis.aspis_core.field.QM31,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0 semantic p comp idx = ok out ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
          (mapArray trQM31 semantic) (trPreparedMul p) (trQM31 comp) idx = ok (trQM31 out) ∧
        PVQM31.CanonQM31 out := by
  intro k; induction k with
  | zero =>
    intro idx hk _ comp ccomp
    refine ⟨comp, ?_, ?_, ccomp⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body,
        show ¬(idx > 0#usize) from by intro h; scalar_tac]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body,
        show ¬(idx > 0#usize) from by intro h; scalar_tac]
  | succ k ih =>
    intro idx hk hle comp ccomp
    have hgt : idx > 0#usize := by scalar_tac
    have hi1_val : (Std.Usize.wrapping_sub idx 1#usize).val = k := by
      rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, hk, show (1#usize).val = 1 from rfl]
      have hsz : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize := by
        rw [UScalar.size]; exact PlatformWord.two_pow_32_le_two_pow_usize_numBits
      have : k + 1 + (UScalar.size UScalarTy.Usize - 1) = k + UScalar.size UScalarTy.Usize := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨q, hq_pa, hq_x1, cq⟩ := hmul comp ccomp
    let q1 := semantic.val[k]'(by rw [semantic.property]; scalar_tac)
    obtain ⟨c1, hc1_pa, cc1, _⟩ := pa_qm31_add_refines q q1 cq (hsem ⟨k, by omega⟩)
    have hc1_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q) (trQM31 q1) = ok (trQM31 c1) := by
      rw [pa_qm31_add_eq_x1, hc1_pa, mapRes_ok]
    obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_sub idx 1#usize) hi1_val (by omega) c1 cc1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
      rw [loop.eq_1]
      have hi_pa := array_index_usize_eq semantic (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; scalar_tac)
      have hi_pa' : Array.index_usize semantic (Std.Usize.wrapping_sub idx 1#usize) = ok q1 := by
        rw [hi_pa]; congr 1; simp only [q1, hi1_val]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body
          semantic p comp idx = ok (.cont (c1, Std.Usize.wrapping_sub idx 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body
        simp only [hgt, ↓reduceIte, lift, bind_tc_eq, hq_pa, hi_pa', hc1_pa, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0
      rw [loop.eq_1]
      have hi_x1 := array_index_usize_eq (mapArray trQM31 semantic) (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; scalar_tac)
      have hi_x1' : Array.index_usize (mapArray trQM31 semantic) (Std.Usize.wrapping_sub idx 1#usize) = ok (trQM31 q1) := by
        rw [hi_x1]; congr 1; simp only [mapArray_val, List.getElem_map, q1, hi1_val]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body
          (mapArray trQM31 semantic) (trPreparedMul p) (trQM31 comp) idx =
          ok (.cont (trQM31 c1, Std.Usize.wrapping_sub idx 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0.body
        simp only [hgt, ↓reduceIte, lift, bind_tc_eq, hq_x1, hi_x1', hc1_x1, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_composition_loop1_eq_x1
    (poseidon : Array ProverAspis.aspis_core.field.QM31 4#usize)
    (hpos : ∀ j : Fin 4, PVQM31.CanonQM31 (poseidon.val[j.val]'(by rw [poseidon.property]; exact j.isLt)))
    (p : ProverAspis.aspis_core.field.PreparedQm31Multiplier)
    (hmul : ∀ y, PVQM31.CanonQM31 y → ∃ z,
      ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul p y = ok z ∧
      AspisX1.aspis_core.field.PreparedQm31Multiplier.mul (trPreparedMul p) (trQM31 y) = ok (trQM31 z) ∧
      PVQM31.CanonQM31 z) :
    ∀ (k : Nat) (idx : Usize) (hk : idx.val = k) (hle : k ≤ 4)
      (comp : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 comp →
      ∃ out : ProverAspis.aspis_core.field.QM31,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1 poseidon p comp idx = ok out ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
          (mapArray trQM31 poseidon) (trPreparedMul p) (trQM31 comp) idx = ok (trQM31 out) ∧
        PVQM31.CanonQM31 out := by
  intro k; induction k with
  | zero =>
    intro idx hk _ comp ccomp
    refine ⟨comp, ?_, ?_, ccomp⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body,
        show ¬(idx > 0#usize) from by intro h; scalar_tac]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body,
        show ¬(idx > 0#usize) from by intro h; scalar_tac]
  | succ k ih =>
    intro idx hk hle comp ccomp
    have hgt : idx > 0#usize := by scalar_tac
    have hi1_val : (Std.Usize.wrapping_sub idx 1#usize).val = k := by
      rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, hk, show (1#usize).val = 1 from rfl]
      have hsz : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize := by
        rw [UScalar.size]; exact PlatformWord.two_pow_32_le_two_pow_usize_numBits
      have : k + 1 + (UScalar.size UScalarTy.Usize - 1) = k + UScalar.size UScalarTy.Usize := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨q, hq_pa, hq_x1, cq⟩ := hmul comp ccomp
    let q1 := poseidon.val[k]'(by rw [poseidon.property]; scalar_tac)
    obtain ⟨c1, hc1_pa, cc1, _⟩ := pa_qm31_add_refines q q1 cq (hpos ⟨k, by omega⟩)
    have hc1_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q) (trQM31 q1) = ok (trQM31 c1) := by
      rw [pa_qm31_add_eq_x1, hc1_pa, mapRes_ok]
    obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_sub idx 1#usize) hi1_val (by omega) c1 cc1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
      rw [loop.eq_1]
      have hi_pa := array_index_usize_eq poseidon (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; scalar_tac)
      have hi_pa' : Array.index_usize poseidon (Std.Usize.wrapping_sub idx 1#usize) = ok q1 := by
        rw [hi_pa]; congr 1; simp only [q1, hi1_val]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body
          poseidon p comp idx = ok (.cont (c1, Std.Usize.wrapping_sub idx 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body
        simp only [hgt, ↓reduceIte, lift, bind_tc_eq, hq_pa, hi_pa', hc1_pa, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1
      rw [loop.eq_1]
      have hi_x1 := array_index_usize_eq (mapArray trQM31 poseidon) (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; scalar_tac)
      have hi_x1' : Array.index_usize (mapArray trQM31 poseidon) (Std.Usize.wrapping_sub idx 1#usize) = ok (trQM31 q1) := by
        rw [hi_x1]; congr 1; simp only [mapArray_val, List.getElem_map, q1, hi1_val]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body
          (mapArray trQM31 poseidon) (trPreparedMul p) (trQM31 comp) idx =
          ok (.cont (trQM31 c1, Std.Usize.wrapping_sub idx 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1.body
        simp only [hgt, ↓reduceIte, lift, bind_tc_eq, hq_x1, hi_x1', hc1_x1, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

/-- `CanonPublicFee pub` extends `CanonPublic pub` with the pin3 fee bound `fee_amount < 2^30`
enforced by `r0.Public.public_bytes` before `terminal_qm31` is ever called. -/
def CanonPublicFee
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) : Prop :=
  CanonPublic pub ∧
    ∀ sp, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp →
      sp.fee_amount.val < 2 ^ 30

theorem canonPublicFee_of_x1_public_bytes
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (out : alloc.vec.Vec U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes (trPublic pub) =
      ok (.Ok out)) :
    CanonPublicFee pub := by
  refine ⟨canonPublic_of_x1_public_bytes pub out h, ?_⟩
  intro sp hsp
  cases pub with
  | Transfer p t =>
    have hsp_eq : sp.fee_amount = p.fee_amount := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp
      have := ok_inj_l hsp; rw [← this]
    rw [hsp_eq]
    exact (AspisRefine.Semantic.public_transfer_fee_from_success (trTransferPublic p) (trLatePublic t) out h).1
  | Withdrawal p t =>
    have hsp_eq : sp.fee_amount = p.fee_amount := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp
      have := ok_inj_l hsp; rw [← this]
    rw [hsp_eq]
    exact (AspisRefine.Semantic.public_withdrawal_fee_from_success (trWithdrawalPublic p) (trLatePublic t) out h).1

theorem canonPublicFee_of_pa_public_bytes
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (out : alloc.vec.Vec U8)
    (h : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub =
      ok (.Ok out)) :
    CanonPublicFee pub := by
  have hmap_id : ∀ v : alloc.vec.Vec U8, mapVec id v = v := by
    intro v; cases v with | mk s => cases s; simp [mapVec]
  have hx1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes (trPublic pub) =
      ok (.Ok out) := by
    have := (pa_public_bytes_lift pub (.Ok out) h).1
    simpa [HasTr.tr, mapCoreResult, hmap_id] using this
  exact canonPublicFee_of_x1_public_bytes pub out hx1

/-- **Complete `r0.Public.terminal_qm31` Cross-Emission Equivalence (`ProverAspis` ↔ `AspisX1`)**:
On every input in the verifier's domain (`CanonPublicFee pub`, canonical `claims`, canonical `alpha`,
canonical `ch`), `ProverAspis...terminal_qm31` and `AspisX1...terminal_qm31` return the exact
same `core.result.Result` (both `Ok` with the same canonical `QM31`, or both `Err .Public`). -/
theorem pa_terminal_qm31_eq_x1
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hpub : CanonPublicFee pub)
    (claims : Array (Array ProverAspis.aspis_core.field.QM31 29#usize) 3#usize)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (ch : ProverAspis.aspis_core.state_only_prefix.r0.Challenges)
    (hclaims : HasCanon.canon claims)
    (halpha : HasCanon.canon alpha)
    (hch : CanonChallenges ch) :
    (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
      mapRes (mapCoreRes trQM31 trPrefixR0Error)
        (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
          pub claims alpha ch)) ∧
    (∀ out,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        pub claims alpha ch = ok (.Ok out) →
      PVQM31.CanonQM31 out) := by
  -- 1. Extract canonicality of `claims`, `alpha`, `ch`
  have hc_el : ∀ (r : Fin 3) (c : Fin 29),
      PVQM31.CanonQM31 ((claims.val[r.val]'(by rw [claims.property]; exact r.isLt)).val[c.val]'(by
        rw [(claims.val[r.val]'(by rw [claims.property]; exact r.isLt)).property]; exact c.isLt)) := by
    intro r c
    exact hclaims _ (List.getElem_mem _) _ (List.getElem_mem _)
  have ha_el : ∀ j : Fin 10, PVQM31.CanonQM31 (alpha.val[j.val]'(by rw [alpha.property]; exact j.isLt)) :=
    fun j => halpha _ (List.getElem_mem _)
  have hzc_el : ∀ j : Fin 10, PVQM31.CanonQM31 (ch.zc.val[j.val]'(by rw [ch.zc.property]; exact j.isLt)) :=
    fun j => hch.2.2.2.1 _ (List.getElem_mem _)
  -- 2. Evaluate `selected` (84-element `from_fn`) identically in PA and X1
  let sel_fn : Fin 84 → ProverAspis.aspis_core.field.QM31 := fun i =>
    (claims.val[i.val / 28]'(by rw [claims.property]; change i.val / 28 < 3; omega)).val[i.val % 28]'(by
      rw [(claims.val[i.val / 28]'(by rw [claims.property]; change i.val / 28 < 3; omega)).property]
      change i.val % 28 < 29; omega)
  have hsel_call : ∀ i : Fin 84,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        claims (UScalar.ofNatCore i.val (by scalar_tac)) = ok (sel_fn i, claims) ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (mapArray (mapArray trQM31) claims) (UScalar.ofNatCore i.val (by scalar_tac)) =
        ok (trQM31 (sel_fn i), mapArray (mapArray trQM31) claims) := by
    intro i
    have hdiv_lt : i.val / 28 < 3 := by omega
    have hrem_lt : i.val % 28 < 28 := by omega
    let ud : Usize := UScalar.ofNatCore (i.val / 28) (by scalar_tac)
    let ur : Usize := UScalar.ofNatCore (i.val % 28) (by scalar_tac)
    have hdiv : (UScalar.ofNatCore i.val (by scalar_tac) : Usize) / 28#usize = ok ud := by
      obtain ⟨r, hr, hrv⟩ := UScalar.div_spec (x := UScalar.ofNatCore i.val (by scalar_tac)) (y := 28#usize) (by show (28#usize).val ≠ 0; simp)
      have : r = ud := UScalar.eq_of_val_eq (by simpa [ud] using hrv)
      rw [← this]; exact hr
    have hrem : (UScalar.ofNatCore i.val (by scalar_tac) : Usize) % 28#usize = ok ur := by
      obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.rem_spec (x := UScalar.ofNatCore i.val (by scalar_tac)) (y := 28#usize) (by show (28#usize).val ≠ 0; simp))
      have : r = ur := UScalar.eq_of_val_eq (by simpa [ur] using hrv)
      rw [← this]; exact hr
    have hud_lt : ud.val < (3#usize).val := by simp only [ud, UScalar.ofNatCore_val_eq, show (3#usize).val = 3 from rfl]; exact hdiv_lt
    have hur_lt : ur.val < (29#usize).val := by simp only [ur, UScalar.ofNatCore_val_eq, show (29#usize).val = 29 from rfl]; omega
    constructor
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      rw [hdiv, bind_ok, hrem, bind_ok, array_index_usize_eq claims ud hud_lt, bind_ok,
        array_index_usize_eq _ ur hur_lt, bind_ok]
      rfl
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      rw [hdiv, bind_ok, hrem, bind_ok, array_index_usize_eq (mapArray (mapArray trQM31) claims) ud hud_lt, bind_ok,
        array_index_usize_eq _ ur hur_lt, bind_ok]
      simp only [mapArray_val, List.getElem_map]; rfl
  obtain ⟨selected, hsel_pa, esel_pa⟩ := pa_from_fn_eval 84#usize
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claims sel_fn (fun i => (hsel_call i).1)
  obtain ⟨selected_x1, hsel_x1, esel_x1⟩ := pa_from_fn_eval 84#usize
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (mapArray (mapArray trQM31) claims) (fun i => trQM31 (sel_fn i)) (fun i => (hsel_call i).2)
  have hsel_eq : selected_x1 = mapArray trQM31 selected := by
    apply array_ext_v; intro j; rw [esel_x1 j]; simp only [mapArray_val, List.getElem_map, esel_pa j]
  rw [hsel_eq] at hsel_x1
  have csel : ∀ j : Fin 84, PVQM31.CanonQM31 (selected.val[j.val]'(by rw [selected.property]; exact j.isLt)) := fun j => by
    rw [esel_pa j]; exact hc_el ⟨j.val / 28, by omega⟩ ⟨j.val % 28, by omega⟩
  -- 3. `sp := r0.Public.semantic pub` (total & identical)
  obtain ⟨sp, hsp_pa, hsp_x1⟩ := pa_public_semantic_eq_x1 pub
  have csp : CanonSemanticPublic sp := hpub.1 sp hsp_pa
  have hfee : sp.fee_amount.val < 2 ^ 30 := hpub.2 sp hsp_pa
  -- 4. Evaluate `invalid_withdrawal_amount` & `validate_transition`
  have hiwa_ex : ∃ b : Bool, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount sp.withdrawal_amount = ok b := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount
    cases sp.withdrawal_amount with
    | none => exact ⟨false, rfl⟩
    | some amt =>
      dsimp only; split_ifs
      · exact ⟨true, rfl⟩
      · simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨inv_b, hinv_pa⟩ := hiwa_ex
  have hinv_x1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount (trSemanticPublic sp).withdrawal_amount = ok inv_b := by
    change AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.invalid_withdrawal_amount sp.withdrawal_amount = ok inv_b
    rw [pa_invalid_withdrawal_amount_eq_x1]; exact hinv_pa
  -- Unfold `terminal_qm31`, `terminal_parts`, `composition_parts`
  have hterm_start_pa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub claims alpha ch = (do
        let r ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
          sp selected alpha ch.lambda ch.chi ch.theta ch.zc ch.mu
        let r1 ← core.result.Result.map
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31 r ()
        core.result.Result.map_err
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error r1 ()) := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
    simp only [hsel_pa, hsp_pa, bind_ok]
  have hterm_start_x1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) = (do
        let r ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
          (trSemanticPublic sp) (mapArray trQM31 selected) (mapArray trQM31 alpha)
          (trQM31 ch.lambda) (trQM31 ch.chi) (trQM31 ch.theta) (mapArray trQM31 ch.zc) (trQM31 ch.mu)
        let r1 ← core.result.Result.map
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31 r ()
        core.result.Result.map_err
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error r1 ()) := by
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
    simp only [hsel_x1, hsp_x1, trChallenges, bind_ok]
  cases inv_b with
  | true =>
    rw [hterm_start_pa, hterm_start_x1]
    have htp_pa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
        sp selected alpha ch.lambda ch.chi ch.theta ch.zc ch.mu = ok (.Err .InvalidPublicAmount) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts
      simp [hinv_pa, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
    have htp_x1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
        (trSemanticPublic sp) (mapArray trQM31 selected) (mapArray trQM31 alpha)
        (trQM31 ch.lambda) (trQM31 ch.chi) (trQM31 ch.theta) (mapArray trQM31 ch.zc) (trQM31 ch.mu) =
        ok (.Err .InvalidPublicAmount) := by
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts
      simp [hinv_x1, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
    rw [htp_pa, htp_x1]
    constructor
    · simp [core.result.Result.map, core.result.Result.map_err,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once,
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once,
        mapRes_ok, mapCoreRes, trPrefixR0Error]
    · intro out hout
      simp [core.result.Result.map, core.result.Result.map_err,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once] at hout
  | false =>
    -- 5. Compute the Ok-branch continuation values once, then handle `validate_transition` polymorphically via `mapRes_bind_left` + `mapRes_bind` (zero `vis`/`div` case splits!).
    let fa0 : Fin 16 → ProverAspis.aspis_core.field.QM31 := fun j => selected.val[j.val]'(by rw [selected.property]; scalar_tac)
    let fa1 : Fin 16 → ProverAspis.aspis_core.field.QM31 := fun j => selected.val[28 + j.val]'(by rw [selected.property]; scalar_tac)
    let fa2 : Fin 16 → ProverAspis.aspis_core.field.QM31 := fun j => selected.val[56 + j.val]'(by rw [selected.property]; scalar_tac)
    let fmk : Fin 10 → ProverAspis.aspis_core.field.QM31 := fun j => selected.val[16 + j.val]'(by rw [selected.property]; scalar_tac)
    obtain ⟨a0, ha0_pa, ea0⟩ := pa_from_fn_eval 16#usize
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      selected fa0 (fun j => by
        dsimp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have := (pa_selected_claim_eq_x1 selected 0#usize (UScalar.ofNatCore j.val (by scalar_tac)) (by scalar_tac) (by scalar_tac)).1
        simp only [this, bind_ok]; congr 1; congr 1; simp [fa0])
    obtain ⟨a0_x1, ha0_x1, ea0_x1⟩ := pa_from_fn_eval 16#usize
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (mapArray trQM31 selected) (fun j => trQM31 (fa0 j)) (fun j => by
        dsimp only [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have := (pa_selected_claim_eq_x1 selected 0#usize (UScalar.ofNatCore j.val (by scalar_tac)) (by scalar_tac) (by scalar_tac)).2
        simp only [this, bind_ok]; congr 1; congr 1; congr 1; simp [fa0])
    obtain ⟨a1, ha1_pa, ea1⟩ := pa_from_fn_eval 16#usize
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      selected fa1 (fun j => by
        dsimp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have := (pa_selected_claim_eq_x1 selected 1#usize (UScalar.ofNatCore j.val (by scalar_tac)) (by scalar_tac) (by scalar_tac)).1
        simp [this, fa1])
    obtain ⟨a1_x1, ha1_x1, ea1_x1⟩ := pa_from_fn_eval 16#usize
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (mapArray trQM31 selected) (fun j => trQM31 (fa1 j)) (fun j => by
        dsimp only [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have := (pa_selected_claim_eq_x1 selected 1#usize (UScalar.ofNatCore j.val (by scalar_tac)) (by scalar_tac) (by scalar_tac)).2
        simp [this, fa1])
    obtain ⟨a2, ha2_pa, ea2⟩ := pa_from_fn_eval 16#usize
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      selected fa2 (fun j => by
        dsimp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have := (pa_selected_claim_eq_x1 selected 2#usize (UScalar.ofNatCore j.val (by scalar_tac)) (by scalar_tac) (by scalar_tac)).1
        simp [this, fa2])
    obtain ⟨a2_x1, ha2_x1, ea2_x1⟩ := pa_from_fn_eval 16#usize
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (mapArray trQM31 selected) (fun j => trQM31 (fa2 j)) (fun j => by
        dsimp only [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have := (pa_selected_claim_eq_x1 selected 2#usize (UScalar.ofNatCore j.val (by scalar_tac)) (by scalar_tac) (by scalar_tac)).2
        simp [this, fa2])
    have hc1_16_pa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 = 16#usize := by
      simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1]
    have hc1_16_x1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1 = 16#usize := by
      simp [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1]
    obtain ⟨mk, hmk_pa, emk⟩ := pa_from_fn_eval 10#usize
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      selected fmk (fun j => by
        dsimp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have hj10 : j.val < 10 := j.isLt
        have h16j : (Std.Usize.wrapping_add 16#usize (UScalar.ofNatCore j.val (by scalar_tac))).val = 16 + j.val := by
          rw [PackedBridge.usize_wrapping_add_val _ _ (by scalar_tac)]; simp
        have hsc := (pa_selected_claim_eq_x1 selected 0#usize (Std.Usize.wrapping_add 16#usize (UScalar.ofNatCore j.val (by scalar_tac)))
          (by scalar_tac) (by rw [h16j]; omega)).1
        simp only [hc1_16_pa, lift, bind_tc_eq, hsc, bind_ok]
        congr 1; congr 1; simp [fmk, h16j])
    obtain ⟨mk_x1, hmk_x1, emk_x1⟩ := pa_from_fn_eval 10#usize
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (mapArray trQM31 selected) (fun j => trQM31 (fmk j)) (fun j => by
        dsimp only [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31]
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have hj10 : j.val < 10 := j.isLt
        have h16j : (Std.Usize.wrapping_add 16#usize (UScalar.ofNatCore j.val (by scalar_tac))).val = 16 + j.val := by
          rw [PackedBridge.usize_wrapping_add_val _ _ (by scalar_tac)]; simp
        have hsc := (pa_selected_claim_eq_x1 selected 0#usize (Std.Usize.wrapping_add 16#usize (UScalar.ofNatCore j.val (by scalar_tac)))
          (by scalar_tac) (by rw [h16j]; omega)).2
        simp only [hc1_16_x1, lift, bind_tc_eq, hsc, bind_ok]
        congr 1; congr 1; congr 1; simp [fmk, h16j])
    have ha0_eq : a0_x1 = mapArray trQM31 a0 := by apply array_ext_v; intro j; rw [ea0_x1 j]; simp [mapArray_val, ea0 j]
    have ha1_eq : a1_x1 = mapArray trQM31 a1 := by apply array_ext_v; intro j; rw [ea1_x1 j]; simp [mapArray_val, ea1 j]
    have ha2_eq : a2_x1 = mapArray trQM31 a2 := by apply array_ext_v; intro j; rw [ea2_x1 j]; simp [mapArray_val, ea2 j]
    have hmk_eq : mk_x1 = mapArray trQM31 mk := by apply array_ext_v; intro j; rw [emk_x1 j]; simp [mapArray_val, emk j]
    rw [ha0_eq] at ha0_x1; rw [ha1_eq] at ha1_x1; rw [ha2_eq] at ha2_x1; rw [hmk_eq] at hmk_x1
    let ops : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings :=
      { z := a0, succ_z := a1, xor12_z := a2 }
    have hops : CanonOpenings ops := ⟨fun j => by rw [ea0 j]; exact csel ⟨j.val, by omega⟩,
      fun j => by rw [ea1 j]; exact csel ⟨28 + j.val, by omega⟩,
      fun j => by rw [ea2 j]; exact csel ⟨56 + j.val, by omega⟩⟩
    obtain ⟨sels, hsels_pa, hsels_x1, csels⟩ := pa_selectors_boxed_at_point_eq_x1 alpha ha_el
    obtain ⟨sops, hsops_pa, hsops_x1, csops_b, csops_l⟩ := pa_poseidon_selectors_eq_x1 sels csels
    obtain ⟨pos, hpos_pa, hpos_x1, cpos⟩ := pa_poseidon_oracle_eq_x1 ops sops hops csops_b csops_l
    obtain ⟨sem, hsem_pa, hsem_x1, csem⟩ :=
      PackedBridge.pa_semantic_packed_eq_x1 sp ops sels csp hfee hops csels
    have hh1_idx_pa := pa_selected_h1_col
    have hh1_idx_x1 := x1_selected_h1_col
    have hg_idx_pa := pa_selected_g_col
    have hg_idx_x1 := x1_selected_g_col
    let h1_z := selected.val[26]'(by rw [selected.property]; scalar_tac)
    let g_z := selected.val[27]'(by rw [selected.property]; scalar_tac)
    have hh1_sel_pa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim selected 0#usize 26#usize = ok h1_z :=
      (pa_selected_claim_eq_x1 selected 0#usize 26#usize (by scalar_tac) (by scalar_tac)).1
    have hh1_sel_x1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim (mapArray trQM31 selected) 0#usize 26#usize = ok (trQM31 h1_z) :=
      (pa_selected_claim_eq_x1 selected 0#usize 26#usize (by scalar_tac) (by scalar_tac)).2
    have hg_sel_pa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim selected 0#usize 27#usize = ok g_z :=
      (pa_selected_claim_eq_x1 selected 0#usize 27#usize (by scalar_tac) (by scalar_tac)).1
    have hg_sel_x1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim (mapArray trQM31 selected) 0#usize 27#usize = ok (trQM31 g_z) :=
      (pa_selected_claim_eq_x1 selected 0#usize 27#usize (by scalar_tac) (by scalar_tac)).2
    have hcv_ex : ∃ cv,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant sp.variant = ok cv ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant (trSemanticPublic sp).variant =
          ok (trCopyVariant cv) := by
      cases hvar : sp.variant
      · exact ⟨.PrivateTransfer, by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant, hvar], by
          simp [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant,
            trSemanticPublic, trCompiledVariant, trCopyVariant, hvar]⟩
      · exact ⟨.Withdrawal, by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant, hvar], by
          simp [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant,
            trSemanticPublic, trCompiledVariant, trCopyVariant, hvar]⟩
    obtain ⟨cv, hcv_pa, hcv_x1⟩ := hcv_ex
    obtain ⟨copy, hcopy_pa, hcopy_x1, ccopy_r, ccopy_a⟩ :=
      CopyBridge.pa_evaluate_with_selectors_eq_x1 hco htz a0 h1_z sels ch.lambda ch.chi
        sp.transition.live_snapshot.next_pair_index cv hops.1 (csel ⟨26, by omega⟩) csels hch.1 hch.2.1
    obtain ⟨pth, hpth_pa, hpth_x1, hpth_mul⟩ := pa_prepared_qm31_mul_eq_x1_tr ch.theta hch.2.2.1
    obtain ⟨comp0, hcomp0_pa, hcomp0_x1, ccomp0⟩ :=
      pa_composition_loop0_eq_x1 sem csem pth hpth_mul 24 24#usize rfl (le_refl _) copy.residual ccopy_r
    obtain ⟨comp1, hcomp1_pa, hcomp1_x1, ccomp1⟩ :=
      pa_composition_loop1_eq_x1 pos cpos pth hpth_mul 4 4#usize rfl (le_refl _) comp0 ccomp0
    have hlen24_pa : Slice.len (Array.to_slice sem) = 24#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, sem.property]
    have hlen24_x1 : Slice.len (Array.to_slice (mapArray trQM31 sem)) = 24#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, (mapArray trQM31 sem).property]
    have hlen4_pa : Slice.len (Array.to_slice pos) = 4#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, pos.property]
    have hlen4_x1 : Slice.len (Array.to_slice (mapArray trQM31 pos)) = 4#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, (mapArray trQM31 pos).property]
    obtain ⟨eqv, heqv_pa, heqv_x1, ceqv⟩ := pa_equality_value_eq_x1 ch.zc alpha hzc_el ha_el
    obtain ⟨q1, hq1_pa, hq1_x1, cq1⟩ := pa_qm31_mul_eq_x1 eqv comp1 ceqv ccomp1
    obtain ⟨q2, hq2_pa, hq2_x1, cq2⟩ := pa_qm31_mul_eq_x1 ch.mu h1_z hch.2.2.2.2.1 (csel ⟨26, by omega⟩)
    obtain ⟨q3, hq3_pa, cq3, _⟩ := pa_qm31_add_refines q1 q2 cq1 cq2
    obtain ⟨q4, hq4_pa, hq4_x1, cq4⟩ := pa_qm31_mul_eq_x1 ch.mu ch.mu hch.2.2.2.2.1 hch.2.2.2.2.1
    obtain ⟨q5, hq5_pa, cq5, _⟩ := pa_qm31_sub_refines ProverAspis.aspis_core.field.QM31.ONE copy.active PackedBridge.canon_qm31_one ccopy_a
    obtain ⟨q6, hq6_pa, hq6_x1, cq6⟩ := pa_qm31_mul_eq_x1 q5 h1_z cq5 (csel ⟨26, by omega⟩)
    obtain ⟨q7, hq7_pa, hq7_x1, cq7⟩ := pa_qm31_mul_eq_x1 q4 q6 cq4 cq6
    obtain ⟨orig, horig_pa, corig, _⟩ := pa_qm31_add_refines q3 q7 cq3 cq7
    have hq3_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q1) (trQM31 q2) = ok (trQM31 q3) := by
      rw [pa_qm31_add_eq_x1, hq3_pa, mapRes_ok]
    have hq5_x1 : AspisX1.aspis_core.field.QM31.sub AspisX1.aspis_core.field.QM31.ONE (trQM31 copy.active) = ok (trQM31 q5) := by
      rw [← trQM31_one_l, pa_qm31_sub_eq_x1, hq5_pa, mapRes_ok]
    have horig_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q3) (trQM31 q7) = ok (trQM31 orig) := by
      rw [pa_qm31_add_eq_x1, horig_pa, mapRes_ok]
    have hidx_eq : (trSemanticPublic sp).transition.live_snapshot.next_pair_index =
        sp.transition.live_snapshot.next_pair_index := rfl
    have hfee_not_ge : ¬ (sp.fee_amount >= 1073741824#u32) := by
      intro hge; have : sp.fee_amount.val ≥ 1073741824 := hge; omega
    have hpa_vt_red :
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
          pub claims alpha ch =
        (do
          let rfee ← ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee sp.fee_amount sp.fee_payout_token_account
          match rfee with
          | .Err _ => ok (.Err ProverAspis.aspis_core.state_only_prefix.r0.Error.Public)
          | .Ok _ => do
            let vres ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition sp
            match vres with
            | .Ok _ => ok (.Ok orig)
            | .Err _ => ok (.Err ProverAspis.aspis_core.state_only_prefix.r0.Error.Public)) := by
      rw [hterm_start_pa]
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts
      simp only [hinv_pa, Bool.false_eq_true, ↓reduceIte, pa_value_limit_val.1, hfee_not_ge, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc]
      congr 1; funext rfee
      cases rfee with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from,
          core.result.Result.map, core.result.Result.map_err,
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once]
      | Ok _ =>
        simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
        congr 1; funext vres
        cases vres with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from,
            core.result.Result.map, core.result.Result.map_err,
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once]
        | Ok _ =>
          dsimp only [ops] at hpos_pa hsem_pa
          simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq,
            ha0_pa, ha1_pa, ha2_pa, hmk_pa, hsels_pa, hsops_pa, hpos_pa, hsem_pa,
            hh1_idx_pa, hh1_sel_pa, hcv_pa, hcopy_pa, hpth_pa, hlen24_pa, hcomp0_pa,
            hlen4_pa, hcomp1_pa, hg_idx_pa, hg_sel_pa, heqv_pa, hq4_pa, bind_ok]
          change (do
            let r ← (do
              let q1 ← eqv.mul comp1
              let q2 ← ch.mu.mul h1_z
              let q3 ← q1.add q2
              let q5 ← ProverAspis.aspis_core.field.QM31.ONE.sub copy.active
              let q6 ← q5.mul h1_z
              let q7 ← q4.mul q6
              let original ← q3.add q7
              ok (core.result.Result.Ok (original, a0, mk, g_z)))
            let r1 ← core.result.Result.map
              ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31 r ()
            core.result.Result.map_err
              ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error r1 ()) =
            ok (.Ok orig)
          have hcl1_pa :
              ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once
                () (orig, a0, mk, g_z) = ok orig := rfl
          simp only [hq1_pa, hq2_pa, hq3_pa, hq5_pa, hq6_pa, hq7_pa, horig_pa,
            core.result.Result.map, core.result.Result.map_err,
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31,
            hcl1_pa, bind_tc_eq, bind_ok]
    have hx1_vt_red :
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
          (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
        (do
          let rfee ← AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee sp.fee_amount sp.fee_payout_token_account
          match rfee with
          | .Err _ => ok (.Err AspisX1.aspis_core.state_only_prefix.r0.Error.Public)
          | .Ok _ => do
            let vres ← AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.validate_transition (trSemanticPublic sp)
            match vres with
            | .Ok _ => ok (.Ok (trQM31 orig))
            | .Err _ => ok (.Err AspisX1.aspis_core.state_only_prefix.r0.Error.Public)) := by
      rw [hterm_start_x1]
      unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts
      have hfee_tr : (trSemanticPublic sp).fee_amount = sp.fee_amount := rfl
      have hpay_tr : (trSemanticPublic sp).fee_payout_token_account = sp.fee_payout_token_account := rfl
      simp only [hinv_x1, Bool.false_eq_true, ↓reduceIte, pa_value_limit_val.2, hfee_tr, hpay_tr, hfee_not_ge, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc]
      congr 1; funext rfee
      cases rfee with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from,
          core.result.Result.map, core.result.Result.map_err,
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
          AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once]
      | Ok _ =>
        simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
        congr 1; funext vres
        cases vres with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from,
            core.result.Result.map, core.result.Result.map_err,
            AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
            AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once]
        | Ok _ =>
          dsimp only [ops, trOpenings] at hpos_x1 hsem_x1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_eq,
            ha0_x1, ha1_x1, ha2_x1, hmk_x1, hsels_x1, hsops_x1, hpos_x1, hsem_x1,
            hh1_idx_x1, hh1_sel_x1, hcv_x1, hidx_eq, hcopy_x1, trCopyResult,
            hpth_x1, hlen24_x1, hcomp0_x1, hlen4_x1, hcomp1_x1, hg_idx_x1, hg_sel_x1,
            heqv_x1, hq4_x1, bind_ok]
          change (do
            let r ← (do
              let q1 ← (trQM31 eqv).mul (trQM31 comp1)
              let q2 ← (trQM31 ch.mu).mul (trQM31 h1_z)
              let q3 ← q1.add q2
              let q5 ← AspisX1.aspis_core.field.QM31.ONE.sub (trQM31 copy.active)
              let q6 ← q5.mul (trQM31 h1_z)
              let q7 ← (trQM31 q4).mul q6
              let original ← q3.add q7
              ok (core.result.Result.Ok (original, mapArray trQM31 a0, mapArray trQM31 mk, trQM31 g_z)))
            let r1 ← core.result.Result.map
              AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31 r ()
            core.result.Result.map_err
              AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error r1 ()) =
            ok (.Ok (trQM31 orig))
          have hcl1_x1 :
              AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once
                () (trQM31 orig, mapArray trQM31 a0, mapArray trQM31 mk, trQM31 g_z) = ok (trQM31 orig) := rfl
          simp only [hq1_x1, hq2_x1, hq3_x1, hq5_x1, hq6_x1, hq7_x1, horig_x1,
            core.result.Result.map, core.result.Result.map_err,
            AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31,
            hcl1_x1, bind_tc_eq, bind_ok]
    rw [hpa_vt_red, hx1_vt_red]
    constructor
    · rw [pa_validate_fee_eq_x1, mapRes_bind_left, mapRes_bind]
      congr 1; funext rfee
      cases rfee with
      | Err _ => simp [mapCoreRes, mapRes_ok, trPrefixR0Error]
      | Ok _ =>
        dsimp only [mapCoreRes, id]
        rw [pa_validate_transition_eq_x1, mapRes_bind_left, mapRes_bind]
        congr 1; funext vres
        cases vres <;> simp [mapCoreRes, mapRes_ok, trPrefixR0Error]
    · intro out hout
      obtain ⟨rfee, _, hrfee⟩ := ok_of_bind_ok_l hout
      cases rfee with
      | Err _ => have := ok_inj_l hrfee; cases this
      | Ok _ =>
        obtain ⟨vres, _, hres⟩ := ok_of_bind_ok_l hrfee
        cases vres with
        | Err _ => have := ok_inj_l hres; cases this
        | Ok _ => have heq : orig = out := by have := ok_inj_l hres; injection this
                  exact heq ▸ corig

/-- **Forward `hTerminal` (PA → X1) — DISCHARGED**: on any `CanonPublicFee pub` (guaranteed by
`public_bytes`) and canonical `(claims, alpha, ch)`, PA returning `Ok out` implies X1 returns
`Ok (trQM31 out)` and `out` is canonical. -/
theorem pa_terminal_qm31_ok_implies_x1
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hpub : CanonPublicFee pub)
    (claims : Array (Array ProverAspis.aspis_core.field.QM31 29#usize) 3#usize)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (ch : ProverAspis.aspis_core.state_only_prefix.r0.Challenges)
    (out : ProverAspis.aspis_core.field.QM31)
    (hclaims : HasCanon.canon claims)
    (halpha : HasCanon.canon alpha)
    (hch : CanonChallenges ch)
    (hpa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub claims alpha ch = ok (.Ok out)) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
      ok (.Ok (trQM31 out)) ∧
    PVQM31.CanonQM31 out := by
  obtain ⟨heq, hcan⟩ := pa_terminal_qm31_eq_x1 hco htz
    pub hpub claims alpha ch hclaims halpha hch
  rw [hpa, mapRes_ok] at heq
  exact ⟨heq, hcan out hpa⟩

/-- **Reverse `hTerminal` (X1 → PA) — DISCHARGED**: on any `CanonPublicFee pub` (guaranteed by
`public_bytes`) and canonical `(claims, alpha, ch)`, X1 returning `Ok out_x1` implies PA returns
`Ok (untrQM31 out_x1)` and `untrQM31 out_x1` is canonical. -/
theorem x1_terminal_qm31_ok_implies_pa
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hpub : CanonPublicFee pub)
    (claims : Array (Array ProverAspis.aspis_core.field.QM31 29#usize) 3#usize)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (ch : ProverAspis.aspis_core.state_only_prefix.r0.Challenges)
    (out_x1 : AspisX1.aspis_core.field.QM31)
    (hclaims : HasCanon.canon claims)
    (halpha : HasCanon.canon alpha)
    (hch : CanonChallenges ch)
    (hx1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
      ok (.Ok out_x1)) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub claims alpha ch = ok (.Ok (untrQM31 out_x1)) ∧
    PVQM31.CanonQM31 (untrQM31 out_x1) := by
  obtain ⟨heq, hcan⟩ := pa_terminal_qm31_eq_x1 hco htz
    pub hpub claims alpha ch hclaims halpha hch
  rw [hx1] at heq
  cases hpa : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub claims alpha ch with
  | vis e k => rw [hpa] at heq; simp [mapRes] at heq
  | div => rw [hpa] at heq; simp [mapRes] at heq
  | ret r =>
    rw [hpa, mapRes_ok] at heq
    have hr := ok_inj_l heq
    cases r with
    | Err e => simp [mapCoreRes] at hr
    | Ok out_pa =>
      simp [mapCoreRes] at hr
      subst hr
      rw [untrQM31_trQM31]
      exact ⟨rfl, hcan out_pa hpa⟩

end TerminalBridge

#print axioms TerminalBridge.pa_terminal_qm31_eq_x1
#print axioms TerminalBridge.pa_terminal_qm31_ok_implies_x1
#print axioms TerminalBridge.x1_terminal_qm31_ok_implies_pa

end CpVerif
