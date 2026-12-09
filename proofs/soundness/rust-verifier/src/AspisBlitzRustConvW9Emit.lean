import AspisStage2Entry
import BindPublicEndpoint
import AspisBlitzRustConvW6ModelUnpack

/-! Target 1a (W9): oracle-free converse for `r1_pool_adapter.emit_result`.
Every statement accepted by `validate_pool_v1_pair_forest_terminal_statement_v1`
succeeds in `r1_pool_adapter.emit_result`, under the already-adopted `sliceArrayNe`
library-contract row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW9
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
open aspis_statement.pool_v1.historical_anchor
open aspis_statement.atomic_statement
open AspisRefine.Relation (bind_ok_inv)

private theorem spec_result {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ out, m = .ok out ∧ p out := by
  cases m with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => simp at h

private theorem byte_slice_eq (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by intro x y; simp)
  obtain ⟨out, he, hp⟩ := spec_result hs
  rw [he]
  cases out <;> simp_all

private theorem byte_array_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = .ok (decide (a.val = b.val)) := by
  have hs := byte_slice_eq (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

private theorem byte_array_ne_self {N : Usize} (a : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq, bind_tc_eq]

private theorem field_slice_eq (a b : Slice aspis_core.field.M31) :
    core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_result hs
  rw [he]
  cases out <;> simp_all

private theorem field_array_eq {N : Usize} (a b : Array aspis_core.field.M31 N) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := field_slice_eq (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

private theorem field_array_ne_self {N : Usize} (a : Array aspis_core.field.M31 N) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a =
      .ok false := by
  simp [core.array.equality.PartialEqArray.ne, field_array_eq, bind_tc_eq]

private theorem frontier_slice_eq (a b : Slice (Array aspis_core.field.M31 8#usize)) :
    core.slice.cmp.PartialEqSlice.eq
      (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a b (by
      intro x y
      simp [Array.Insts.CoreCmpPartialEqArray, core.array.equality.PartialEqArray.ne,
        field_array_eq, Array.eq_iff, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_result hs
  rw [he]
  cases out <;> simp_all

private theorem frontier_eq_self (a : Array (Array aspis_core.field.M31 8#usize) 20#usize) :
    core.array.equality.PartialEqArray.eq
      (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a a =
      .ok true := by
  have hs := frontier_slice_eq (Array.to_slice a) (Array.to_slice a)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse, decide_true] using hs

private theorem afterstate_eq_self (a : PoolV1PairVerifiedAfterstateV1) :
    PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq a a =
      .ok true := by
  unfold PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq
  simp only [ite_true, field_array_eq, decide_true, bind_ok, frontier_eq_self]

private def stmtResult : PoolV1PairForestTerminalStatementV1 → PoolV1PairForestTerminalResultV1
  | .PrivateTransfer c p => {
      transition_kind := .PrivateTransfer, master_account := c.master_account,
      selected_lane_account := c.selected_lane_account, output_lane := c.output_lane,
      nullifier := p.nullifier, verified_afterstate := c.lane_transition.candidate_afterstate }
  | .Withdrawal c p => {
      transition_kind := .Withdrawal, master_account := c.master_account,
      selected_lane_account := c.selected_lane_account, output_lane := c.output_lane,
      nullifier := p.nullifier, verified_afterstate := c.lane_transition.candidate_afterstate }

private theorem late_encode_afterstate (t : PoolV1PairLatePublicStatementV1) (out out' : Slice U8)
    (h : encode_pool_v1_pair_late_public_statement_v1 t out = .ok (.Ok (), out')) :
    ∃ a, encode_pool_v1_pair_verified_afterstate_v1 t.candidate_afterstate = .ok (.Ok a) := by
  unfold encode_pool_v1_pair_late_public_statement_v1 at h
  trace_success h
  all_goals
    subst_vars
    cases ‹Option U64›
    · simp_all
    · simp only [Result.ok.injEq, Prod.mk.injEq] at *
      obtain ⟨h1, _⟩ : t.candidate_afterstate = _ ∧ _ := by assumption
      rw [h1]
      exact ⟨_, by assumption⟩

private theorem lane_encode_digest (nul : Array aspis_core.field.M31 8#usize) (lane : U8)
    (h : pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok lane)) :
    ∃ d, encode_digest_canonical nul = .ok d := by
  unfold pool_v1_pair_forest_output_lane_v1 first_canonical_byte at h
  trace_success h
  all_goals (cases henc : encode_digest_canonical nul with
    | ret a => exact ⟨a, rfl⟩
    | vis _ _ => simp [henc] at *
    | div => simp [henc] at *)

private theorem statement_facts_private
    (c : PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (h : validate_pool_v1_pair_forest_terminal_statement_v1 (.PrivateTransfer c p) = .ok (.Ok ())) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c.master_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c.selected_lane_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    pool_v1_pair_forest_output_lane_v1 p.nullifier = .ok (.Ok c.output_lane) ∧
    ∃ a, encode_pool_v1_pair_verified_afterstate_v1 c.lane_transition.candidate_afterstate = .ok (.Ok a) := by
  simp only [validate_pool_v1_pair_forest_terminal_statement_v1,
    PoolV1PairForestTerminalStatementV1.common,
    PoolV1PairForestTerminalStatementV1.nullifier,
    statement_public_common, bind_ok] at h
  trace_success h
  all_goals (
    subst_vars
    refine ⟨by simp_all, by simp_all, ?_, late_encode_afterstate _ _ _ (by assumption)⟩
    obtain ⟨lane, hln, hne⟩ : ∃ lane,
        pool_v1_pair_forest_output_lane_v1 p.nullifier = .ok (.Ok lane) ∧ ¬ (lane != c.output_lane) :=
      ⟨_, by assumption, by assumption⟩
    have heq : c.output_lane = lane := (by apply UScalar.val_eq_imp; simpa using hne : lane = c.output_lane).symm
    exact heq ▸ hln)

private theorem statement_facts_withdrawal
    (c : PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (h : validate_pool_v1_pair_forest_terminal_statement_v1 (.Withdrawal c p) = .ok (.Ok ())) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c.master_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c.selected_lane_account
      (Array.repeat 32#usize 0#u8) = .ok false ∧
    pool_v1_pair_forest_output_lane_v1 p.nullifier = .ok (.Ok c.output_lane) ∧
    ∃ a, encode_pool_v1_pair_verified_afterstate_v1 c.lane_transition.candidate_afterstate = .ok (.Ok a) := by
  simp only [validate_pool_v1_pair_forest_terminal_statement_v1,
    PoolV1PairForestTerminalStatementV1.common,
    PoolV1PairForestTerminalStatementV1.nullifier,
    statement_public_common, bind_ok] at h
  trace_success h
  all_goals (
    subst_vars
    refine ⟨by simp_all, by simp_all, ?_, late_encode_afterstate _ _ _ (by assumption)⟩
    obtain ⟨lane, hln, hne⟩ : ∃ lane,
        pool_v1_pair_forest_output_lane_v1 p.nullifier = .ok (.Ok lane) ∧ ¬ (lane != c.output_lane) :=
      ⟨_, by assumption, by assumption⟩
    have heq : c.output_lane = lane := (by apply UScalar.val_eq_imp; simpa using hne : lane = c.output_lane).symm
    exact heq ▸ hln)

private theorem list_length_setSlice_of_le {α : Type} (l s : List α) (i : Nat)
    (h : i + s.length ≤ l.length) : (l.setSlice! i s).length = l.length := by
  simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]; omega

private theorem list_setSlice_take4_zero {α : Type} (l s : List α)
    (hs : s.length = 4) (hl : 4 ≤ l.length) :
    (l.setSlice! 0 s).take 4 = s := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_setSlice!]; omega
  · intro j hj1 hj2
    have hj : j < 4 := by simp [List.length_take] at hj1; omega
    simp only [List.getElem_take]
    rw [List.getElem_setSlice!_middle _ _ _ _ (by omega)]
    simp

private theorem list_set_take4_ge {α : Type} (l : List α) (i : Nat) (v : α) (hi : 4 ≤ i) :
    (l.set i v).take 4 = l.take 4 := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]
  · intro j hj1 hj2
    have hj : j < 4 := by simp [List.length_take] at hj1; omega
    simp [List.getElem_take, List.getElem_set_ne (by omega : i ≠ j)]

private theorem list_setSlice_take4_ge {α : Type} (l s : List α) (i : Nat)
    (hi : 4 ≤ i) (hl : 4 ≤ l.length) :
    (l.setSlice! i s).take 4 = l.take 4 := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_setSlice!]
  · intro j hj1 hj2
    have hj : j < 4 := by simp [List.length_take] at hj1; omega
    simp only [List.getElem_take]
    exact List.getElem_setSlice!_prefix _ _ _ _ ⟨by omega, by omega⟩

private theorem encode_result_magic (r : PoolV1PairForestTerminalResultV1)
    (hv : validate_result r = .ok (.Ok ()))
    (a : Array U8 688#usize)
    (ha : encode_pool_v1_pair_verified_afterstate_v1 r.verified_afterstate = .ok (.Ok a))
    (d : Array U8 32#usize)
    (hd : encode_digest_canonical r.nullifier = .ok d) :
    ∃ out, encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok out) ∧
      out.val.take 4 = POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC.val := by
  have hmg : POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC.val.length = 4 := by
    have := POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC.property; scalar_tac
  have hm : r.master_account.val.length = 32 := by have := r.master_account.property; scalar_tac
  have hl : r.selected_lane_account.val.length = 32 := by have := r.selected_lane_account.property; scalar_tac
  have hn : d.val.length = 32 := by have := d.property; scalar_tac
  have hab : a.val.length = 688 := by have := a.property; scalar_tac
  have hs : WP.spec (encode_pool_v1_pair_forest_terminal_result_v1 r)
      (fun res => ∃ out, res = .Ok out ∧
        out.val.take 4 = POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC.val) := by
    unfold encode_pool_v1_pair_forest_terminal_result_v1
    rw [hv]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ha, hd,
      core.result.Result.map_err]
    unfold RESULT_MASTER_OFFSET RESULT_SELECTED_LANE_OFFSET RESULT_NULLIFIER_OFFSET RESULT_AFTERSTATE_OFFSET
    cases hk : r.transition_kind <;> (
      step*
      all_goals try (simp_all only [Slice.length, Array.length_to_slice]; scalar_tac)
      refine ⟨_, rfl, ?_⟩
      simp [-List.reduceReplicate, *, UScalar.ofNatCore_val_eq, Array.make_val,
        Array.set_val_eq, Slice.setSlice!_val, Array.from_val, Array.repeat_val, Array.to_slice,
        Data.ListN.ListN.from_to_inverse,
        list_setSlice_take4_ge, list_set_take4_ge, list_setSlice_take4_zero,
        list_length_setSlice_of_le, List.length_setSlice!, List.length_set, List.length_replicate,
        hmg, hm, hl, hn, hab])
  obtain ⟨res, he, out, rfl, hmagic⟩ := spec_result hs
  exact ⟨out, he, hmagic⟩

private theorem validate_result_of_facts (r : PoolV1PairForestTerminalResultV1)
    (hm : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.master_account
      (Array.repeat 32#usize 0#u8) = .ok false)
    (hl : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.selected_lane_account
      (Array.repeat 32#usize 0#u8) = .ok false)
    (hlane : pool_v1_pair_forest_output_lane_v1 r.nullifier = .ok (.Ok r.output_lane))
    (a : Array U8 688#usize)
    (ha : encode_pool_v1_pair_verified_afterstate_v1 r.verified_afterstate = .ok (.Ok a)) :
    validate_result r = .ok (.Ok ()) := by
  unfold validate_result
  simp only [hm, hl, hlane, ha, bind_ok, Bool.false_eq_true, ite_false, bne_self_eq_false,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]

private theorem validate_result_against_self (s : PoolV1PairForestTerminalStatementV1)
    (hvalid : validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ()))
    (hvr : validate_result (stmtResult s) = .ok (.Ok ())) :
    validate_pool_v1_pair_forest_terminal_result_against_statement_v1 s (stmtResult s) = .ok (.Ok ()) := by
  cases s <;> (
    unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1
    rw [hvalid]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [hvr]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, stmtResult,
      PoolV1PairForestTerminalStatementV1.common,
      PoolV1PairForestTerminalStatementV1.transition_kind,
      PoolV1PairForestTerminalStatementV1.nullifier,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PoolV1TransitionKind.Insts.CoreCmpPartialEqPoolV1TransitionKind.eq,
      PoolV1TransitionKind.read_discriminant,
      byte_array_ne_self, field_array_ne_self, afterstate_eq_self,
      bne_self_eq_false, Bool.false_eq_true, ite_false, lift, bind_tc_eq]
    simp)

/-- Target 1a: every statement accepted by `validate_pool_v1_pair_forest_terminal_statement_v1`
succeeds in `r1_pool_adapter.emit_result`, under the adopted `sliceArrayNe` row. -/
theorem emit_result_converse
    (s : PoolV1PairForestTerminalStatementV1)
    (hvalid : validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ())) :
    ∃ out, r1_pool_adapter.emit_result s = .ok (.Ok out) := by
  have hfacts :
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 (stmtResult s).master_account
        (Array.repeat 32#usize 0#u8) = .ok false ∧
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 (stmtResult s).selected_lane_account
        (Array.repeat 32#usize 0#u8) = .ok false ∧
      pool_v1_pair_forest_output_lane_v1 (stmtResult s).nullifier = .ok (.Ok (stmtResult s).output_lane) ∧
      ∃ a, encode_pool_v1_pair_verified_afterstate_v1 (stmtResult s).verified_afterstate = .ok (.Ok a) := by
    cases s with
    | PrivateTransfer c p => exact statement_facts_private c p hvalid
    | Withdrawal c p => exact statement_facts_withdrawal c p hvalid
  obtain ⟨hm, hl, hlane, a, ha⟩ := hfacts
  obtain ⟨d, hd⟩ := lane_encode_digest _ _ hlane
  have hvr : validate_result (stmtResult s) = .ok (.Ok ()) :=
    validate_result_of_facts (stmtResult s) hm hl hlane a ha
  have hvag : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 s (stmtResult s) =
      .ok (.Ok ()) := validate_result_against_self s hvalid hvr
  obtain ⟨out, henc, hmagic⟩ := encode_result_magic (stmtResult s) hvr a ha d hd
  have hout_len : out.val.length = 792 := by have := out.property; scalar_tac
  have hsz : POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES = .ok 792#usize := by
    unfold POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
      POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
    rw [AspisRefine.Parser.usize_mul_result 3#usize 32#usize 96#usize (by decide)]
    simp only [bind_ok]
    rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide)]
    simp only [bind_ok]
    rw [AspisRefine.Parser.usize_add_result _ _ 688#usize (by decide)]
    simp only [bind_ok]
    exact AspisRefine.Parser.usize_add_result 104#usize 688#usize 792#usize (by decide)
  have htake4_len : (out.val.take 4).length ≤ Usize.max := by
    have := out.property
    simp [hout_len]
    scalar_tac
  have hidx : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := 4#usize } =
      Result.ok (Slice.from (out.val.take 4) htake4_len) := by
    simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Array.to_slice, Slice.length, Slice.from, Slice.val, List.slice,
      Data.ListN.ListN.from_to_inverse, hout_len]
    have h4 : (↑4#usize : Nat) = 4 := rfl
    rw [h4, Data.ListN.ListN.from_to_inverse, List.drop_zero]
  have hmagic_slice : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8))
      POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC () =
      Result.ok (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC) := by
    simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]
  have hne_magic :
      core.cmp.PartialEq.ne.trait_default
        (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
        (Slice.from (out.val.take 4) htake4_len)
        (Array.to_slice POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC) = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Slice.Insts.CoreCmpPartialEqSlice, byte_slice_eq, bind_tc_eq,
      Slice.eq_iff, Slice.val, Slice.from, Array.to_slice,
      Data.ListN.ListN.from_to_inverse, hmagic]
  refine ⟨out, ?_⟩
  cases s <;> (
    unfold r1_pool_adapter.emit_result
    simp only [PoolV1PairForestTerminalStatementV1.transition_kind,
      PoolV1PairForestTerminalStatementV1.common,
      PoolV1PairForestTerminalStatementV1.nullifier, bind_ok]
    simp only [stmtResult] at hvag henc
    rw [hvag]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, henc, lift,
      hsz, bne_self_eq_false, Bool.false_eq_true, ite_false, hidx, hmagic_slice, hne_magic]
    simp [Array.to_slice, Slice.len, hout_len])

#check @emit_result_converse
#print axioms emit_result_converse
end AspisBlitzRustConvW9
end
