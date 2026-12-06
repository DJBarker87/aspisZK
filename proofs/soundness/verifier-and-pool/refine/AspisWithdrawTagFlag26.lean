import AspisWithdrawLoadFields20
import AspisPoolRequestDomain

/-! The withdrawal flag from the wire tag (round 6).

`load_tag_withdrawal26`: a successful `load_terminal_inputs_v1` on instruction data whose byte 5 is 2
has `withdrawal = true`. The load splits off the four hint bytes, decodes the 388-byte request
(`decode_pool_v1_pair_forest_terminal_request_v1` reads byte 5 through `transition_kind`, and 2 is the
Withdrawal kind), and sets the flag from the decoded variant (`load_fields20`). Every step is the
emitted code. -/

set_option autoImplicit false
noncomputable section
namespace AspisRefine.TagFlag26
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix20
open aspis_statement.pool_v1.pair_forest_terminal

theorem transition_two26 : transition_kind 2#u8 =
    .ok (.Ok aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal) := by
  have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  simp only [transition_kind, Aeneas.Std.lift, bind_ok, h1, h2]
  simp

theorem branch_continue_iff26 {T E : Type} (x : core.result.Result T E) (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch x = .ok (.Continue v) ↔ x = .Ok v := by
  cases x <;> simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem split_at_take26 (s : Slice U8) (n : Usize) (p : Slice U8 × Slice U8)
    (h : core.slice.Slice.split_at s n = .ok p) : p.1.val = s.val.take p.1.val.length := by
  unfold core.slice.Slice.split_at at h
  split at h
  · have same := Result.ok_injective h
    subst same
    rename_i bound
    have bound' : n.val ≤ s.val.length := by simpa [Slice.length] using bound
    simp [Slice.from_val, List.splitAt_eq, List.length_take, Nat.min_eq_left bound']
  · simp at h

/-- The request decoder: tag byte 2 gives the Withdrawal variant. -/
theorem decode_tag26 (bytes : Slice U8) (req : PoolV1PairForestTerminalRequestV1)
    (h : decode_pool_v1_pair_forest_terminal_request_v1 bytes = .ok (.Ok req))
    (tag : bytes.val[5]? = some 2#u8) :
    ∃ w, req.public = .Withdrawal w := by
  have i5 : Slice.index_usize bytes 5#usize = .ok 2#u8 := by
    have : bytes[(5#usize)]? = some 2#u8 := tag
    simp only [Slice.index_usize, this]
  unfold decode_pool_v1_pair_forest_terminal_request_v1 at h
  simp only [i5, transition_two26, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  accepted_steps h
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective h)
    rw [← same]
    exact ⟨_, rfl⟩

/-- The request box returns exactly the request decoder's value. -/
theorem box_request26 (bytes : Slice U8) (req : PoolV1PairForestTerminalRequestV1)
    (h : pair_forest.decode_terminal_request_box_v1 bytes = .ok (.Ok req)) :
    decode_pool_v1_pair_forest_terminal_request_v1 bytes = .ok (.Ok req) := by
  unfold pair_forest.decode_terminal_request_box_v1 at h
  accepted_steps h
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective h)
    subst same
    simp only [branch_continue_iff26] at *
    subst_vars
    cases ‹core.result.Result PoolV1PairForestTerminalRequestV1 PoolV1PairForestTerminalFormatErrorV1› <;>
      simp_all [pair_forest.decode_terminal_request_box_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once]

/-- A successful load decoded the request half of its own hint split. -/
theorem load_request26 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (wire request : Slice U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (inputs : pair_forest.TerminalInputsV1)
    (split : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (request,hints)))
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    pair_forest.decode_terminal_request_box_v1 request = .ok (.Ok inputs.request) := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [split,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [← same]
    cases ‹core.result.Result PoolV1PairForestTerminalRequestV1 solana_program_error.ProgramError› <;>
      simp only [Result.ok.injEq, reduceCtorEq, core.ops.control_flow.ControlFlow.Continue.injEq] at * <;>
      subst_vars <;> first | assumption | (dsimp only; assumption)

/-- A successful load has a successful hint split. -/
theorem load_split26 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (wire : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    ∃ p : Slice U8 × pair_forest.PoolV1PairForestTerminalBumpHintsV1,
      pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok p) := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  accepted_steps success
  all_goals
    cases ‹core.result.Result (Slice U8 × pair_forest.PoolV1PairForestTerminalBumpHintsV1) solana_program_error.ProgramError› <;>
      simp only [branch_continue_iff26, Result.ok.injEq, reduceCtorEq,
        core.ops.control_flow.ControlFlow.Continue.injEq] at * <;>
      subst_vars <;> exact ⟨_,‹_›⟩

/-- The split's request half is a prefix of the wire. -/
theorem split_prefix26 (wire request : Slice U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (h : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (request,hints))) :
    request.val = wire.val.take request.val.length := by
  unfold pair_forest.split_pair_forest_terminal_bump_hints_v1 at h
  accepted_steps h
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective h)
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, -⟩ := same
    exact split_at_take26 _ _ _ ‹_›

theorem load_tag_withdrawal26 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (tag : data.val[5]? = some 2#u8)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    inputs.withdrawal = true := by
  obtain ⟨⟨request,hints⟩,split⟩ := load_split26 pool a data inputs success
  have decoded := box_request26 _ _ (load_request26 pool a data request hints inputs split success)
  have long : 5 < request.val.length := by
    by_contra short
    have size : Slice.len request ≠ 388#usize := by
      intro e; have := congrArg UScalar.val e; simp [Slice.len, Slice.length] at this; omega
    rw [request_wrong_length request size] at decoded
    have bad := Result.ok_injective decoded
    cases bad
  have tagReq : request.val[5]? = some 2#u8 := by
    rw [split_prefix26 data request hints split, List.getElem?_take, if_pos long]
    exact tag
  obtain ⟨w,hw⟩ := decode_tag26 request inputs.request decoded tagReq
  have flag := (load_fields20 pool a data request hints inputs split success).2
  rw [hw] at flag
  exact flag

/-- The TAG-FLAG conjunct of the withdrawal antecedents (`WithdrawAntecedent18w` and the Layer-1
statements) follows from the tag byte alone. -/
theorem tag_flag26 (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (tag : data.val[5]? = some 2#u8) :
    data.val[5]? = some 2#u8 ∧
      ∀ i : pair_forest.TerminalInputsV1,
        pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok i) → i.withdrawal = true :=
  ⟨tag, fun i success => load_tag_withdrawal26 pool a data i tag success⟩

#print axioms decode_tag26
#print axioms box_request26
#print axioms load_request26
#print axioms load_split26
#print axioms split_prefix26
#print axioms load_tag_withdrawal26
#print axioms tag_flag26
end AspisRefine.TagFlag26
end
