import AspisAcceptanceJoin
import AspisDigRuntime

/-! A literal control-flow factorization of the pinned stage-2 entry.
Only the reached verifier/result continuation is abstracted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Join
open Result
abbrev Statement := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1
abbrev ResultBytes := Array U8 792#usize

def entry {α : Type}
  (next : Statement → Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice Std.U8)
  (current_slot : core.result.Result Std.U64 solana_program_error.ProgramError)
  :
  Result (core.result.Result α
    solana_program_error.ProgramError)
  := do
  let i := Slice.len accounts
  if i != 7#usize
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidInstructionData)
  else
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U8) data { «end» := 4#usize }
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption
        (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8))) o (some s)
    if b
    then
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidInstructionData)
    else
      let r ←
        r1_pool_adapter.owned.validate_asq8 program_id accounts data
          current_slot
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let oa ← Slice.index_usize accounts 0#usize
        let r1 ← r1_pool_adapter.owned.OwnedAccount.data oa
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let oa1 ← Slice.index_usize accounts 6#usize
          let r2 ← r1_pool_adapter.owned.OwnedAccount.data oa1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let proof_start ←
              aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
            let o1 ← lift (Usize.checked_add proof_start val.proof_length)
            match o1 with
            | none =>
              ok (core.result.Result.Err
                solana_program_error.ProgramError.InvalidAccountData)
            | some v =>
              let i1 := Slice.len val1
              if i1 != v
              then
                ok (core.result.Result.Err
                  solana_program_error.ProgramError.InvalidAccountData)
              else
                let r3 ←
                  aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
                    val.statement
                let r4 ←
                  core.result.Result.map_err
                    r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError
                    r3 ()
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i2 ←
                    aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES
                  if val.proof_length != i2
                  then
                    ok (core.result.Result.Err
                      solana_program_error.ProgramError.InvalidAccountData)
                  else
                    let p ←
                      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public
                        val.statement
                    let s1 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        val1 { start := proof_start, «end» := v }
                    next val.statement p s1
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    α (core.convert.FromSame
                    solana_program_error.ProgramError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              α (core.convert.FromSame
              solana_program_error.ProgramError) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            α (core.convert.FromSame
            solana_program_error.ProgramError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          α (core.convert.FromSame
          solana_program_error.ProgramError) residual


def finish (inst : aspis_core.digest.Digest32 Unit) (s : Statement)
    (pub : Public) (proof : Slice U8) : Result (core.result.Result ResultBytes solana_program_error.ProgramError) := do
  let r ← verifier.candidate.one_tx.verify_unobserved inst pub proof ()
  let r ← core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError r (error)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue _ => r1_pool_adapter.emit_result s
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ResultBytes (core.convert.FromSame solana_program_error.ProgramError) residual

theorem entry_emitted (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError) :
    entry (finish SolanaDigest.Insts.Aspis_coreDigestDigest32) program_id accounts data slot =
      r1_pool_adapter.owned.stage2_owned program_id accounts data slot := by rfl

theorem entry_success {α : Type}
    (next : Statement → Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError) (out : α)
    (h : entry next program_id accounts data slot = .ok (.Ok out)) :
    ∃ s pub proof,
      aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ()) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub ∧
      next s pub proof = .ok (.Ok out) := by
  unfold entry at h
  dsimp only at h
  split at h
  · simp at h
  ·
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨magic,hmagic,h⟩ := h
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨request,hrequest,h⟩ := h
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨bad,hbad,h⟩ := h
    split at h
    · simp at h
    ·
      rw [AspisRefine.Parser.bind_eq_ok_iff] at h
      obtain ⟨validated,hvalidated,h⟩ := h
      cases validated with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
        rw [AspisRefine.Parser.bind_eq_ok_iff] at h
        obtain ⟨a0,ha0,h⟩ := h
        rw [AspisRefine.Parser.bind_eq_ok_iff] at h
        obtain ⟨proof_data_result,hdata,h⟩ := h
        cases proof_data_result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
        | Ok proof_data =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
          rw [AspisRefine.Parser.bind_eq_ok_iff] at h
          obtain ⟨a6,ha6,h⟩ := h
          rw [AspisRefine.Parser.bind_eq_ok_iff] at h
          obtain ⟨checkpoint_result,hcheckpoint,h⟩ := h
          cases checkpoint_result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
          | Ok checkpoint_data =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
            rw [AspisRefine.Parser.bind_eq_ok_iff] at h
            obtain ⟨start,hstart,h⟩ := h
            rw [AspisRefine.Parser.bind_eq_ok_iff] at h
            obtain ⟨endopt,hend,h⟩ := h
            cases endopt with
            | none => simp at h
            | some stop =>
              dsimp only at h
              split at h
              · simp at h
              ·
                rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                obtain ⟨valid,hvalid,h⟩ := h
                cases valid with
                | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
                | Ok u =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
                  cases u
                  rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                  obtain ⟨n,hn,h⟩ := h
                  split at h
                  · simp at h
                  ·
                    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                    obtain ⟨pub,hpub,h⟩ := h
                    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                    obtain ⟨proof,hproof,h⟩ := h
                    exact ⟨val.statement,pub,proof,hvalid,hpub,h⟩

#print axioms entry_emitted
#print axioms entry_success
end AspisRefine.Stage2
end
