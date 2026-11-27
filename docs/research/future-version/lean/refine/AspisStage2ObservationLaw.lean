import AspisStage2Entry
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Join


/-- Successful-continuation transport retaining every stage-2 check. -/
theorem entry_success_mono {α β : Type}
    (next : Statement → Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
    (next' : Statement → Public → Slice U8 → Result (core.result.Result β solana_program_error.ProgramError))
    (leaf : ∀ s pub proof out, next s pub proof = .ok (.Ok out) →
      ∃ out', next' s pub proof = .ok (.Ok out'))
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError) (out : α)
    (h : entry next program_id accounts data slot = .ok (.Ok out)) :
    ∃ out', entry next' program_id accounts data slot = .ok (.Ok out') := by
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
                    obtain ⟨out',ho⟩ := leaf _ _ _ _ h
                    refine ⟨out', ?_⟩
                    unfold entry
                    simp_all only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq, ↓reduceIte]

#print axioms entry_success_mono
end AspisRefine.Stage2
end
