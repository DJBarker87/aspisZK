import E2EPortHG1MorningReturnRoute
import E2EHarvestWrapperWrites
import E2EPoolCostFCore

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX1 AspisRefine.Payment
open AspisE2E.PoolCostF (result_trichotomy)

/-- Retain the wrapper setter's argument even if the setter fails or
never returns. Adapter effects are outside this wrapper report. -/
structure WrapperSetterReport where
  outcome : Result (core.result.Result Unit solana_program_error.ProgramError)
  issued : Option (Array U8 792#usize)

private def reportAdapter
    (adapter : Result (core.result.Result (Option (Array U8 792#usize)) solana_program_error.ProgramError)) :
    WrapperSetterReport :=
  match adapter.match with
  | .ok (.Ok (some bytes)) => ⟨do set_return_data_v1 bytes.to_slice; .ok (.Ok ()), some bytes⟩
  | .ok (.Ok none) => ⟨.ok (.Ok ()), none⟩
  | .ok (.Err err) => ⟨.ok (.Err err), none⟩
  | .vis (.fail err) _ => ⟨.fail err, none⟩
  | .div => ⟨.div, none⟩

def wrapperSetterReport (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) : WrapperSetterReport :=
  match (pool_route.admitted data).match with
  | .ok true => reportAdapter (r1_pool_adapter.process program accounts data)
  | .ok false => ⟨.ok (.Err .InvalidInstructionData), none⟩
  | .vis (.fail err) _ => ⟨.fail err, none⟩
  | .div => ⟨.div, none⟩

/-- Expose the wrapper write only if its actual setter returned. -/
def WrapperSetterReport.writes (program : solana_pubkey.Pubkey) (report : WrapperSetterReport) :
    Result (core.result.Result ReturnWrites solana_program_error.ProgramError) := do
  let answer ← report.outcome
  match answer with
  | .Err err => .ok (.Err err)
  | .Ok _ => .ok (.Ok (report.issued.toList.map fun bytes => (program, alloc.slice.Slice.into_vec bytes.to_slice)))

/-- Both projections recover the existing wrapper execution and source
write trace, including gate failure, adapter rejection, and no output. -/
theorem wrapperSetterReport_exact (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) :
    (wrapperSetterReport program accounts data).outcome =
      process_r1_cost_probe_instruction program accounts data ∧
    (wrapperSetterReport program accounts data).writes program = sourceReturnTrace program accounts data := by
  rcases result_trichotomy (pool_route.admitted data) with ⟨gate, admitted⟩ | ⟨err, stopped⟩ | diverged
  · cases gate with
    | false => simp [wrapperSetterReport, admitted, process_r1_cost_probe_instruction,
        WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_ok]
    | true =>
      rcases result_trichotomy (r1_pool_adapter.process program accounts data) with
        ⟨reply, returned⟩ | ⟨err, stopped⟩ | diverged
      · cases reply with
        | Err err =>
          simp [wrapperSetterReport, reportAdapter, admitted, returned, process_r1_cost_probe_instruction,
            WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
        | Ok reply =>
          cases reply with
          | none => simp [wrapperSetterReport, reportAdapter, admitted, returned, process_r1_cost_probe_instruction,
              WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch]
          | some bytes =>
            simp only [wrapperSetterReport, reportAdapter, admitted, returned, Result.match.ok,
              process_r1_cost_probe_instruction, sourceReturnTrace, WrapperSetterReport.writes,
              bind_tc_eq, bind_ok, ite_true, core.result.Result.Insts.CoreOpsTry.branch,
              Option.toList_some, List.map_cons, List.map_nil]
            simp only [Aeneas.Std.lift, bind_ok, true_and]
            rcases result_trichotomy (set_return_data_v1 bytes.to_slice) with
              ⟨⟨⟩, set⟩ | ⟨err, fail⟩ | diverged
            · simp only [set, bind_ok]
            · simp only [fail, bind_fail]
            · simp only [diverged, bind_div]
      · simp [wrapperSetterReport, reportAdapter, admitted, stopped, process_r1_cost_probe_instruction,
          WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_ok, bind_fail]
      · simp [wrapperSetterReport, reportAdapter, admitted, diverged, process_r1_cost_probe_instruction,
          WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_ok, bind_div]
  · simp [wrapperSetterReport, stopped, process_r1_cost_probe_instruction,
      WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_fail]
  · simp [wrapperSetterReport, diverged, process_r1_cost_probe_instruction,
      WrapperSetterReport.writes, sourceReturnTrace, bind_tc_eq, bind_div]

/-- If stage 2 rejects ASQ8, the wrapper propagates the exact error
and does not issue its setter. -/
theorem payment_rejected_report (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (magic : PaymentMagic data) (err : solana_program_error.ProgramError)
    (rejected : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Err err)) :
    wrapperSetterReport program accounts data = ⟨.ok (.Err err), none⟩ := by
  rw [wrapperSetterReport, admitted_payment_magic data magic, Result.match.ok,
    adapter_on_payment_magic program accounts data magic, rejected]
  simp only [reportAdapter, bind_ok, Result.match.ok]

/-- A successful ASQ8 stage-2 output reaches exactly the wrapper setter
on those bytes. The report retains that invocation through failure. -/
theorem payment_issued_report (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (magic : PaymentMagic data) (bytes : Array U8 792#usize)
    (stage : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    wrapperSetterReport program accounts data =
      ⟨do set_return_data_v1 bytes.to_slice; .ok (.Ok ()), some bytes⟩ := by
  rw [wrapperSetterReport, admitted_payment_magic data magic, Result.match.ok,
    adapter_on_payment_magic program accounts data magic, stage]
  simp only [reportAdapter, bind_ok, Result.match.ok]

theorem wrapper_no_output_report (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (admitted : pool_route.admitted data = .ok true)
    (noOutput : r1_pool_adapter.process program accounts data = .ok (.Ok none)) :
    wrapperSetterReport program accounts data = ⟨.ok (.Ok ()), none⟩ := by
  rw [wrapperSetterReport, admitted, Result.match.ok, noOutput]
  rfl

/-- A failed admission check never reaches the wrapper setter. -/
theorem wrapper_gate_rejected_report (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rejected : pool_route.admitted data = .ok false) :
    wrapperSetterReport program accounts data = ⟨.ok (.Err .InvalidInstructionData), none⟩ := by
  simp only [wrapperSetterReport, rejected, Result.match.ok]

/-- Both kinds of outer stop in ASQ8 stage 2 precede the wrapper setter. -/
theorem payment_stops_before_setter (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (magic : PaymentMagic data) :
    (∀ err, r1_pool_adapter.owned.stage2 program accounts data = .fail err →
      wrapperSetterReport program accounts data = ⟨.fail err, none⟩) ∧
    (r1_pool_adapter.owned.stage2 program accounts data = .div →
      wrapperSetterReport program accounts data = ⟨.div, none⟩) := by
  constructor
  · intro err failed
    simp [wrapperSetterReport, reportAdapter, admitted_payment_magic data magic,
      adapter_on_payment_magic program accounts data magic, failed, bind_fail]
  · intro diverged
    simp [wrapperSetterReport, reportAdapter, admitted_payment_magic data magic,
      adapter_on_payment_magic program accounts data magic, diverged, bind_div]

/-- A successful ASQ8 return reaches a completed wrapper setter with the
same bytes returned by its adapter. This is the wrapper trace only. -/
theorem payment_successful_wrapper_setter (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (magic : PaymentMagic data)
    (run : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ bytes : Array U8 792#usize,
      r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)) ∧
      set_return_data_v1 bytes.to_slice = .ok () ∧
      wrapperSetterReport program accounts data = ⟨.ok (.Ok ()), some bytes⟩ ∧
      sourceReturnTrace program accounts data = .ok (.Ok [(program, alloc.slice.Slice.into_vec bytes.to_slice)]) := by
  obtain ⟨bytes, adapter⟩ := process_payment_route program accounts data magic run
  obtain ⟨admitted, issued⟩ := AspisRefine.Adapter.instruction_emits_buffer program accounts data bytes adapter run
  refine ⟨bytes, adapter, issued, ?_, source_trace_of_bytes program accounts data bytes adapter run⟩
  simp only [wrapperSetterReport, reportAdapter, admitted, adapter, issued, Result.match.ok, bind_ok]

#print axioms payment_successful_wrapper_setter

#print axioms wrapperSetterReport_exact
#print axioms payment_rejected_report
#print axioms payment_issued_report
#print axioms wrapper_no_output_report
#print axioms wrapper_gate_rejected_report
#print axioms payment_stops_before_setter
end AspisE2E.PortH.G1
