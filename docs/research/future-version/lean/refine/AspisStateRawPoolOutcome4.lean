import AspisStateRawOccurrenceGap3
import RuntimePoolNestedOutcome15

/-! STATE-RAW round 4. Single raw execution carrier; no observation transport. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Combined30

/-- INSTANCE of the ADOPTED compiler/translation class (owner, 10 November:
AllocatorABICompilerSourceToELF plus emission fidelity F1/F2, Pool ELF measured
by F2). Classification: STATE-RAW-20261118.md, round-3 lead ruling, following
VAULT-CONS-20261117.md's classification of RuntimePoolNestedOutcome15.
Not a new trust request. At EVERY height, a successful raw Pool call executes
the emitted processor on THIS call's accounts and instruction bytes. Its log
is computed by processTrace5, exactly the computation indexed by the adopted
RuntimeFaithfulPool6 endpoint formula. No endpoint, preservation, raw-child/log
bijection, read snapshot, or primitive interpretation is included in this row.
Those retain their separate adopted boundaries. Failed calls impose no clause. -/
def _root_.AspisContracts.RuntimePoolOutcome3
    (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool → success = true →
      processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ()) ∧
      ∃ log, AspisRefine.State.Log5.processTrace5 pool accounts ix.data.slice [] =
        .ok (.Ok (),log)
  | _ => True
end AspisX2

namespace AspisRefine.State.RawPoolOutcome4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31

/-- Successful structural satisfier, conditional on an actual emitted success.
No synthetic successful processor evaluation is invented. Body and physical
endpoints are unrestricted by this outcome-only compiler instance. -/
theorem outcome_satisfier4 (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21)
    (source : processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())) :
    AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body) := by
  intro _ _
  exact ⟨source,Log5.process_success_logged pool accounts ix.data.slice source⟩

/-- Unconditional failed-call satisfier; includes aborts and rejected prefixes. -/
theorem failed_satisfier4 (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21) :
    AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after false body) := by
  intro _ impossible
  cases impossible

/-- The round-3 same-frame empty-input witness violates this compiler instance.
Thus same_frame_gap3 cannot supply a counterinterpretation after this instance
is required, independently of endpoint/owner/completeness interpretations. -/
theorem gap_inapplicable4 (pool : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (data : ix.data.slice = RawOccurrenceGap3.emptyData3)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21) :
    ¬ AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body) := by
  intro row
  have source := (row program rfl).1
  rw [data] at source
  exact RawOccurrenceGap3.empty_source_rejected3 pool accounts source

/-- RuntimePoolNestedOutcome15 is the nested restriction of the all-height
compiler instance: project source success and add its existing height guards.
The general instance also supplies the computed log; the narrow one needs
only success. No height equality or rejected-run endpoint is assumed. -/
theorem nested_special_case4 (pool : solana_pubkey.Pubkey) (height top : Usize)
    (root : Execution21) (outcome : AspisContracts.RuntimePoolOutcome3 pool root) :
    AspisContracts.RuntimePoolNestedOutcome15 pool height top root := by
  cases root with
  | atom _ _ => trivial
  | seq _ _ => trivial
  | call ix accounts signers before after success body =>
    intro program _ _ _ committed
    exact (outcome program committed).1

set_option pp.fullNames true
set_option pp.piBinderNames true
#print AspisContracts.RuntimePoolOutcome3
#check @outcome_satisfier4
#check @failed_satisfier4
#check @gap_inapplicable4
#check @nested_special_case4
#print axioms outcome_satisfier4
#print axioms failed_satisfier4
#print axioms gap_inapplicable4
#print axioms nested_special_case4
end AspisRefine.State.RawPoolOutcome4
end
