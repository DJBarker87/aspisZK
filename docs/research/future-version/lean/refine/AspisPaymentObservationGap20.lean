import AspisPaymentExperiment19
import AspisPaymentPhysicalEvent19

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- A concrete rejected call, retaining all other call data. No physical
observation in physicalPayout19 depends on this instruction-data field. -/
def emptyInstruction20 (r : PaymentRun19) : PaymentRun19 :=
  { r with data := Slice.from [] (by simp) }

 theorem empty_instruction_load20 (r : PaymentRun19) :
    pair_forest.load_terminal_inputs_v1 r.program r.accounts (emptyInstruction20 r).data =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  have hlen : Slice.len (emptyInstruction20 r).data = 0#usize := by
    apply UScalar.val_eq_imp
    simp [emptyInstruction20, Slice.len]
  have hsub : Usize.checked_sub 0#usize 4#usize = none := by
    have hs := Usize.checked_sub_bv_spec 0#usize 4#usize
    cases h : Usize.checked_sub 0#usize 4#usize with
    | none => rfl
    | some z =>
      rw [h] at hs
      have hn := hs.1
      scalar_tac
  simp only [pair_forest.load_terminal_inputs_v1,
    pair_forest.split_pair_forest_terminal_bump_hints_v1,
    pair_forest.POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES, hlen, hsub,
    Aeneas.Std.lift, bind_ok, core.convert.IntoFrom.into,
    core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp [core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.bind]

 theorem empty_instruction_execution20 (r : PaymentRun19) :
    pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      r.program r.accounts (emptyInstruction20 r).data r.slot r.rent r.before =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, r.before) := by
  simp only [pair_forest.process_pair_forest_terminal_v1,
    pair_forest.process_pair_forest_terminal_with_host_v1, empty_instruction_load20,
    bind_ok, Aeneas.Std.uncurry]

 theorem empty_instruction_not_success20 (r : PaymentRun19) :
    ¬ HandlerSuccess19 (emptyInstruction20 r) := by
  unfold HandlerSuccess19
  change ¬ pair_forest.process_pair_forest_terminal_v1 _ r.program r.accounts
    (emptyInstruction20 r).data r.slot r.rent r.before = .ok (.Ok (), r.after)
  rw [empty_instruction_execution20]
  simp

/-- Counterexample family for the proposed converse: EVERY physical payout
observation can be paired with the concrete rejected call above. This is an
interface countermodel, not a claim that this pair is a realizable transaction.
A transaction-realization/custody relation is missing from the old interface. -/
theorem physical_observation_failed_call20
    (committed : (Bytes → State) → Bool)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (before after : (Bytes → State) → PhysicalAccountState)
    (H : Bytes → State) (x : LiteralTranscript.Public) (amount : Nat)
    (destination : Adapter.Address) (r : PaymentRun19) :
    physicalPayout19 committed statementAt vault before after H x amount destination →
    ∃ bad : PaymentRun19,
      physicalPayout19 committed statementAt vault before after H x amount destination ∧
      ¬ HandlerSuccess19 bad ∧
      ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1
        bad.program bad.accounts bad.data = .ok (.Ok inputs) := by
  intro hp
  refine ⟨emptyInstruction20 r, hp, empty_instruction_not_success20 r, ?_⟩
  rw [show (emptyInstruction20 r).program = r.program from rfl,
    show (emptyInstruction20 r).accounts = r.accounts from rfl,
    empty_instruction_load20]
  simp

/-- Changing only the statement label preserves all token observations.
Consequently statementImage requires an experiment/transaction realization
proof; it cannot follow from the token delta or Pool source alone. -/
theorem physical_observation_relabel20
    (committed : (Bytes → State) → Bool)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (before after : (Bytes → State) → PhysicalAccountState)
    (H : Bytes → State) (x y : LiteralTranscript.Public) (amount : Nat)
    (destination : Adapter.Address) :
    physicalPayout19 committed statementAt vault before after H x amount destination →
    physicalPayout19 committed (fun _ => y) vault before after H y amount destination := by
  intro hp
  exact ⟨hp.1, rfl, hp.2.2⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @empty_instruction_load20
#check @empty_instruction_execution20
#check @empty_instruction_not_success20
#check @physical_observation_failed_call20
#check @physical_observation_relabel20
#print axioms empty_instruction_load20
#print axioms empty_instruction_execution20
#print axioms empty_instruction_not_success20
#print axioms physical_observation_failed_call20
#print axioms physical_observation_relabel20
end AspisRefine.Payment
end
