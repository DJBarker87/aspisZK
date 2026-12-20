import E2EPortHNightPrepareCost
import PoolCombinedNative32

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisV8R19.MemoizedProgramLaw

theorem reads_bind_lift {A B : Type} (digest : Parts → Result DigestBytes)
    (p : Trace A) (f : A → Result B) :
    (eval digest (p.bind (fun a => Trace.lift (f a)))).1 = (eval digest p).1 := by
  unfold Trace.bind
  rw [AspisV8R19.OracleProgramOps.eval_bind]
  dsimp only
  rcases AspisE2E.PoolCostF.result_trichotomy (outcome digest p) with
    ⟨a, h⟩ | ⟨e, h⟩ | h <;>
    change (eval digest p).2 = _ at h <;>
    rw [h] <;>
    exact List.append_nil _

/-- Instrument the actual preparation with its CPI-logging runtime. Both logs
come from one evaluation. Keep SHA reads even if the Aeneas outcome fails
and the CPI-logging interface cannot return its state. -/
def prepareTrace32Reads {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R)
    (initial : List (Entry32 R)) :=
  (prepareTerminal (logged inst) program accounts inputs rent (runtime, [])).bind fun
    (answer, after, calls) =>
      Trace.lift (.ok ((answer, after), initial ++ calls.map Entry32.pool))

/-- The SDK interpretation erases to exactly the source preparation's extended
trace. This retains returned ProgramErrors as well as outer failure and divergence. -/
theorem prepareTrace32Reads_outcome {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R)
    (initial : List (Entry32 R)) :
    outcome sdkDigest (prepareTrace32Reads inst program accounts inputs rent runtime initial) =
      prepareTrace32 inst program accounts inputs rent runtime initial := by
  unfold prepareTrace32Reads
  rw [outcome_bind, prepareTerminal_sdk]
  unfold prepareTrace32 liftTrace30 prepareTrace collect
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.uncurry, bind_ok,
    List.nil_append, List.map_map, Function.comp_def, liftEntry30, outcome_lift]

/-- Collecting the extended CPI log adds no SHA reads and preserves their
order, multiplicities and answers for every digest interpretation. -/
theorem prepareTrace32Reads_log {R : Type} (digest : Parts → Result DigestBytes)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R)
    (initial : List (Entry32 R)) :
    (eval digest (prepareTrace32Reads inst program accounts inputs rent runtime initial)).1 =
      (eval digest (prepareTerminal (logged inst) program accounts inputs rent (runtime, []))).1 := by
  unfold prepareTrace32Reads
  exact reads_bind_lift _ _ _

theorem prepareTrace32Reads_count {R : Type} (digest : Parts → Result DigestBytes)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R)
    (initial : List (Entry32 R)) :
    (eval digest (prepareTrace32Reads inst program accounts inputs rent runtime initial)).1.length ≤ 2 := by
  rw [prepareTrace32Reads_log]
  apply prepareTerminal_directReads

#print axioms reads_bind_lift
#print axioms prepareTrace32Reads_outcome
#print axioms prepareTrace32Reads_log
#print axioms prepareTrace32Reads_count

end AspisE2E.PortH.Night.Sha
