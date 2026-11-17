import AspisPoolLoggedSimulation28

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2
open Logged28
open Aeneas.Std.Result
noncomputable section

abbrev ReturnData := core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) solana_program_error.ProgramError
inductive VerifierRecord (V : Type) where
  | invoke_for_return_data (before after : V) (instruction : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo) (answer : ReturnData)

inductive Entry (R : Type) where
  | pool (call : CallRecord R)
  | verifier (call : VerifierRecord Unit)
  | WRITE (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
      (answer : core.result.Result Unit solana_program_error.ProgramError)

/-- Writer state only: WRITE is a direct boundary occurrence, never an invoke. -/
abbrev Trace (R A : Type) := StateT (List (Entry R)) Result A

def plain {R A : Type} (x : Result A) : Trace R A := fun log => do
  let a ← x
  ok (a,log)

instance {R : Type} : MonadLift Result (Trace R) where monadLift := plain

def emit {R A : Type} (x : Result A) (record : A → Entry R) : Trace R A := fun log => do
  let a ← x
  ok (a,log ++ [record a])

def write {R : Type} (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8) :
    Trace R (core.result.Result Unit solana_program_error.ProgramError) :=
  emit (account_write.write_account_data_v1 account start stop bytes)
    (.WRITE account start stop bytes)

def loggedVerifier {V : Type} (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V) :
    pair_forest_dispatch.PairForestVerifierRuntimeV1 (V × List (VerifierRecord V)) where
  invoke_for_return_data_v1 := fun s ix infos => do
    let (answer,after) ← inst.invoke_for_return_data_v1 s.1 ix infos
    ok (answer,(after,s.2 ++ [.invoke_for_return_data s.1 after ix infos answer]))

def eraseVerifier {V A : Type} (x : A × (V × List (VerifierRecord V))) : A × V := (x.1,x.2.1)

theorem verifier_primitive_simulation {V : Type} (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (v : V) (log : List (VerifierRecord V)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) :
    Projects eraseVerifier ((loggedVerifier inst).invoke_for_return_data_v1 (v,log) ix infos)
      (inst.invoke_for_return_data_v1 v ix infos) := by
  simp only [Projects, loggedVerifier, bind_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry,
    bind_ok, eraseVerifier, Prod.mk.eta, Aeneas.Std.bind_pure]

macro "host_project" : tactic => `(tactic|
  repeat' first
  | exact projects_refl _
  | exact verifier_primitive_simulation _ _ _ _ _
  | apply projects_return
  | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry, eraseVerifier, id_eq])
  | (guard_project_bind; apply projects_bind (erase := id))
  | (guard_project_bind; apply projects_bind (erase := eraseVerifier))
  | (intro value; try casesm* _ × _)
  | split)

theorem verifier_simulation
  {R : Type _} (PairForestVerifierRuntimeV1Inst :
  pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
  (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof : solana_account_info.AccountInfo)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo) (runtime : R) (log : List (VerifierRecord R)) :
    Projects eraseVerifier
      (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier PairForestVerifierRuntimeV1Inst)
        plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint (runtime,log))
      (pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 PairForestVerifierRuntimeV1Inst
        plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  host_project

#print axioms verifier_primitive_simulation
#print axioms verifier_simulation
end
end AspisRefine.Pool.Combined30
