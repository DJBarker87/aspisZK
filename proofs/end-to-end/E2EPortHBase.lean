import E2EOracleRow

/-!
# E2EPortHBase — the terminal-host specification that the ported M-F1-6 chain is parametric in

TARGET: landing `1fe32599635` + asm-glue `18b083f6a59` + f16-hparam `fa0e6ea0913` + e2e-close
`373f4f1abf5`; QUICK prover translation, 32-bit wasm page; Pool translation `AspisX2`.
Branch `codex/f16-porth-20261210`.

The Pool's terminal handler talks to its environment in exactly two places: the verifier CPI
(`PairForestVerifierRuntimeV1.invoke_for_return_data_v1`) and the return-data syscall
(`PairForestTerminalHostV1.set_return_data`).  A `TerminalSpec` fixes both.  The generated modules
`E2EPortH1Chain` .. `E2EPortH4Bound` restate M-F1-6 (the logged trace chain, the adopted row
`RuntimeFaithfulPool33`, the root classification and the tree invariants) with a `TerminalSpec`
parameter `sp` in place of the Solana runtime; nothing else changes.

* `solanaSpec`: the deployed runtime (opaque `invoke_for_return_data_v1`, opaque
  `solana_program.program.set_return_data`).  At `solanaSpec` every generated definition is the
  original by `rfl` (checked in `E2EPortH4Bound`, section "Agreement").
* `oracleSpec dc lc H`: the M-F1-3 world-`H` model (f16-hparam's `oracleVerifierRuntime`; the
  return-data syscall of `oracleTerminalHost`).  `oracleSpec_host` shows that the terminal host
  built from it is `oracleTerminalHost dc lc H` itself, so the restated entrypoint premise at
  `oracleSpec` is e2e-close's `ProcAtH`.

`VRBoundary vr invoke` is the shape that the SDK boundary row `invokeForReturnData invoke`
gives the Solana runtime (the runtime call is `invoke` with an empty return-data cell, state
unchanged).  It holds for the Solana runtime from the adopted row (`solanaSpec_boundary`) and for
the oracle runtime outright (`oracleSpec_boundary`, no premise).

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Payment
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32

/-- The two environment calls of the Pool's terminal handler. -/
structure TerminalSpec where
  vr : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit
  srd : Unit → Slice Std.U8 → Result Unit

/-- `pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1` with the verifier runtime of `sp`
(the translated body with `SolanaPairForestVerifierRuntimeV1` replaced by `sp.vr`). -/
def dispatchReadonlyS (sp : TerminalSpec)
  (pool_program : solana_pubkey.Pubkey)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (proof : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo)
  (request :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Std.U64) :
  Result (core.result.Result
    pair_forest_dispatch.AuthenticatedPairForestResultV1
    solana_program_error.ProgramError)
  := do
  let r ←
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool_program
      master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, _) ←
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        sp.vr val proof master checkpoint lane registry_accounts verifier_program
        verifier_checkpoint ()
    ok r1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      pair_forest_dispatch.AuthenticatedPairForestResultV1
      (core.convert.FromSame solana_program_error.ProgramError) residual

/-- The terminal host of `sp`: the Solana host's `verify` (dispatch then return) over `sp.vr`, and
`sp.srd` for the return-data syscall. -/
def TerminalSpec.host (sp : TerminalSpec) : pair_forest.PairForestTerminalHostV1 Unit where
  verify := fun self pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot => do
    let r ← dispatchReadonlyS sp pool_program master checkpoint lane policy registry_accounts
      verifier_program proof verifier_checkpoint request current_slot
    ok (r, self)
  set_return_data := sp.srd

/-- The deployed runtime: opaque verifier CPI and opaque return-data syscall. -/
def solanaSpec : TerminalSpec where
  vr := pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
  srd := pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data

/-- At `solanaSpec` the host is the deployed Solana terminal host (definitional). -/
theorem solanaSpec_host :
    solanaSpec.host =
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 :=
  rfl

/-- World `H` (M-F1-3): the verifier CPI runs the translated `AspisX1` verifier at oracle `H`
(`oracleVerifierRuntime`); the return-data syscall is the one of `oracleTerminalHost`. -/
def oracleSpec (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) : TerminalSpec where
  vr := AspisE2E.NativeJoin.oracleVerifierRuntime dc lc H
  srd := (AspisE2E.NativeJoin.oracleTerminalHost dc lc H).set_return_data

/-- The host built from `oracleSpec` IS f16-hparam's `oracleTerminalHost` (so the restated entrypoint
premise at `oracleSpec` is e2e-close's `ProcAtH`). -/
theorem oracleSpec_host (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    (oracleSpec dc lc H).host = AspisE2E.NativeJoin.oracleTerminalHost dc lc H := by
  unfold TerminalSpec.host AspisE2E.NativeJoin.oracleTerminalHost
  congr 1
  funext self pool_program master checkpoint lane policy registry_accounts verifier_program proof
    verifier_checkpoint request current_slot
  unfold dispatchReadonlyS oracleSpec
  dsimp only
  simp only [Aeneas.Std.bind_assoc]
  congr 1
  funext r
  congr 1
  funext cf
  cases cf with
  | Continue plan =>
    simp only [Aeneas.Std.bind_assoc]
    congr 1
    funext x
    obtain ⟨r1, u⟩ := x
    show Aeneas.Std.bind (Result.ok r1) (fun r => Result.ok (r, self)) = Result.ok (r1, self)
    exact Aeneas.Std.bind_ok _ _
  | Break residual => rfl

/-- The SDK-boundary shape of a verifier runtime: the runtime call is `invoke` with an empty
return-data cell, and the (unit) runtime state is unchanged. -/
def VRBoundary (vr : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (invoke : InvocationSemantics) : Prop :=
  ∀ (st : Unit) (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo),
    vr.invoke_for_return_data_v1 st ix infos = (do let r ← invoke ix infos none; ok (r, st))

/-- The adopted SDK boundary row gives the Solana runtime the boundary shape. -/
theorem solanaSpec_boundary (invoke : InvocationSemantics)
    (h : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke) :
    VRBoundary solanaSpec.vr invoke := by
  intro st ix infos
  show pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
    st ix infos = _
  unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1
  rw [h ix infos]

/-- The verifier CPI semantics of world `H`: the oracle runtime's answer (it ignores the input cell). -/
def oracleInvoke (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) : InvocationSemantics :=
  fun ix infos _ => do
    let x ← (AspisE2E.NativeJoin.oracleVerifierRuntime dc lc H).invoke_for_return_data_v1 () ix infos
    ok x.1

/-- The oracle runtime has the boundary shape outright (no premise). -/
theorem oracleSpec_boundary (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) :
    VRBoundary (oracleSpec dc lc H).vr (oracleInvoke dc lc H) := by
  intro st ix infos
  cases st
  show (AspisE2E.NativeJoin.oracleVerifierRuntime dc lc H).invoke_for_return_data_v1 () ix infos = _
  unfold oracleInvoke
  simp only [Aeneas.Std.bind_assoc, bind_ok]
  conv_lhs => rw [← Aeneas.Std.bind_pure ((AspisE2E.NativeJoin.oracleVerifierRuntime dc lc H).invoke_for_return_data_v1 () ix infos)]

/-- The identity post-state of a verifier CPI that writes no account. -/
def idVerifierPost : InvocationPostState := fun _ _ before => before

/-- The frame row `poolInvokeFrame` holds for every invocation semantics at the identity post-state. -/
theorem idVerifierPost_frame (invoke : InvocationSemantics) :
    AspisContracts.RuntimeCpi.poolInvokeFrame invoke idVerifierPost :=
  fun _ _ _ _ _ _ _ _ => rfl

#print axioms oracleSpec_host
#print axioms solanaSpec_boundary
#print axioms oracleSpec_boundary

end AspisE2E.PortH
