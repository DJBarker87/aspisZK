import AspisBlitzRustNV5Entry
import AspisBlitzRustNV1NoBad

/-! Step 3 of JOB nv5: main non-vacuity theorem `rust_verifier_nonvacuous` (and its
abstract-`d` form `rust_verifier_nonvacuous_of`), proving
`∃ c H input, RustAccepts c H input ∧ rustVerdict H c = true`
through `AspisBlitzRustClean.rustVerdict_true_of_model_accepted` with all 11 codecs,
statement validation, account checks, registry authentication, and `validate_asq8`
completely proved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Semantic
open AspisR1 OraclePortStoredExperimentC4
open FS FS2 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustConvW14 AspisBlitzRustConvW15
open AspisBlitzRustBad AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
attribute [local instance] Classical.propDecidable

private theorem nvData_pool_nonzero : (bytes32Of nvData.pool).val ≠ List.replicate 32 0#u8 := by
  intro h; have := congrArg List.head? h
  simp [nvData, nvPoolBytes, bytes32Of, u8Of] at this

private theorem nvData_domain_nonzero : (bytes32Of nvData.domain).val ≠ List.replicate 32 0#u8 := by
  intro h; have := congrArg List.head? h
  simp [nvData, nvDomainBytes, bytes32Of, u8Of] at this

private theorem nvData_destination_nonzero :
    (bytes32Of nvData.destination).val ≠ List.replicate 32 0#u8 := by
  intro h; have := congrArg List.head? h
  simp [nvData, nvDestBytes, bytes32Of, u8Of] at this

private theorem nvCheckpointAcct_nonzero_final :
    nvCheckpointAcct.val ≠ List.replicate 32 0#u8 := by
  intro h; have := congrArg List.head? h
  simp [nvCheckpointAcct, bytes32Of, u8Of] at this

private theorem nvLaneAcct_nonzero_final :
    nvLaneAcct.val ≠ List.replicate 32 0#u8 := by
  intro h; have := congrArg List.head? h
  simp [nvLaneAcct, bytes32Of, u8Of] at this

/-- Non-vacuity theorem on any `d : HonestSpend.Data` with nonzero `pool`, `domain`,
`destination`, `ckpt`, and `lane` 32-byte identifiers. -/
theorem rust_verifier_nonvacuous_of
    (D : LiteralByteProtocol.Decoder)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hAlloc : VerifierSevenAllocsOK)
    (hBox : ClaimsBoxOK)
    (hOptEq : OptionSliceU8EqPositive)
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8)
    (hckpt : ckpt.val ≠ List.replicate 32 0#u8)
    (hlane : lane.val ≠ List.replicate 32 0#u8)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (hpoolId : poolId.val ≠ List.replicate 32 0#u8)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (hIds : ProgramIdsPositive poolId regId)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositiveOf d ckpt lane verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositiveOf d pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hStd : ∀ (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256),
      EntryStdOpaquePositive
        (nvWireAccountsOf d verifier_program pool_program registry_program regId keys
          bMaster bReg bEntry bCkpt bLane n0 n1 n2)
        (nvOwnedAccount (keys 0) verifier_program 56503#usize
          (nvAcc0VecOf d (nvAfterstateWireOf d) n0 n1 n2))) :
    ∃ (c : EntryContext) (H : Bytes → State) (input : Input),
      RustAccepts c H input ∧ rustVerdict H c = true := by
  obtain ⟨n0, n1, n2, hmodel⟩ := nv_model_accepted D d
  let c := nvWireCtxOf d verifier_program pool_program registry_program poolId regId keys
    bMaster bReg bEntry bCkpt bLane n0 n1 n2
  refine ⟨c, HonestCausalSchedule.H, nvInput d n0 n1 n2, ?_⟩
  exact rustVerdict_true_of_model_accepted D ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone hAlloc hBox c HonestCausalSchedule.H (nvInput d n0 n1 n2)
    (nv_entryImage ContractNe d ckpt lane hpool hdom hdest hckpt hlane
      verifier_program pool_program registry_program asset_mint poolId regId hpoolId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2 hOptEq hIds hEq hBytes hPda (hStd n0 n1 n2))
    (nv_entryTransitionConsistent ContractNe ContractMap d ckpt lane hpool hdom hdest hckpt hlane
      verifier_program pool_program registry_program asset_mint poolId regId hpoolId keys
      bMaster bReg bEntry bCkpt bLane n0 n1 n2 hOptEq hIds hEq hBytes hPda (hStd n0 n1 n2))
    (nv_not_bad D d c n0 n1 n2)
    (nv_not_circlePointsCoincide d n0 n1 n2)
    hmodel

/-- Main non-vacuity theorem instantiated at `d := nvData`: existence of a concrete
entry context `c`, causal oracle `H`, and model input `input` accepted by the emitted
Rust verifier (`RustAccepts c H input ∧ rustVerdict H c = true`). -/
theorem rust_verifier_nonvacuous
    (D : LiteralByteProtocol.Decoder)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hAlloc : VerifierSevenAllocsOK)
    (hBox : ClaimsBoxOK)
    (hOptEq : OptionSliceU8EqPositive)
    (verifier_program pool_program registry_program asset_mint : solana_pubkey.Pubkey)
    (poolId regId : Array U8 32#usize)
    (hpoolId : poolId.val ≠ List.replicate 32 0#u8)
    (keys : Fin 7 → solana_pubkey.Pubkey)
    (bMaster bReg bEntry bCkpt bLane : U8)
    (hIds : ProgramIdsPositive poolId regId)
    (hEq : PubkeyEqPositive verifier_program pool_program registry_program keys)
    (hBytes : PubkeyBytesPositive verifier_program pool_program registry_program asset_mint
      poolId regId keys)
    (hPda : PubkeyPdaPositive pool_program registry_program keys bMaster bReg bEntry bCkpt bLane)
    (hStd : ∀ (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256),
      EntryStdOpaquePositive
        (nvWireAccountsOf nvData verifier_program pool_program registry_program regId keys
          bMaster bReg bEntry bCkpt bLane n0 n1 n2)
        (nvOwnedAccount (keys 0) verifier_program 56503#usize
          (nvAcc0VecOf nvData (nvAfterstateWireOf nvData) n0 n1 n2))) :
    ∃ (c : EntryContext) (H : Bytes → State) (input : Input),
      RustAccepts c H input ∧ rustVerdict H c = true :=
  rust_verifier_nonvacuous_of D ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone hAlloc hBox hOptEq nvData nvCheckpointAcct nvLaneAcct
    nvData_pool_nonzero nvData_domain_nonzero nvData_destination_nonzero
    nvCheckpointAcct_nonzero_final nvLaneAcct_nonzero_final
    verifier_program pool_program registry_program asset_mint poolId regId hpoolId keys
    bMaster bReg bEntry bCkpt bLane hIds hEq hBytes hPda hStd

#check @rust_verifier_nonvacuous_of
#check @rust_verifier_nonvacuous
#print axioms rust_verifier_nonvacuous_of
#print axioms rust_verifier_nonvacuous
end AspisBlitzRustNV
end
