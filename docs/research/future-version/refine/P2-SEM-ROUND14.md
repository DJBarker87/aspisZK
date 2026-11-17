# P2-SEM round 14 — Rust-level bound with library contracts only

Status: target not yet established.

## Scope and exact claims

Read /Users/dominic/ZK/AGENTS.md completely, including security sections 1–8. Merged origin/future-version `06d695b69597d2e82492eaf282aa66f6d68ec093`, then origin/aspis/p2-semb-20261116 `96b0acff111ea7451a7f0e5a24651b2bd4816da8`; launch-parent revision `3b518a9b7109e3cc2e45a3c06cbebe1c412cc462`. Refreshed and merged origin/future-version `9b06dfc8d7f1fdfe32c50f5687ed0bb695d58058` after compilation. All 905 local refinement closure source hashes remain unchanged after that merge, so no redundant compile was run.

New module only: `lean/refine/AspisStage2TransportOCALib.lean`. No existing Lean, model, Rust, emission or Aeneas library source was edited.

| Theorem (AspisRefine.Stage2) | File:line | Exact claim |
|---|---|---|
| rust_failure_bound_oca_lib_ctx | AspisStage2TransportOCALib.lean:32 | Original oracle-dependent EntryContext Rust failure-mass bound, with the SEM-B fact proved and only six library contracts retained. |
| rust_failure_bound_oca_lib | AspisStage2TransportOCALib.lean:49 | The identical fixed-EntryContext specialization. |
| deployed_acceptance_oca_lib | AspisStage2TransportOCALib.lean:66 | Actual stage2_owned acceptance produces a RustAccepts input with ModelAccepts or the unchanged Bad alternative. |

These are composed conditional source/model security transport theorems, rather than just local helper or model theorems. They discharge the remaining SEM-B implementation hypothesis from the round-13 interface by the actual proved `AspisRefine.Semantic.SemBFact_evaluate_with_selectors` (AspisSemBEvaluate.lean:13). Each proof passes it DIRECTLY as the corresponding `_seven` theorem's hypothesis:

```lean
(fun _ sp _ lambda chi cl cc =>
  SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
```

The kernel checks the exact family, with the original pub/sp quantifiers and canonicality domains, without an intervening assumed endpoint. No hypothesis containing the requested conclusion is introduced. The producer already uses the retained arrayMap contract. The theorem works for every sp, so ignoring the public-semantic-success witness is valid.

The event, carriers, quantifiers, decoder/extractor, query budget, and context extension remain those of `_seven`. Both probability RHS expressions were mechanically compared as raw text against `_seven` and are byte-identical:

```lean
BinCombinedMerkleCollision.kappa (Q+1111) +
  ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
    1/(2:ℚ)^126 + 1/(2:ℚ)^454
```

## Complete remaining parameters and hypotheses

The full source and #check below are authoritative. D and X retain their original LiteralByteProtocol.Decoder and Extractor carriers; P/Q, ctx/c, g and H retain their original carriers. The six remaining contract hypotheses are exactly:

- ContractNe: AspisContracts.CoreArraySliceOps.sliceArrayNe — existing CoreArraySliceOps HM-D inequality behavior.
- ContractMap: AspisContracts.CoreArraySliceOps.arrayMap — existing CoreArraySliceOps HM-D sequential FnMut array-map behavior; also supplies the proved SEM-B producer.
- ContractAny: AspisContracts.CoreIteratorAny.chunksExactU8 — existing restricted chunksExactU8 iterator contract, CoreIteratorAny; no stronger general any premise.
- ContractUnwrap: AspisContracts.CoreOptionResultCombinators.unwrapOrElse — existing HM-C result combinator contract.
- ContractReserve: AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact — existing returned-vector preservation contract on Ok and Err; no allocation-success premise.
- ContractClone: AspisContracts.TrustedStd.rangeClone — existing TrustedStd Range<usize> clone identity contract (trust-map data row 8 / file line 9). Pinned rustc 923c95cdf core/src/ops/range.rs:83–93 derives Clone over start/end; usize clones identically; source SHA256 5d791bd2ee8997e93ac72c35db831815d9acbb7aed05cd1539799b7677a13d20. Retained from `_seven`, with no addition this round.

The two bounds additionally retain exactly hq: ∀ H, (eval H P).1.length ≤ Q. The deployed theorem alone retains RuntimeSha256Value.digest H, identifying the runtime SHA256 value with dig H. Its accepted premise is the original triggering execution event, not a source-correctness assumption. No hq is added to that pointwise implication. No SemBFact, hsem, canonicality, PlatformWord64 or other new public premise remains. These hypotheses are precisely those authorized by the brief. Contract definitions and their existing pinned-source citations are reused unchanged.

The result does not prove the six library contracts or deployed digest identification, remove the Bad alternative, establish a collision-free runtime, establish all release-artifact obligations, or establish the 100-bit target. The source-refinement SEM-B obligation is discharged here; the remaining trust-contract validation and coherent release closure remain separate work.

## Validation and evidence

Environment: OLD Lean 4.36.0-rc2, corrected bind objects ahead of env/x6, Pool objects excluded, no X20. Ran `bash W/p0/env/check_env.sh` before compile and again when gathering evidence, exit 0, all four pinned source hashes passed. TypesExternal/FunsExternal hashes were checked against round 13's declaration map and are unchanged (ENVIRONMENT.json).

The smallest changed module compiled first and only once. HOLD was checked absent immediately before launch. The exact argv, full LEAN_PATH, source revision/hash, admission reservation, cgroup limits, stdout/stderr, elapsed time, peak RSS and swaps are preserved in COMPILES.json. Command: `FV_CAP_G=8 bash W/fv_slot.sh P2-SEM-r14-lib-1 240 env LEAN_PATH=<recorded full path> /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/sem/objs/AspisStage2TransportOCALib.olean W/p0/sem/src/AspisStage2TransportOCALib.lean`.

| Attempt | Target | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---|---:|---:|
| P2-SEM-r14-lib-1 | AspisStage2TransportOCALib.lean | 0 | 0:05.37 | 4644172 | 0 |

MemoryHigh 6442450944, MemoryMax 8589934592, MemorySwapMax 0; no memory events, no cap change. Admission: 8 existing scopes, summed MemoryMax 35433480192 bytes, MemAvailable 56050393088 bytes, load 9. One lane scope only. Lane footprint remains under 3 GB (ENVIRONMENT.json).

Source SHA256: `001cbd5091e83519fd592d0a3d2933ae7f341176f9a485fef908f698c58b698d`.

DEPENDENCIES.json records all 905 local refinement modules, selected/resolved objects and object hashes, source hashes and matching host source candidates. All objects exist and every source hash matches. Cached unchanged dependencies, including the proved SEM-B producer, were reused by reference. No object tree was copied. This is a focused compile, not a coherent release rebuild. No unchanged frozen-manifest, runtime, adversarial, SBF or package-wide regression was repeated for this wrapper-only change.

The same successful compile emits the full checks and sole new axioms audit, plus `_seven` audits for an in-run baseline. AXIOMS.json lists every external with its pinned declaration and trust row, retaining the unchanged map revision/hash from round 13. Only propext, Classical.choice, Quot.sound and pinned emission external constants occur. No custom axiom, sorryAx, ofReduceBool or prohibited proof mechanism occurs.

## Externals diff against `_seven`

| New theorem | Baseline | Added externals | Removed externals |
|---|---|---|---|
| rust_failure_bound_oca_lib_ctx | rust_failure_bound_oca_seven_ctx | none | none |
| rust_failure_bound_oca_lib | rust_failure_bound_oca_seven | none | none |
| deployed_acceptance_oca_lib | deployed_acceptance_oca_seven | none | none |

IDENTICAL for each pair, verified by parsing the current successful compile's #print axioms, stripping universe annotations, comparing sets, and checking agreement with the round-13 recorded sets. Complete lists and trust-row mappings are in AXIOMS.json; full raw output follows. The producer introduces no new external.

## Full new source and theorem statements

```lean
import AspisStage2TransportOCASeven
import AspisSemBEvaluate

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Join
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD

open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal

variable (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
variable
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)

include D X ContractNe ContractMap ContractAny
  ContractUnwrap ContractReserve ContractClone

/-- Rust-level transport with the proved semantic evaluation fact and library contracts. -/
theorem rust_failure_bound_oca_lib_ctx (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (ctx : (Bytes → State) → EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        (ctx (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  rust_failure_bound_oca_seven_ctx D X
    (fun _ sp _ lambda chi cl cc =>
      SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone P Q hq ctx g

/-- Rust-level transport with the proved semantic evaluation fact and library contracts. -/
theorem rust_failure_bound_oca_lib (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (c : EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        c D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  rust_failure_bound_oca_seven D X
    (fun _ sp _ lambda chi cl cc =>
      SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone P Q hq c g

/-- Rust-level transport with the proved semantic evaluation fact and library contracts. -/
theorem deployed_acceptance_oca_lib (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ input, RustAccepts c H input ∧
      (Transport.ModelAccepts D H input ∨ Bad D X c H input) :=
  deployed_acceptance_oca_seven D X
    (fun _ sp _ lambda chi cl cc =>
      SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone c H runtime accepted

set_option pp.universes true
set_option pp.fullNames true
#check @rust_failure_bound_oca_lib_ctx
#print axioms rust_failure_bound_oca_lib_ctx
#check @rust_failure_bound_oca_lib
#print axioms rust_failure_bound_oca_lib
#check @deployed_acceptance_oca_lib
#print axioms deployed_acceptance_oca_lib
#print axioms rust_failure_bound_oca_seven_ctx
#print axioms rust_failure_bound_oca_seven
#print axioms deployed_acceptance_oca_seven
end AspisRefine.Stage2
end
```

## Full #check and #print axioms output

```text
AspisRefine.Stage2.rust_failure_bound_oca_lib_ctx : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
      AspisContracts.CoreIteratorAny.chunksExactU8 →
        AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
          AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
            AspisContracts.TrustedStd.rangeClone →
              ∀ (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
                (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0} (List.length.{0} (AspisV8R19.MemoizedProgramLaw.eval H P).1) Q) →
                  ∀
                    (ctx :
                      (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) →
                        AspisRefine.Stage2.EntryContext)
                    (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0}
                      (HAdd.hAdd.{0, 0, 0}
                        (AspisV8R19.OracleResampling.mean.{0} fun H =>
                          AspisRefine.Transport.rustFailureMass AspisRefine.Stage2.RustAccepts
                            (ctx
                              (AspisRefine.Extension.extendWith
                                (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g))
                            D P
                            (AspisRefine.Extension.extendWith
                              (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g))
                        (AspisR1.QueryScanModelFailure.failureProbability (HPow.hPow.{0, 0, 0} 2 18)))
                      (HAdd.hAdd.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0}
                          (HAdd.hAdd.{0, 0, 0} (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q 1111))
                            (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑Q) AspisPerStep.RowStarts.capMax)
                              AspisRowStarts40.verifierCharge40))
                          (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                        (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))
'AspisRefine.Stage2.rust_failure_bound_oca_lib_ctx' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 alloc.collections.TryReserveError,
 core.hint.black_box.{u_1},
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 core.array.Array.map.{u_1, u_2, u_3},
 core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 core.slice.Slice.first.{u_1},
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Stage2.rust_failure_bound_oca_lib : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
      AspisContracts.CoreIteratorAny.chunksExactU8 →
        AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
          AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
            AspisContracts.TrustedStd.rangeClone →
              ∀ (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
                (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0} (List.length.{0} (AspisV8R19.MemoizedProgramLaw.eval H P).1) Q) →
                  ∀ (c : AspisRefine.Stage2.EntryContext)
                    (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0}
                      (HAdd.hAdd.{0, 0, 0}
                        (AspisV8R19.OracleResampling.mean.{0} fun H =>
                          AspisRefine.Transport.rustFailureMass AspisRefine.Stage2.RustAccepts c D P
                            (AspisRefine.Extension.extendWith
                              (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g))
                        (AspisR1.QueryScanModelFailure.failureProbability (HPow.hPow.{0, 0, 0} 2 18)))
                      (HAdd.hAdd.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0}
                          (HAdd.hAdd.{0, 0, 0} (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q 1111))
                            (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑Q) AspisPerStep.RowStarts.capMax)
                              AspisRowStarts40.verifierCharge40))
                          (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                        (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))
'AspisRefine.Stage2.rust_failure_bound_oca_lib' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 alloc.collections.TryReserveError,
 core.hint.black_box.{u_1},
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 core.array.Array.map.{u_1, u_2, u_3},
 core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 core.slice.Slice.first.{u_1},
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Stage2.deployed_acceptance_oca_lib : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
      AspisContracts.CoreIteratorAny.chunksExactU8 →
        AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
          AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
            AspisContracts.TrustedStd.rangeClone →
              ∀ (c : AspisRefine.Stage2.EntryContext)
                (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                AspisContracts.RuntimeSha256Value.digest H →
                  (∃ out,
                      Eq.{1} (AspisX1.r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot)
                        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} out))) →
                    ∃ input,
                      AspisRefine.Stage2.RustAccepts c H input ∧
                        (AspisRefine.Transport.ModelAccepts D H input ∨ AspisRefine.Stage2.Bad D X c H input)
'AspisRefine.Stage2.deployed_acceptance_oca_lib' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 alloc.collections.TryReserveError,
 core.hint.black_box.{u_1},
 solana_hash.Hash.to_bytes,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 core.array.Array.map.{u_1, u_2, u_3},
 core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 core.slice.Slice.first.{u_1},
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
'AspisRefine.Stage2.rust_failure_bound_oca_seven_ctx' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 alloc.collections.TryReserveError,
 core.hint.black_box.{u_1},
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 core.array.Array.map.{u_1, u_2, u_3},
 core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 core.slice.Slice.first.{u_1},
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
'AspisRefine.Stage2.rust_failure_bound_oca_seven' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 alloc.collections.TryReserveError,
 core.hint.black_box.{u_1},
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 core.array.Array.map.{u_1, u_2, u_3},
 core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 core.slice.Slice.first.{u_1},
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
'AspisRefine.Stage2.deployed_acceptance_oca_seven' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 alloc.collections.TryReserveError,
 core.hint.black_box.{u_1},
 solana_hash.Hash.to_bytes,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 core.array.Array.map.{u_1, u_2, u_3},
 core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 core.slice.Slice.first.{u_1},
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
```

Status: target not yet established.

## Closing landing review and handoff

Proof/evidence commit: `3bc2139b28f`. Ran `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py 3bc2139b28f origin/future-version` from `/Users/dominic/ZK/.worktrees/future-version`: exit 0, trial merged tree `1fb0024f97e9`, 8 additions inside the permitted directories; 1/1 new Lean module has a clean exit-0 compile and bind-first evidence. No missing source hash, forbidden construct, raised limit, co-author line or trial-merge conflict. Largest blob 762123 bytes. LANDING.json records the review.

Handoff: proved rust_failure_bound_oca_lib_ctx (AspisStage2TransportOCALib.lean:32), rust_failure_bound_oca_lib (:49), deployed_acceptance_oca_lib (:66), passing the actual proved SEM-B selector-evaluation theorem directly to `_seven`. Remaining parameters are D/X, the six unchanged library contracts, hq on the bounds, and the deployed-only runtime digest identification, alongside original data and acceptance-event binders. Both bound RHS expressions are textually unchanged and all external sets are identical to `_seven`. Validation ran one capped focused module compile, complete #check/#print axioms and external-set audit, environment/source checks, and landing review; unchanged source-matching cached dependencies were reused. Remaining blocker: validation of the retained library/runtime contracts and coherent release-artifact/security closure. Next deliverable: integrate this library-contract-only transport into the lead's final closure and resolve the retained trust boundary.

Status: target not yet established.

## Lead review of round 14 (zk-11, 17 November 2026)

Accepted. This is the MILESTONE of the Rust-level soundness bound. AspisStage2TransportOCALib.lean: rust_failure_bound_oca_lib(_ctx) and deployed_acceptance_oca_lib instantiate _seven's SemBFact hypothesis DIRECTLY by the proved SemBFact_evaluate_with_selectors (`fun _ sp _ lambda chi cl cc => SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc`), so the kernel checks the match. The parameters are exactly D, X, ContractNe, ContractMap, ContractAny, ContractUnwrap, ContractReserve, ContractClone and hq (plus RuntimeSha256Value.digest in the deployed form). The statement is textually _seven_ctx's (kappa(Q+1111) + (Q·capMax + verifierCharge40) + 2^-126 + 2^-454), and the external set is identical to _seven's. review_landing.py at 45cef787d79: 1/1 clean.
Claim, exactly: for every prover program P with at most Q digest queries, the deployed stage-2 entry's extraction-failure mass is bounded by bound40P, modulo six named library contracts (each a trust row) and the model's decoder/extractor parameters; the deployed form also assumes RuntimeSha256Value.digest (the random-oracle row). This is a model-to-Rust refinement theorem on the environment of record. It is NOT yet a release result. Still owed: the committed-tree replay (REBUILD-X20), the per-submission accounting of verifier work (owner decision D4/S3), the accepted-run witness, the payment join, and redirect resistance as a separate property.
Status: target not yet established.
