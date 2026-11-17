# P2-SEM round 13 — seven-endpoint instantiation

Status: target not yet established.

## Scope and exact claims

Merged origin/future-version `6d7305b6f34bcc1d0a01cb1c2bc3d78dce5720f7` first; merge/launch-parent revision `0a15476905735b41288011ad30412ec0d9f84315`. The first post-compile origin refresh had the same tip; the later closing refresh is recorded below. OLD Lean 4.36.0-rc2 verifier environment, with corrected bind objects before env/x6; no X20 environment is used. Read /Users/dominic/ZK/AGENTS.md in full. Existing source, model, Rust, emission and Aeneas libraries are unchanged.

New module: `lean/refine/AspisStage2TransportOCASeven.lean`.

| Theorem (namespace AspisRefine.Stage2) | Source line | Claim |
|---|---:|---|
| rust_failure_bound_oca_seven_ctx | 43 | Six-endpoint oracle-dependent-context failure bound with hsem instantiated by Messages.hsem_with_library_digest. |
| rust_failure_bound_oca_seven | 61 | Identical fixed-entry-context specialization of the six-endpoint failure bound. |
| deployed_acceptance_oca_seven | 79 | Actual deployed acceptance gives an actual byte-preserving RustAccepts image and ModelAccepts or the unchanged all-three-tree Bad alternative. |

These are conditional composed source/model security transport theorems. They do not prove the remaining SEM-B implementation fact, the library contracts, the runtime digest identification, a collision-free runtime, or complete security/release-artifact closure. No model or failure event changes. The two probability RHS expressions are verbatim the landed bound40P RHS:

```lean
BinCombinedMerkleCollision.kappa (Q+1111) +
  ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
    1/(2:ℚ)^126 + 1/(2:ℚ)^454
```

## Hypotheses and before/after audit

Before: rust_failure_bound_oca_six_ctx / rust_failure_bound_oca_six / deployed_acceptance_oca_six take the entire universally quantified hsem family and five library contracts. After: the family is proved using hsem_with_library_digest; its public digest fact is already instantiated. No opaque hsem or endpoint premise remains.

Every remaining assumption is explicitly authorized by this round's brief:

- `SemBFact_evaluate_with_selectors`: exact round-12 shape, universally quantified over public input to instantiate the original uniform hsem family. For each `sp` with actual `r0.Public.semantic pub = .ok sp`, canonical lambda/chi, canonical 16-element a, h1, and canonical high/low selectors, it produces actual `compositionCopySource` success, canonical residual/active and the exact `copyEvaluateWithSelectors` / `copyActiveLiteral` identities. This is an open source-refinement obligation, not a cryptographic assumption. Its type is written directly, not packed into a new definition or structure. See the complete source and #check output below.
- `ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe`: existing array/slice inequality contract, trust map HM-D.
- `ContractMap : AspisContracts.CoreArraySliceOps.arrayMap`: existing array map contract, HM-D.
- `ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8`: exactly the landed restricted iterator contract, CoreIteratorAny; no stronger general any contract.
- `ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse`: existing result combinator contract, HM-C.
- `ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact`: existing returned-vector preservation contract, on either Ok or Err; no allocation-success premise.
- `ContractClone : AspisContracts.TrustedStd.rangeClone`: ADDITION relative to six endpoints, already required by the proved semantic endpoint. Verifier trust map data row 8 (file line 9), TrustedStd. The existing contract cites pinned rustc 923c95cdf range.rs:83–93: derived Clone preserves Range<usize>'s start/end. No new contract or trust assumption is invented here.
- `hq : ∀ H, (eval H P).1.length ≤ Q`: original query-budget precondition on the two bounds only.
- `runtime : AspisContracts.RuntimeSha256Value.digest H`: deployed theorem only; identifies the actual digest with dig H.

`D`, `X`, `P`, `Q`, `ctx`/`c`, `g` and `H` retain the original carriers and quantifiers. The deployed theorem's `accepted` is its original triggering execution event. It is not an additional endpoint or correctness assumption. There is no hq premise on this pointwise deployed implication. No PlatformWord64 premise is introduced.

The final merged origin contains no proved implementation declaration for SemBFact_evaluate_with_selectors; searches find only the retained hypothesis/consumers. Thus the conditional extra fully instantiated form requested if that fact lands is not available in this run. The next deliverable is to instantiate this exact uniform fact after its producer lands.

## Validation and environment

`bash W/p0/env/check_env.sh` exited 0 before compilation and again when collecting evidence; all four pinned verifier/pool source hashes passed. The Pool objects remain off LEAN_PATH. Every compile launch checked `test ! -e W/p0/HOLD` and used a new attempt through `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 240 env LEAN_PATH=... lean -j1 -M7000 -DElab.async=false -o ... AspisStage2TransportOCASeven.lean`. Every receipt records the full argv, source revision/hash, full LEAN_PATH, exit, wall, peak RSS, swaps, admission reservation and explicit cgroup limits (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0). Only one lane scope ran at a time.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps | Outcome |
|---|---:|---|---:|---:|---|
| P2-SEM-r13-seven-1 | 1 | 0:00.95 | 1483416 | 0 | Missing CollisionModelLog object path; no theorem checked. |
| P2-SEM-r13-seven-2 | 1 | 0:01.04 | 1500992 | 0 | Missing chunksExactU8 contract due to overlay directory shadowing; no theorem checked. |
| P2-SEM-r13-seven-3 | 1 | 0:01.04 | 1525628 | 0 | Missing tryReserveExact contract due to overlay directory shadowing; no theorem checked. |
| P2-SEM-r13-seven-4 | 1 | 0:05.01 | 4619496 | 0 | All three proof terms checked; unsupported pp.width pretty-printer option made the module fail. |
| P2-SEM-r13-seven-5 | 0 | 0:05.37 | 4628880 | 0 | Final source: all three proofs, full checks and axioms audit pass. |

The final path extends round 12 by the existing OLD coll/geom object directories. Two missing contract objects are referenced by symlinks under the lane overlay. The first-bind AspisDigTransport source predates the landed `transport_ctx` addition; the overlay references the dig object's source-identical landed version instead. This retains corrected bind before env/x6 without shadowing the later context theorem. No source/object tree is copied or removed. No memory failure or cap increase occurred.

DEPENDENCIES.json records the complete 821-module local refinement import closure: all objects exist, every selected module has a matching source SHA256; resolved object paths and object hashes are retained. Source candidates are explicitly recorded; for symlinks the resolved object identifies the referenced lane. Unchanged dependencies are reused by reference. This is a focused compile with cached dependencies, not a coherent release rebuild. The final module compile also performs the sole successful final #check/#print axioms audit. No package-wide, full frozen-manifest, runtime, adversarial or SBF replay was repeated for this wrapper-only change.

Evidence: COMPILES.json retains every failed and successful attempt, FINAL.json selects only the final clean hash, CHECKS.log gives the complete printer output without truncation, DEPENDENCIES.json inventories reused source/object hashes, and AXIOMS.json lists every printed external with its pinned declaration and trust row. The only axioms are propext, Classical.choice, Quot.sound and pinned TypesExternal/FunsExternal constants; there is no custom axiom or forbidden reduction mechanism. Public opaque constants appearing in entry/runtime expressions remain the pre-existing trust boundary, and no new behavior of them is asserted without a contract.

## Full new source / theorem statements

```lean
import AspisStage2TransportOCASix
import AspisSemanticHsemDigest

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
    (SemBFact_evaluate_with_selectors : ∀ (pub : Join.Public) (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)

include D X SemBFact_evaluate_with_selectors ContractNe ContractMap ContractAny
  ContractUnwrap ContractReserve ContractClone

/-- Seven endpoint families instantiated with the library-backed semantic digest. -/
theorem rust_failure_bound_oca_seven_ctx (P : Prover) (Q : Nat)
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
  rust_failure_bound_oca_six_ctx D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (SemBFact_evaluate_with_selectors pub))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve P Q hq ctx g

/-- Seven endpoint families instantiated with the library-backed semantic digest. -/
theorem rust_failure_bound_oca_seven (P : Prover) (Q : Nat)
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
  rust_failure_bound_oca_six D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (SemBFact_evaluate_with_selectors pub))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve P Q hq c g

/-- Seven endpoint families instantiated with the library-backed semantic digest. -/
theorem deployed_acceptance_oca_seven (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ input, RustAccepts c H input ∧
      (Transport.ModelAccepts D H input ∨ Bad D X c H input) :=
  deployed_acceptance_oca_six D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (SemBFact_evaluate_with_selectors pub))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve c H runtime accepted

set_option pp.universes true
set_option pp.fullNames true
#check @rust_failure_bound_oca_seven_ctx
#print axioms rust_failure_bound_oca_seven_ctx
#check @rust_failure_bound_oca_seven
#print axioms rust_failure_bound_oca_seven
#check @deployed_acceptance_oca_seven
#print axioms deployed_acceptance_oca_seven
end AspisRefine.Stage2
end
```

## Full #check and #print axioms output

```text
AspisRefine.Stage2.rust_failure_bound_oca_seven_ctx : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  (∀ (pub : AspisRefine.Join.Public)
      (sp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic),
      Eq.{1} (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub)
          (Aeneas.Std.Result.ok.{0} sp) →
        ∀ (lambda chi : AspisX1.aspis_core.field.QM31),
          AspisRefine.CanonQM31 lambda →
            AspisRefine.CanonQM31 chi →
              ∀ (a : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 16#usize) (h1 : AspisX1.aspis_core.field.QM31)
                (s : AspisRefine.Semantic.Selectors),
                (∀ (j : Fin ↑16#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt a j)) →
                  AspisRefine.CanonQM31 h1 →
                    (∀ (j : Fin ↑64#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.high j)) →
                      (∀ (j : Fin ↑16#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.low j)) →
                        ∃ copy,
                          Eq.{1} (AspisRefine.Semantic.compositionCopySource sp a h1 lambda chi s)
                              (Aeneas.Std.Result.ok.{0} copy) ∧
                            AspisRefine.CanonQM31 copy.residual ∧
                              AspisRefine.CanonQM31 copy.active ∧
                                Eq.{1} (AspisRefine.absQM31 copy.residual)
                                    (R0P.copyEvaluateWithSelectors
                                        (fun j => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt a j))
                                        (AspisRefine.absQM31 h1) (AspisRefine.Semantic.absSelectors s)
                                        (AspisRefine.absQM31 lambda) (AspisRefine.absQM31 chi)
                                        (↑sp.transition.live_snapshot.next_pair_index)
                                        (AspisRefine.Semantic.absVariant sp.variant)).1 ∧
                                  Eq.{1} (AspisRefine.absQM31 copy.active)
                                    (R0P.copyActiveLiteral (AspisRefine.Semantic.absSelectors s))) →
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
AspisRefine.Stage2.rust_failure_bound_oca_seven : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  (∀ (pub : AspisRefine.Join.Public)
      (sp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic),
      Eq.{1} (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub)
          (Aeneas.Std.Result.ok.{0} sp) →
        ∀ (lambda chi : AspisX1.aspis_core.field.QM31),
          AspisRefine.CanonQM31 lambda →
            AspisRefine.CanonQM31 chi →
              ∀ (a : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 16#usize) (h1 : AspisX1.aspis_core.field.QM31)
                (s : AspisRefine.Semantic.Selectors),
                (∀ (j : Fin ↑16#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt a j)) →
                  AspisRefine.CanonQM31 h1 →
                    (∀ (j : Fin ↑64#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.high j)) →
                      (∀ (j : Fin ↑16#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.low j)) →
                        ∃ copy,
                          Eq.{1} (AspisRefine.Semantic.compositionCopySource sp a h1 lambda chi s)
                              (Aeneas.Std.Result.ok.{0} copy) ∧
                            AspisRefine.CanonQM31 copy.residual ∧
                              AspisRefine.CanonQM31 copy.active ∧
                                Eq.{1} (AspisRefine.absQM31 copy.residual)
                                    (R0P.copyEvaluateWithSelectors
                                        (fun j => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt a j))
                                        (AspisRefine.absQM31 h1) (AspisRefine.Semantic.absSelectors s)
                                        (AspisRefine.absQM31 lambda) (AspisRefine.absQM31 chi)
                                        (↑sp.transition.live_snapshot.next_pair_index)
                                        (AspisRefine.Semantic.absVariant sp.variant)).1 ∧
                                  Eq.{1} (AspisRefine.absQM31 copy.active)
                                    (R0P.copyActiveLiteral (AspisRefine.Semantic.absSelectors s))) →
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
AspisRefine.Stage2.deployed_acceptance_oca_seven : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  (∀ (pub : AspisRefine.Join.Public)
      (sp : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic),
      Eq.{1} (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub)
          (Aeneas.Std.Result.ok.{0} sp) →
        ∀ (lambda chi : AspisX1.aspis_core.field.QM31),
          AspisRefine.CanonQM31 lambda →
            AspisRefine.CanonQM31 chi →
              ∀ (a : Aeneas.Std.Array.{0} AspisX1.aspis_core.field.QM31 16#usize) (h1 : AspisX1.aspis_core.field.QM31)
                (s : AspisRefine.Semantic.Selectors),
                (∀ (j : Fin ↑16#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt a j)) →
                  AspisRefine.CanonQM31 h1 →
                    (∀ (j : Fin ↑64#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.high j)) →
                      (∀ (j : Fin ↑16#usize), AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.low j)) →
                        ∃ copy,
                          Eq.{1} (AspisRefine.Semantic.compositionCopySource sp a h1 lambda chi s)
                              (Aeneas.Std.Result.ok.{0} copy) ∧
                            AspisRefine.CanonQM31 copy.residual ∧
                              AspisRefine.CanonQM31 copy.active ∧
                                Eq.{1} (AspisRefine.absQM31 copy.residual)
                                    (R0P.copyEvaluateWithSelectors
                                        (fun j => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt a j))
                                        (AspisRefine.absQM31 h1) (AspisRefine.Semantic.absSelectors s)
                                        (AspisRefine.absQM31 lambda) (AspisRefine.absQM31 chi)
                                        (↑sp.transition.live_snapshot.next_pair_index)
                                        (AspisRefine.Semantic.absVariant sp.variant)).1 ∧
                                  Eq.{1} (AspisRefine.absQM31 copy.active)
                                    (R0P.copyActiveLiteral (AspisRefine.Semantic.absSelectors s))) →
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
                        Eq.{1}
                          (AspisX1.r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot)
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} out))) →
                      ∃ input,
                        AspisRefine.Stage2.RustAccepts c H input ∧
                          (AspisRefine.Transport.ModelAccepts D H input ∨ AspisRefine.Stage2.Bad D X c H input)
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

## Closing landing review

Proof/evidence commit: `ae4d2de23080055797073b2983f755cefcd83ce7`. Ran `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py ae4d2de2308 origin/future-version` from `/Users/dominic/ZK/.worktrees/future-version`: exit 0, trial merged tree `a55b45c3f152`. Seven additions, all inside permitted directories; 1/1 Lean file has clean final exit-0 and bind-first evidence, no missing hash, no forbidden construct, no raised limit, no co-author line, no trial merge conflict. Largest blob: 841,089 bytes. The evidence histogram includes the retained failed printer-option attempt; only the final clean source hash is accepted.

The closing refresh observed and merged origin/future-version `fbc50bc4f99b8301c6c3bcb9195a05975d5a4e4e` (RR-LEAN round 14). None of its changed files intersects the recorded 821-module dependency closure; the compiled source and dependency hashes are unchanged. No redundant compilation was run. It adds no SEM-B selector-evaluation producer, so the exact fact remains an explicit hypothesis and no library-only form is claimed.

Handoff: the three requested seven-endpoint theorems are proved, with exact bound40P RHS and exact remaining semantic fact, six library contracts, bound query-budget guard, and deployed-only runtime digest identification. Full statements, checks, axioms and compile receipts are recorded above and in companion artifacts. Unchanged OLD dependencies were reused by reference. Remaining blocker: exact SEM-B copy-evaluation source refinement; next deliverable: instantiate that producer when landed, then continue release-artifact closure.

Status: target not yet established.

## Lead review of round 13 (zk-11, 17 November 2026)

Accepted. AspisStage2TransportOCASeven.lean: rust_failure_bound_oca_seven(_ctx) and deployed_acceptance_oca_seven pass Messages.hsem_with_library_digest DIRECTLY as the hsem argument of the landed six-endpoint theorems, so the kernel checks the match. The remaining parameters are exactly D, X, SemBFact_evaluate_with_selectors (universally quantified source fact), ContractNe, ContractMap, ContractAny, ContractUnwrap, ContractReserve, ContractClone (the ADDITION, TrustedStd rangeClone), hq, and RuntimeSha256Value.digest only for the deployed form. The RHS is textually that of _six (kappa(Q+1111) + (Q·capMax + verifierCharge40) + 2^-126 + 2^-454).
Externals diff (lead check, from the #print axioms of deployed_acceptance_oca_six in P3-JOIN-R18-STATEMENTS.txt against _seven here): IDENTICAL external sets, nothing added and nothing removed. core.ops.range.Range.Insts.CoreCloneClone.clone was already reached by _six. rangeClone is a new contract hypothesis on an already-reached external, not a new external. review_landing.py at c23cdddd615: 1/1 clean and bind-first.
Next: instantiate SemBFact_evaluate_with_selectors when P2-SEM-B lands it, giving the bound with library contracts only.
Status: target not yet established.
