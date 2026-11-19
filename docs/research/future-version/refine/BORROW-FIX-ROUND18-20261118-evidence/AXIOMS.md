# Round 18 axiom audit

All literal outputs are in COMPILES.json. The full inherited row mapping is [round 17 AXIOMS.md](../BORROW-FIX-ROUND17-20261118-evidence/AXIOMS.md). Additional printed pinned declarations are mapped below. Appearance in a conservative statement closure is distinct from a reached call.


| Additional pinned declaration | Trust row |
|---|---|
| `account_write.invoke_for_return_data_v1` | RuntimeCpi + RuntimeReturnData; the named boundary clears return data, invokes once, then returns that call's program/data. |
| `alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd; the recorded shrink/reallocation boundary. |
| `core.bool.Bool.then_some`, `core.option.Option.as_ref`, `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators, HM-C, Pool map rows 8, 10 and 12. |
| `core.str.converts.from_utf8`, `core.str.error.Utf8Error` | TrustedStd, Pool map rows 19 and 71. |
| `solana_hash.Hash`, `solana_hash.Hash.to_bytes` | SdkTypeModels; the hashv/to-bytes composition is the RuntimeSha256Value boundary. |
| `solana_program.program.set_return_data` | RuntimeReturnData, Pool map row 33. |
| `solana_pubkey.Pubkey.create_with_seed` | SdkAddressDerivation; seed-length and illegal-owner rejection remain part of its domain. |
| `solana_sha256_hasher.hashv` | RuntimeSha256Value, Pool map row 50. |
| `solana_system_interface.instruction.allocate_with_seed`, `assign_with_seed`, `create_account_with_seed` | SdkInstructionBuilders. These enter the generic runtime closure; the selected program-owned-marker branch reaches none of them. |

The map is `evidence/aspis-extraction-20261112/effects-audit/inputs/ASPIS-POOL-EXTERNALS-TRUST-MAP-80a44547ef4.tsv`, with the boundary additions in the trust rows at research `3dbb6b35d88`. The declarations are from the installed pinned TypesExternal/FunsExternal sources, including the shared key carrier. No non-emission axiom is present in a final clean result. Logical axioms are `propext`, `Classical.choice`, `Quot.sound`.

Row quotations: CoreOptionResultCombinators, “are the Rust core/alloc semantics of those items at the extraction toolchain”; TrustedStd, pinned Rust semantics; RuntimeReturnData, “contract is the SBF runtime's”; SdkAddressDerivation, “compute the address as SHA-256 of the stated bytes”; SdkInstructionBuilders, “produce the stated instruction bytes and metas, or abort on allocation failure”. The new Option-U64 equality proposition is explicit in NextLaneRowGoal18 only. It is not added to Fixed10, the withdrawal antecedent, or a completed witness, and no additional totality adoption is inferred.
