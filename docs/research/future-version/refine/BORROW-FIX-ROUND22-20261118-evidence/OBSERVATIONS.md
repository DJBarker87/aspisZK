# Finite observations and occurrence rows

`Obs22` is the literal finite conjunction in AspisWithdrawObservations22.lean:33. Its nested `ObsPrepare21`, `ObsLayout20`, `ObsSigned21`, `ObsWrites21`, `ObsRegistry22`, `ObsVerifierClones22` and `ObsVerifierCall22` specify full arguments and full results, including release/back functions. They are primitive external observations, not successful Aspis helpers. The independent check is `ObsConsistent21 ∧ AllocationConsistent22` on the exact `FullImages22` and `VerifiedImage21` selected by `relative_whole_and_consistent22c`.

| Source sites | Finite arguments and selected results | Adopted row |
|---|---|---|
| load, marker, Token plan, registry, write lengths | borrow/deref role list `[0,1,2,2,3,4,11,12,13,4,7,8,2,3,4]`; each borrow returns `(Ok (g i),r i)` and each guard reads that role's SAME image | S2TrustedSdkBorrow; own carried cell |
| key conversion sites | all 17 account keys, Pool key, registry-program key, and zero constructor; bytes selected before Closed and Obs, with exact inverse constructors and as_ref bytes | SdkTypeModels; adopted address-to-bytes totality, owner item 12 |
| master/checkpoint/lane/page | four stored-bump CREATEs to roles 0,1,2,3; page role3 includes its repeated address check | SdkAddressDerivation |
| vault and authority | vault stored-bump CREATE to12; authority FIND to14 with exact hint; implied bump-extended CREATE to14 | SdkAddressDerivation |
| registry and entry | FIND at `RegistrySeeds21 master` and `EntrySeeds21 master profile release`, registry program; results `(a7.key,rb)` and `(a8.key,eb)`; implied full CREATEs agree | SdkAddressDerivation |
| marker hash | `MarkerHashInput21` with domain/master/canonical zero nullifier slices → supplied hash; SAME hash → supplied digest | RuntimeSha256Value; SdkTypeModels |
| marker seed | packed 32-byte ASCII seed slice → UTF8 Ok identical slice; `(a0.key,seed,Pool)` create_with_seed → a4.key | TrustedStd; SdkAddressDerivation |
| marker rent | `(rent,lamports(a4),208)` → true; a4 lamports → same balance | RuntimeRent; S2TrustedSdkBorrow |
| branch metadata | a14 data_is_empty → true; loader, Token, System and native-loader constants → supplied fixed keys; System repeats identically | S2TrustedSdkBorrow; SdkConstant |
| verifier clones | `[10,0,1,2,7,8,16,9]` → SAME info plus its complete back function | S2TrustedSdkBorrow |
| ONE verifier call/read | `(VerifierInstruction18 a dispatch,VerifierInfos18 a)` → `ok (Ok (some (a9.key,Vec resultImage)))`; instruction program is registry-selected a9, instruction data is dispatch request bytes, seven ordered metas are read-only | RuntimeCpi + RuntimeReturnData |
| returned-buffer allocation | `(Global,Vec resultImage)` → exact same byte slice; 792 bytes from the plain result encoder | AllocatorABICompilerSourceToELF + TrustedStd |
| Token clones | `[12,11,13,14,15]` → SAME info and back function | S2TrustedSdkBorrow |
| ONE signed Token call | `(Plan21.instruction,Settlement18,SignedSeeds18,0,2)` → displayed vault/destination copies; only data projection is used; balances 1→0 and 0→1 | RuntimeCpi + S2TrustedSdkBorrow; SPL-LEGACY-EXEC21 |
| four terminal writes | lane2 `[0,768)`; page3 root `[128,160)`; page3 filled `[56,58)` from2 to3; marker4 `[0,208)`; exact encoder payloads → Ok unit | AccountWriteBoundary |
| all supplied metadata | each role0…16: data_len → own-image length; data_is_empty → own-image emptiness; lamports → same supplied lamport-cell function | S2TrustedSdkBorrow |
| root depth | runtime_stack_height →1; separate transaction-level constant →1 | RuntimeStackHeight; SdkConstant |
| Pool return | set_return_data at SAME resultImage → unit | RuntimeReturnData |

The Option-U64 row is derived behaviour, not an extra successful helper observation: both reached comparisons have arguments `(some 2,some 2)` and return true. Owner item14 adopts precisely that row. The std None-map used during dispatch is defined code and proved directly, not an observation.

The finite check is established before the `Obs22` implication. Equal arguments require equal complete results. Repeated lane, page and marker borrows reuse the same guards and release functions; all own-cell assignments agree. The explicit injective data and guard domains are the supplied shape justified by owner item13. The 19-entry key table checks aliases, inverse constructors, zero compatibility and common as_ref content. Eight CREATE families and three FIND families have distinct literal seed heads; their programs, appended bumps and returned roles align. UTF8 preserves the literal ASCII seed; allocation preserves the exact returned bytes. Metadata families and constants refer to their own declarations; two stack singleton tables are not combined as one function.

The constructed root has one read-only verifier child, then the signed Token child, then four writes. `witness_sites22` proves the readonly frame, signed copy-data row, Token amount row, and every write row at these exact occurrences. Its Token frame uses `unpassedAccountsAt18`: every key absent from the passed instruction METAS remains unchanged. The signed child changes only vault12/destination13; arbitrary background accounts are preserved. `witness_runtime22` proves the reached root and successful-call census. Neither the verifier's internal execution nor its reasons for returning those bytes are assumed.

The check proves finite functionality and the displayed cross-call relations. It does not prove deployed occurrence, PDA/hash values, allocation success, or an interpretation of every unobserved SDK call. Those successes remain the listed observations. No additional candidate row is used.
