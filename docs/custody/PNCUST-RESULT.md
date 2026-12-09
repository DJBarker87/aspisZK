SEALED (phase 1 custody/completeness root): 144/398 in-scope modules green and sealed in OFFLOADS/pn-custody-20261208/objects (SHA256SUMS sha256 ce2819583b1033798976973fe8eef1046a59e739b14d09efb362e866533f0d5b; 16/185 fund-v3 + 128/213 completeness; 0 shared/sound-only/privacy-only on path); 254/398 in-scope modules stopped on uncompiled cross-lane edges (169 fund-v3 in a 71-round lane-level alternation with sound-only; 85 completeness on uncompiled privacy/shared edges); VERDICT=PINNEXT_ENVIRONMENT_OK; STALE_CROSS_ROOT_EDGES=0; MULTI_ROOT_MODULES=0; 0 sorry; 0 new axioms.

TARGET: pin-next 20261208; Rust 61f7a4126a5; prover build QUICK only; ProverAspis/Funs.lean sha256 7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef; ProverAspis/Funs.olean sha256 prefix 624b0516845d1b51; AspisX1/Funs.olean prefix 2b07e937b9aba7db; AspisX2/Funs.olean prefix 5dc6a8bd9b81ba95; WrapD/Funs.olean prefix caf4e1be10254be7; claims are about the 32-bit (wasm32) page build.

# gm-pncust2 Report (`codex/pn-custody-20261208`)

## 1. Sealed Object Root & Cross-Lane Findings

- **Sealed custody root**: `OFFLOADS/pn-custody-20261208/objects` (**144** `.olean` files, `SHA256SUMS` sha256 `ce2819583b1033798976973fe8eef1046a59e739b14d09efb362e866533f0d5b`).
- **Soundness sealed root consumed (read-only)**: `OFFLOADS/pn-sound-20261208/objects` (**1,114** `.olean` files, `SHA256SUMS` sha256 `73fd1746ae46de0f4bfb10e8500d61a5d97d5276b5265c256e1d18b29444be46`), placed on `paths.txt` after our root and before the 4 base roots.
- **Duplicate cleanup before run 2**:
  - Deleted **521** soundness-owned duplicates from `OFFLOADS/pn-custody-20261208/objects` (456 `shared` + 65 `sound-only`).
  - Deleted **10** stale dependents (`AspisFeeSettlementV2, AspisPoolDepositUnit, AspisPoolInstructionFrame, AspisPoolLayoutChecks, AspisPoolValueUnit, AspisPoolWithdrawalIdentity, AspisPoolWithdrawalPlan, AspisPoolWithdrawalSettle, AspisPoolWriteKeyDisjoint, AspisTerminalFeeV2`) and recompiled all in-scope ones against `pn-sound-20261208/objects`.
  - Parked **97** `privacy-only` objects off-path in `OFFLOADS/pn-custody-20261208/privacy-only-parked/objects` (preserved and recorded; **0** `privacy-only` objects on path).
- **Cross-lane alternation (lane-level cycle between `fund-v3` and `sound-only`)**:
  - The Lean import graph is a DAG (0 module-level cycles), **but** the 896 uncompiled Pool refinement modules (`185 fund-v3` + `711 sound-only`, excluding the 12 dropped contracts) form a **71-round lane-level alternation** (`fund-v3` -> `sound-only` -> `fund-v3` -> ...):
    - **Round 1 (`fund-v3`, DONE & SEALED)**: all **16** compilable `fund-v3` modules compiled green against `pn-sound-20261208/objects`.
    - **Round 2 (`sound-only`, NEXT)**: our sealed root immediately unblocks **3** `sound-only` leaf modules (`AspisPoolDepositUnit` <- `AspisPoolValueUnit`, `AspisPoolSeedCreationTrace` <- `AspisPoolMarkerCreationCalls`, `AspisPoolWithdrawalPlan` <- `AspisPoolValueUnit`), opening a band of **8** `sound-only` modules before Round 3 (`+4 fund-v3`), Round 4 (`+1 sound-only`), ..., through Round 71 (`+2 fund-v3`).
    - **Implication**: Separate alternating lane seals would require 71 sequential handoffs; the remaining 880 Pool refinement modules (`169 fund-v3` + `711 sound-only`) should be repaired together in one combined Pool-refinement pass (or merged ownership).
- **Lean 4 `LEAN_PATH` `contracts/` directory-shadowing hazard**:
  - `OFFLOADS/pn-custody-20261208/objects/contracts/` contains 1 file (`NativeSolRuntimeBoundaryV2.olean`), while `OFFLOADS/pn-sound-20261208/objects/contracts/` contains 49 files.
  - Lean 4's `findOLean` resolves any `contracts.*` module solely from the **first** `LEAN_PATH` root containing a `contracts/` subdirectory. Stacking `pn-custody/objects` before `pn-sound/objects` shadows all 49 soundness `contracts.*` modules (and stacking `pn-sound/objects` before `pn-custody/objects` shadows `contracts.NativeSolRuntimeBoundaryV2` and later `contracts.RuntimeCpi_children28`).
  - During this run, the 36 `pn-sound`-backed in-scope modules were compiled with `objects/contracts/NativeSolRuntimeBoundaryV2.olean` temporarily parked off-path and restored immediately afterward. Any downstream consumer that imports both halves of `contracts.*` simultaneously must merge them into one hard-linked root.

## 2. Sealed In-Scope Modules (144 total)

### `fund-v3` (16 / 185)
`AspisNativeDepositLayer1`, `AspisNativeEntrypoints`, `AspisNativeSeqSolvency`, `AspisNativeTerminalEntrypoints`, `AspisNativeVaultInvariant`, `AspisNativeWithdrawFeeSatisfier`, `AspisNativeWithdrawLayer1`, `AspisPoolLayoutChecks`, `AspisPoolMarkerCreationCalls`, `AspisPoolSettlementPath`, `AspisPoolTerminalPlan`, `AspisPoolValueUnit`, `AspisPoolWithdrawalSettle`, `AspisPoolWriteKeyDisjoint`, `AspisV2CarrierFixtures`, `contracts.NativeSolRuntimeBoundaryV2`

### `completeness` (128 / 213)
`AspisCompleteV2ArithCompose`, `AspisCompleteV2ArithHelper`, `AspisCompleteV2ArithNonVacuous`, `AspisCompleteV2ArithNonVacuousGeneral`, `AspisCompleteV2ArithSumcheck`, `AspisCompleteV2ArithTerminal`, `AspisCompleteV2ColumnDegree`, `AspisCompleteV2Guard3Chart`, `AspisCompleteV2Guard3Degree`, `AspisCompleteV2GuardAudit`, `AspisCompleteV2GuardEarly`, `AspisCompleteV2GuardEarly2`, `AspisCompleteV2GuardEarly3`, `AspisHonestAppendTraceG`, `AspisHonestAppendTraceT`, `AspisHonestCopyHelper`, `AspisHonestCopyHelperG`, `AspisHonestCopyHelperT`, `AspisHonestDigestBindingsG`, `AspisHonestDigestBindingsT`, `AspisHonestFoldedPadded`, `AspisHonestHelperArithW2`, `AspisHonestHelperSumW2`, `AspisHonestLibraW6`, `AspisHonestLinkedTraceG`, `AspisHonestLinkedTraceT`, `AspisHonestMaskReads`, `AspisHonestMaskedW1`, `AspisHonestMaskedWideW4`, `AspisHonestMerkleSlotW5`, `AspisHonestMerkleWireW5`, `AspisHonestPackedW10`, `AspisHonestPlacedClosureG`, `AspisHonestPlacedClosureT`, `AspisHonestPlacedCopiesG`, `AspisHonestPlacedCopiesT`, `AspisHonestPlacedFamiliesG`, `AspisHonestPlacedFamiliesT`, `AspisHonestPlacedHashCopiesG`, `AspisHonestPlacedHashCopiesT`, `AspisHonestPlacedRegistryG`, `AspisHonestPlacedRegistryT`, `AspisHonestPlacedScheduleG`, `AspisHonestPlacedScheduleT`, `AspisHonestRegistryPathsG`, `AspisHonestRegistryPathsT`, `AspisHonestRegistryPrefixG`, `AspisHonestRegistryPrefixT`, `AspisHonestRustSumcheckW6`, `AspisHonestSemanticEndpointW4`, `AspisHonestSemanticW4`, `AspisHonestSpendFeeW16`, `AspisHonestSpendG`, `AspisHonestSpendT`, `AspisHonestValueTraceFeeW16`, `AspisHonestWalletHonest`, `AspisHonestWideTransportW1X`, `AspisHonestWideW1X`, `AspisRefusalG4aCertG34`, `AspisRefusalG4bCertG35`, `AspisRefusalG4dB0V1KG36`, `AspisRefusalG4dCOwn0G36`, `AspisRefusalG4dCOwn1G36`, `AspisRefusalG4dCOwn2G36`, `AspisRefusalG4dEvalCoreG36`, `AspisRefusalG4dEvalR0G36`, `AspisRefusalG4dEvalR1G36`, `AspisRefusalG4dEvalR2G36`, `AspisRefusalG4dEvalR3G36`, `AspisRefusalG4dEvalY0G36`, `AspisRefusalG4dEvalY1G36`, `AspisRefusalG4dLU0G36`, `AspisRefusalG4dLU1G36`, `AspisRefusalG4dLU2G36`, `AspisRefusalG4dLU3G36`, `AspisRefusalG4dLU4G36`, `AspisRefusalG4dLU5G36`, `AspisRefusalG4dMasksG36`, `AspisRefusalG4dR0G36`, `AspisRefusalG4dR1G36`, `AspisRefusalG4dSOwnG36`, `AspisRefusalG4dST0_0G36`, `AspisRefusalG4dST0_1G36`, `AspisRefusalG4dST0_2G36`, `AspisRefusalG4dST0_3G36`, `AspisRefusalG4dST0_4G36`, `AspisRefusalG4dST1_0G36`, `AspisRefusalG4dST1_1G36`, `AspisRefusalG4dST1_2G36`, `AspisRefusalG4dST1_3G36`, `AspisRefusalG4dST1_4G36`, `AspisRefusalG4dTablesG36`, `AspisRefusalG4dUG36`, `AspisRefusalG4dY0G36`, `AspisRefusalG4dY1G36`, `AspisRefusalGenericG33`, `AspisRefusalGenericG34`, `AspisRefusalGuard3A0G36`, `AspisRefusalGuard3A1G36`, `AspisRefusalGuard3CovTreeG36`, `AspisRefusalGuard3EvalA0G36`, `AspisRefusalGuard3EvalA1G36`, `AspisRefusalGuard3EvalAHelperG36`, `AspisRefusalGuard3EvalCoreG36`, `AspisRefusalGuard3LU0G36`, `AspisRefusalGuard3LU1G36`, `AspisRefusalGuard3LU2G36`, `AspisRefusalGuard3LU3G36`, `AspisRefusalGuard3LU4G36`, `AspisRefusalGuard3LU5G36`, `AspisRefusalGuard3LU6G36`, `AspisRefusalGuard3LU7G36`, `AspisRefusalGuard3MasksG36`, `AspisRefusalGuard3RWG36`, `AspisRefusalGuard3S0G36`, `AspisRefusalGuard3S1G36`, `AspisRefusalGuard3S2G36`, `AspisRefusalGuard3S3G36`, `AspisRefusalGuard3S4G36`, `AspisRefusalGuard3UG36`, `AspisRefusalPackedCoreG36`, `AspisRefusalPackedLUCoreG36`, `AspisRefusalQRingG35`, `AspisRefusalRankGenericG34`, `AspisRefusalTailCertG35`, `AspisRefusalTailGenericG35`, `AspisRefusalTraceCertG35`, `AspisRefusalTraceGenericG35`

## 3. Blocked In-Scope Modules and Exact Stopping Edges (254 total)

### `completeness` blocked (85 / 213)
All 85 blocked `completeness` modules stop on 10 uncompiled out-of-scope modules (`AspisRRKS14Decision [shared]`, `AspisRRKS23Auth [shared]`, `QuickRealSatisfier [privacy-only]`, `CompilerRowBindEntry32b [privacy-quick-override]`, `CompilerRowCarryLate30 [privacy-only]`, `CompilerRowOccTwo27 [privacy-only]`, `CompilerRowPoseidonAlg2_25 [privacy-only]`, `CompilerRowPoseidonStmtEmpty29 [privacy-only]`, `CompilerRowPoseidonWriter29e [privacy-only]`, `CompilerRowValueEntry22 [privacy-only]`).

| Module | Stopping Edge(s) into Uncompiled Modules |
|---|---|
| `AspisCompleteV2Refusal` | `via AspisCompleteV2Row8 -> AspisRRKS23Auth[shared]` |
| `AspisCompleteV2Row8` | `via AspisCompleteV2Statement -> AspisRRKS23Auth[shared]` |
| `AspisCompleteV2Statement` | `direct: AspisRRKS23Auth[shared]` |
| `AspisHonestActiveW10` | `via AspisHonestHelperColumnW8 -> AspisRRKS23Auth[shared]` |
| `AspisHonestAuthRunW5` | `via AspisHonestFrontW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestCausalProgsW17` | `via AspisHonestOpeningCausalW15, AspisHonestProviderW15 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestComposeW11` | `via AspisHonestTransitionW11 -> AspisRRKS23Auth[shared]` |
| `AspisHonestComposeW8` | `via AspisHonestHelperColumnW8, AspisHonestMaskRefinesW8 -> AspisRRKS23Auth[shared]` |
| `AspisHonestComposeW9` | `via AspisHonestActiveW10, AspisHonestComposeW8 -> AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteAttemptW17` | `via AspisCompleteV2Refusal, AspisHonestCausalProgsW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteCausalSpecW17` | `via AspisHonestConcreteCausalW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteCausalW17` | `via AspisHonestConcreteAttemptW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteFullCompleteG32` | `direct: QuickRealSatisfier[privacy-only]` |
| `AspisHonestConcreteFullCoreG32` | `via AspisHonestConcreteAttemptW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteFullProviderG32` | `via AspisHonestConcreteFullCoreG32, AspisHonestConcretePrefixW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteFullSpecG32` | `via AspisHonestConcreteFullProviderG32, AspisHonestConcretePhase3W17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase1W17` | `via AspisHonestConcreteCausalSpecW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase2aW17` | `via AspisHonestConcretePhase1W17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase2bW17` | `via AspisHonestConcretePhase2aW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase3EvalW17` | `via AspisHonestConcretePhase3MidW17, AspisHonestConcretePhase3Pre33W17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase3MidW17` | `via AspisHonestConcretePhase3PrepW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase3Pre33W17` | `via AspisHonestConcretePhase3PrepW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase3PrepW17` | `via AspisHonestConcreteReconstructW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePhase3W17` | `via AspisHonestConcretePhase3EvalW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcretePrefixW17` | `via AspisHonestConcreteSoundW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteProviderW17` | `via AspisHonestConcretePrefixW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteReconstructW17` | `via AspisHonestConcretePhase2bW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestConcreteSoundW17` | `via AspisHonestConcreteAttemptW17 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestExistsW5` | `via AspisHonestRunW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestExplicitAcceptW17` | `via AspisHonestCausalProgsW17, AspisHonestOpeningCausalW15 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestFieldsW5` | `via AspisHonestTranscriptW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestFinalRowsW5` | `via AspisHonestFieldsW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestFrontCausalW13` | `via AspisHonestAuthRunW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestFrontW5` | `via AspisHonestExistsW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestHelperColumnW8` | `via AspisHonestIdentifyW6 -> AspisRRKS23Auth[shared]` |
| `AspisHonestIdentifyW6` | `via AspisHonestRunW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestMaskRefinesW8` | `via AspisHonestTerminalW7 -> AspisRRKS23Auth[shared]` |
| `AspisHonestMatchW9` | `via AspisHonestComposeW8 -> AspisRRKS23Auth[shared]` |
| `AspisHonestNodeMerkleW14` | `direct: AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestNonVacuityW12` | `via AspisHonestOpeningRustW12, AspisHonestPayloadW10 -> AspisRRKS23Auth[shared]` |
| `AspisHonestNonVacuousW5` | `via AspisHonestFrontW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestOpeningCausalW13` | `via AspisHonestFrontCausalW13, AspisHonestNonVacuityW12 -> AspisRRKS23Auth[shared]` |
| `AspisHonestOpeningCausalW14` | `via AspisHonestNodeMerkleW14, AspisHonestOpeningCausalW13 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestOpeningCausalW15` | `via AspisHonestOpeningCausalW14 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestOpeningReadW5` | `via AspisHonestSemanticReadW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestOpeningRustW12` | `via AspisHonestOpeningW10 -> AspisRRKS23Auth[shared]` |
| `AspisHonestOpeningW10` | `via AspisHonestComposeW9 -> AspisRRKS23Auth[shared]` |
| `AspisHonestPayloadW10` | `via AspisHonestComposeW9 -> AspisRRKS23Auth[shared]` |
| `AspisHonestPointClaimsW7` | `via AspisHonestIdentifyW6 -> AspisRRKS23Auth[shared]` |
| `AspisHonestProviderW15` | `via AspisCompleteV2Statement, AspisHonestOpeningCausalW15 -> AspisRRKS14Decision[shared], AspisRRKS23Auth[shared]` |
| `AspisHonestPublicW10` | `via AspisHonestTerminalTotalW10, AspisHonestWallet64W7 -> AspisRRKS23Auth[shared]` |
| `AspisHonestPublicW12` | `via AspisHonestComposeW11 -> AspisRRKS23Auth[shared]` |
| `AspisHonestPublicWitnessW14` | `via AspisHonestPublicW12 -> AspisRRKS23Auth[shared]` |
| `AspisHonestRunW5` | `via AspisHonestOpeningReadW5, AspisHonestStoredW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestSemanticReadW5` | `via AspisHonestFinalRowsW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestStoredW5` | `via AspisHonestFinalRowsW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestTerminalTotalW10` | `via AspisHonestTerminalW7 -> AspisRRKS23Auth[shared]` |
| `AspisHonestTerminalW7` | `via AspisHonestPointClaimsW7 -> AspisRRKS23Auth[shared]` |
| `AspisHonestTranscriptW5` | `via AspisCompleteV2Row8 -> AspisRRKS23Auth[shared]` |
| `AspisHonestTransitionW11` | `via AspisHonestComposeW9, AspisHonestPublicW10 -> AspisRRKS23Auth[shared]` |
| `AspisHonestWallet64W7` | `via AspisHonestNonVacuousW5 -> AspisRRKS23Auth[shared]` |
| `AspisHonestWalletScopeW10` | `via AspisHonestWallet64W7 -> AspisRRKS23Auth[shared]` |
| `AspisHonestWalletW11` | `via AspisHonestWalletScopeW10 -> AspisRRKS23Auth[shared]` |
| `AspisRefusalBoundG33` | `direct: QuickRealSatisfier[privacy-only]` |
| `AspisRefusalFinalG36` | `via AspisRefusalG4dCloseG36, AspisRefusalGuard3CloseG36 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalG4aG34` | `via AspisRefusalRealG34 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalG4bG35` | `via AspisRefusalG4aG34, AspisRefusalRaw112G35 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalG4dCloseG36` | `via AspisRefusalG4dPolyG36 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalG4dGenericG36` | `via AspisRefusalG4bG35 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalG4dPolyG36` | `via AspisRefusalG4dGenericG36, AspisRefusalPackedGenericG36 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalGuard3CloseG36` | `via AspisRefusalGuard3G35, AspisRefusalPackedGenericG36 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalGuard3G35` | `via AspisRefusalTailG35 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalPackedGenericG36` | `via AspisRefusalRaw112G35 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalRaw112G35` | `via AspisRefusalG4aG34 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalRealG34` | `direct: QuickRealSatisfier[privacy-only]` |
| `AspisRefusalTailG35` | `via AspisRefusalTailPolyG35 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalTailPolyG35` | `via AspisRefusalTraceG35 -> QuickRealSatisfier[privacy-only]` |
| `AspisRefusalTraceG35` | `via AspisRefusalG4bG35 -> QuickRealSatisfier[privacy-only]` |
| `G37Append` | `direct: CompilerRowCarryLate30[privacy-only]` |
| `G37CompilerChecks` | `direct: CompilerRowValueEntry22[privacy-only]` |
| `G37Poseidon` | `direct: CompilerRowPoseidonAlg2_25[privacy-only], CompilerRowPoseidonStmtEmpty29[privacy-only]` |
| `G37PublicWire` | `direct: CompilerRowBindEntry32b[privacy-quick-override]` |
| `G37Sponge` | `direct: CompilerRowOccTwo27[privacy-only], CompilerRowPoseidonWriter29e[privacy-only]` |
| `G37WalletLink` | `direct: CompilerRowBindEntry32b[privacy-quick-override]` |
| `G37WalletLinkNamed` | `via G37WalletLink -> AspisRRKS23Auth[shared], CompilerRowBindEntry32b[privacy-quick-override], CompilerRowCarryLate30[privacy-only], CompilerRowOccTwo27[privacy-only], CompilerRowPoseidonAlg2_25[privacy-only] (+3 more)` |

### `fund-v3` blocked (169 / 185)
All 169 blocked `fund-v3` modules stop on uncompiled `sound-only` modules inside the 71-round `fund-v3` <-> `sound-only` alternation (plus `AspisDepositLayer1Statement10` also imports 4 dropped `contracts.*` modules: `CoreArraySliceOps_poolSliceArrayNe`, `CoreOptionResultCombinators_poolDeposit10`, `CoreOptionResultCombinators_poolIsOkAnd`, `CoreOptionResultCombinators_poolResultOk`, awaiting kind-3 repair once its `sound-only` dependencies are compiled).

| Module | Stopping Edge(s) into Uncompiled Modules |
|---|---|
| `AspisCombinedTerminal30` | `direct: AspisCombinedHost30[sound-only]` |
| `AspisDepositExecution14` | `direct: AspisDepositLoadWrite13[sound-only]` |
| `AspisDepositFresh26` | `direct: AspisDepositAdmission18[sound-only], AspisDepositLayer1Statement16[sound-only], contracts.RuntimeCpi_poolSystem[sound-only]` |
| `AspisDepositJointInterface10` | `direct: AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only]` |
| `AspisDepositLayer1Statement10` | `direct: AspisVaultPoolScope9[sound-only], EntryOwnerX21[sound-only], contracts.EntryData[sound-only], contracts.EntryLamports[sound-only] (+3 more); dropped: contracts.CoreArraySliceOps_poolSliceArrayNe, contracts.CoreOptionResultCombinators_poolDeposit10, contracts.CoreOptionResultCombinators_poolIsOkAnd, contracts.CoreOptionResultCombinators_poolResultOk` |
| `AspisDepositPageFrontier13` | `direct: AspisDepositLoadRelative13[sound-only]` |
| `AspisDepositPlan14` | `direct: AspisDepositTokenImages14[sound-only], AspisDepositUnique14[sound-only]` |
| `AspisDepositSatisfier10` | `via AspisDepositWire10 -> AspisDepositPlan10[sound-only], AspisPoolDepositUnit[sound-only]` |
| `AspisDepositSelect14` | `direct: AspisDepositLoad14[sound-only]` |
| `AspisDepositSettle14` | `via AspisDepositPlan14 -> AspisDepositTokenImages14[sound-only], AspisDepositUnique14[sound-only]` |
| `AspisDepositSites16` | `direct: AspisDepositWriteEnvironment12[sound-only]` |
| `AspisDepositStages16` | `direct: AspisDepositDepth16[sound-only]` |
| `AspisDepositToken16` | `direct: AspisPoolDepositUnit[sound-only]` |
| `AspisDepositVault16` | `via AspisDepositStages16 -> AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only], AspisDepositDepth16[sound-only] (+6 more)` |
| `AspisDepositWire10` | `direct: AspisDepositPlan10[sound-only], AspisPoolDepositUnit[sound-only]` |
| `AspisFeeComplete32` | `direct: AspisFeeAntecedent32[sound-only], AspisFeeObservations32[sound-only], AspisPoolHashRequestDecode2[sound-only], AspisWithdrawObservations22[sound-only] (+1 more)` |
| `AspisFeeConfig8` | `via AspisFeeFold33, AspisVariant8 -> AspisMarkerCreationFold32[sound-only], AspisParseReplace[sound-only], AspisPoolCopiedDeltaPhysical[sound-only] (+7 more)` |
| `AspisFeeFold33` | `direct: AspisPoolInstructionFrame[sound-only]` |
| `AspisFeeHandler32` | `direct: AspisFeeVerify32[sound-only]` |
| `AspisFeeL1Bounds30` | `direct: AspisWithdrawWriteBounds24[sound-only]` |
| `AspisFeeL1Defs30` | `direct: AspisWithdrawLayer1Statement25[sound-only]` |
| `AspisFeeL1Fields30` | `direct: AspisWithdrawAddresses24[sound-only], AspisWithdrawValues24[sound-only]` |
| `AspisFeeL1Source30` | `direct: AspisFeeL1Reduce30[sound-only], AspisWithdrawSourceDispatch24[sound-only]` |
| `AspisFeeL1Statement30` | `direct: AspisFeeL1Physical30[sound-only], AspisWithdrawLayer1Statement25[sound-only]` |
| `AspisFeeL1Values30` | `via AspisFeeL1Source30 -> AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only], AspisDepositDepth16[sound-only] (+12 more)` |
| `AspisFeePrefix32` | `direct: AspisFeeAccounts32[sound-only], AspisPoolHashRequestDecode2[sound-only]` |
| `AspisFeePrepare32` | `direct: AspisWithdrawUnique20[sound-only]` |
| `AspisFeeSettle32` | `via AspisFeeToken32 -> AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only], AspisDepositDepth16[sound-only] (+21 more)` |
| `AspisFeeSettlementV2` | `via AspisTerminalFeeV2 -> AspisPoolWithdrawalIdentity[sound-only]` |
| `AspisFeeToken32` | `direct: AspisFeeL1Reduce30[sound-only]` |
| `AspisFeeWeak49` | `via AspisFeeL1Statement30, AspisWeak24_49 -> AspisFeeL1Physical30[sound-only], AspisFrozenVault49[sound-only], AspisWithdrawCpiFrame24[sound-only] (+2 more)` |
| `AspisFeeWorld32` | `via AspisFeeHandler32, AspisWithdrawPhysical22 -> AspisFeeVerify32[sound-only], AspisPoolHashRequestDecode2[sound-only], AspisWithdrawLoad22[sound-only] (+2 more)` |
| `AspisGenesisPlan28` | `via AspisGenesisPrepare28 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisGenesisPrepare28` | `via AspisGenesisSelect28 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisGenesisSelect28` | `direct: AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisGenesisSites29` | `direct: AspisGenesisWrite29[sound-only]` |
| `AspisGenesisStages28` | `via AspisGenesisPlan28 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisGenesisStages29` | `direct: AspisDepositAdmission17[sound-only], AspisGenesisAntecedent28[sound-only]` |
| `AspisGenesisSysClauses38` | `direct: AspisRolloverFrames30[sound-only]` |
| `AspisGenesisSysExtras38` | `direct: AspisGenesisSysAntecedent38[sound-only]` |
| `AspisGenesisSysExtras40` | `direct: AspisGenesisSysAntecedent39[sound-only], AspisGenesisSysSatisfier38[sound-only], AspisGenesisSysSites39[sound-only], AspisGenesisSysStatement40[sound-only]` |
| `AspisGenesisSysJoint38` | `via AspisGenesisSysStatement38, AspisGenesisSysWhole38 -> AspisDepositLayer2Plug26[sound-only], AspisGenesisSysConsistency38[sound-only], AspisGenesisSysFrames38[sound-only]` |
| `AspisGenesisSysJoint40A` | `direct: AspisGenesisSysLegs40[sound-only]` |
| `AspisGenesisSysLink38` | `direct: AspisGenesisSysFrames38[sound-only]` |
| `AspisGenesisSysLink40` | `direct: AspisGenesisSysFrames40[sound-only]` |
| `AspisGenesisSysPhysClauses38` | `direct: AspisGenesisSysPhysical38[sound-only]` |
| `AspisGenesisSysPhysClauses40` | `direct: AspisGenesisSysPhysical40[sound-only]` |
| `AspisGenesisSysPlan38` | `direct: AspisGenesisSysLoad38[sound-only]` |
| `AspisGenesisSysPrepare38` | `via AspisGenesisSysSelect38 -> AspisGenesisSysLoad38[sound-only]` |
| `AspisGenesisSysPrepare39` | `via AspisGenesisSysPrepare38 -> AspisGenesisSysLoad38[sound-only]` |
| `AspisGenesisSysSelect38` | `via AspisGenesisSysPlan38 -> AspisGenesisSysLoad38[sound-only]` |
| `AspisGenesisSysShape38` | `direct: AspisDepositScope16[sound-only], AspisRolloverSysTree30[sound-only]` |
| `AspisGenesisSysShape40` | `direct: AspisCanonDecomp40[sound-only]` |
| `AspisGenesisSysStages38` | `direct: AspisGenesisWrite29[sound-only]` |
| `AspisGenesisSysStatement38` | `direct: AspisDepositLayer2Plug26[sound-only]` |
| `AspisGenesisSysWhole38` | `via AspisGenesisSysWitness38 -> AspisGenesisSysConsistency38[sound-only]` |
| `AspisGenesisSysWhole40` | `via AspisGenesisSysWitness40 -> AspisGenesisSysConsistency38[sound-only], AspisGenesisSysConsistency40[sound-only]` |
| `AspisGenesisSysWitness38` | `direct: AspisGenesisSysConsistency38[sound-only]` |
| `AspisGenesisSysWitness40` | `direct: AspisGenesisSysConsistency40[sound-only]` |
| `AspisGenesisSysWitness40A` | `via AspisGenesisSysJoint40A -> AspisGenesisSysLegs40[sound-only], AspisGenesisSysLoad38[sound-only]` |
| `AspisGenesisSysWorld38` | `direct: AspisGenesisSysWrite38[sound-only]` |
| `AspisGenesisWhole28` | `direct: AspisGenesisSeparation28[sound-only]` |
| `AspisGenesisWitness28` | `direct: AspisGenesisConsistency28[sound-only]` |
| `AspisGenesisWorld28` | `direct: AspisGenesisWrite28[sound-only]` |
| `AspisMarkerCpiFold33` | `direct: AspisMarkerCreationFold32[sound-only], AspisPoolInstructionFrame[sound-only], AspisPoolVerifierReadonly[sound-only]` |
| `AspisMarkerFullFold33` | `direct: AspisMarkerWriteFold33[sound-only]` |
| `AspisMarkerPrepareFold33` | `direct: AspisPoolCopiedDeltaPhysical[sound-only], AspisPoolSeedCreationFrame[sound-only]` |
| `AspisNativePhysicalSeq` | `direct: AspisVaultTransactionSequence13[sound-only]` |
| `AspisPoolHandlerExactCalls` | `via AspisPoolHandlerSourceChecks -> AspisPoolWriteSourceChecks[sound-only]` |
| `AspisPoolHandlerSourceChecks` | `direct: AspisPoolWriteSourceChecks[sound-only]` |
| `AspisPoolLoggedCalls28` | `via AspisPoolLoggedSimulation28 -> AspisPoolLoggedRuntime28[sound-only]` |
| `AspisPoolLoggedSimulation28` | `direct: AspisPoolLoggedRuntime28[sound-only]` |
| `AspisPoolPaymentBridge` | `via AspisPoolPlannedPayment -> AspisPoolWithdrawalIdentity[sound-only]` |
| `AspisPoolPhysicalSettlement` | `direct: AspisPoolInstructionFrame[sound-only], AspisPoolPhysicalFrame[sound-only]` |
| `AspisPoolPlannedPayment` | `direct: AspisPoolWithdrawalIdentity[sound-only]` |
| `AspisPoolRuntimeWorld` | `direct: AspisPoolWithdrawalModel[sound-only]` |
| `AspisPoolStepWorld` | `direct: AspisPoolPlanWorld[sound-only]` |
| `AspisPoolTerminalLog28` | `direct: AspisPoolLoggedSeed28[sound-only]` |
| `AspisRolloverCopyRow33` | `direct: AspisRolloverBuilders33[sound-only]` |
| `AspisRolloverExtras30` | `direct: AspisRolloverSysEq30[sound-only]` |
| `AspisRolloverExtras40` | `direct: AspisRolloverAntecedent40[sound-only]` |
| `AspisRolloverJoint40A` | `direct: AspisRolloverLegs40[sound-only]` |
| `AspisRolloverJointWitness33` | `direct: AspisRolloverJoint32[sound-only], AspisRolloverStatement33[sound-only], AspisRolloverWitness31[sound-only]` |
| `AspisRolloverLink40` | `direct: AspisRolloverStatement33[sound-only], AspisRolloverStatement40[sound-only]` |
| `AspisRolloverOwnedPlan34` | `direct: AspisRolloverOwnedLoad34[sound-only]` |
| `AspisRolloverOwnedPrepare34` | `via AspisGenesisPrepare28, AspisRolloverOwnedSelect34 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisRolloverOwnedSelect34` | `via AspisRolloverOwnedPlan34, AspisRolloverSelect30 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisRolloverOwnedStages34` | `direct: AspisGenesisPrefix27[sound-only]` |
| `AspisRolloverOwnedWhole34` | `direct: AspisRolloverOwnedAntecedent34[sound-only]` |
| `AspisRolloverOwnedWorld34` | `direct: AspisRolloverConsistency30[sound-only], AspisRolloverOwnedWrite34[sound-only], AspisRolloverPda30[sound-only]` |
| `AspisRolloverPhysClauses30` | `direct: AspisRolloverPhysical30[sound-only]` |
| `AspisRolloverPhysClauses40` | `direct: AspisRolloverPhysical40[sound-only], AspisRolloverSysTree30[sound-only]` |
| `AspisRolloverPlan30` | `via AspisRolloverPrepare30 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisRolloverPremises31` | `direct: AspisRolloverLink31[sound-only], AspisRolloverStatement30[sound-only]` |
| `AspisRolloverPrepare30` | `via AspisGenesisPrepare28, AspisRolloverSelect30 -> AspisGenesisLoad28[sound-only], AspisPoolHashPageDecode3[sound-only], AspisPoolHashRootLocation2[sound-only]` |
| `AspisRolloverPrepare40` | `via AspisGenesisSysPrepare39, AspisRolloverShape40 -> AspisCanonDecomp40[sound-only], AspisGenesisSysLoad38[sound-only], AspisRolloverSysTree30[sound-only]` |
| `AspisRolloverSelect30` | `direct: AspisPoolHashRootLocation2[sound-only], AspisRolloverLoad30[sound-only]` |
| `AspisRolloverShape30` | `direct: AspisDepositScope16[sound-only]` |
| `AspisRolloverShape40` | `direct: AspisCanonDecomp40[sound-only], AspisRolloverSysTree30[sound-only]` |
| `AspisRolloverStages30` | `direct: AspisDepositAdmission17[sound-only], AspisRolloverSatisfier30[sound-only]` |
| `AspisRolloverWhole30` | `direct: AspisRolloverStatement30[sound-only]` |
| `AspisRolloverWhole33` | `direct: AspisRolloverStatement30[sound-only]` |
| `AspisRolloverWhole40` | `via AspisRolloverWitness40 -> AspisRolloverConsistency40[sound-only]` |
| `AspisRolloverWitness30` | `direct: AspisRolloverSeparation30[sound-only]` |
| `AspisRolloverWitness40` | `direct: AspisRolloverConsistency40[sound-only]` |
| `AspisRolloverWitness40A` | `via AspisRolloverJoint40A -> AspisCanonDecomp40[sound-only], AspisGenesisSysLoad38[sound-only], AspisRolloverAntecedent40[sound-only] (+2 more)` |
| `AspisRolloverWorld30` | `direct: AspisRolloverWrite30[sound-only]` |
| `AspisSettlementPayout22` | `direct: AspisTransactionRealisation21[sound-only]` |
| `AspisStateHandlerLogs5` | `direct: AspisStateWriteLogs5[sound-only]` |
| `AspisStateMarkerAdmission` | `direct: AspisPoolPhysicalFrame[sound-only]` |
| `AspisStateMarkerPost` | `direct: AspisPoolTerminalWritePhysical[sound-only]` |
| `AspisStateRuntimeLogs5` | `direct: AspisCombinedLog30[sound-only]` |
| `AspisStateTerminalBounds9` | `direct: AspisStateWriteBounds9[sound-only]` |
| `AspisStateTokenLogs9` | `direct: AspisStateTokenExtraction9[sound-only]` |
| `AspisStateTokenStage9` | `via AspisStateTokenLogs9 -> AspisPoolLoggedRuntime28[sound-only], AspisPoolWriteSourceChecks[sound-only], AspisStateTokenExtraction9[sound-only]` |
| `AspisTerminalFeeV2` | `direct: AspisPoolWithdrawalIdentity[sound-only]` |
| `AspisV2Complete37` | `direct: AspisV2ObsConsistent37[sound-only]` |
| `AspisV2Prefix37` | `direct: AspisV2Load37[sound-only]` |
| `AspisVariant8` | `direct: AspisParseReplace[sound-only]` |
| `AspisVaultHandlerCalls` | `direct: AspisVaultSystemCalls[sound-only]` |
| `AspisVaultNoTransferSource16` | `direct: AspisVaultPoolHandlers12[sound-only]` |
| `AspisVaultPoolSource12` | `direct: AspisVaultCustodyBytes11[sound-only]` |
| `AspisVaultPoolSource16` | `via AspisFeeSettlementV2, AspisVaultNoTransferSource16 -> AspisPoolWithdrawalIdentity[sound-only], AspisVaultPoolHandlers12[sound-only]` |
| `AspisVaultTerminalCalls` | `via AspisVaultHandlerCalls -> AspisVaultSystemCalls[sound-only], AspisVaultTokenOpcodes[sound-only]` |
| `AspisVaultTerminalConfig8` | `via AspisFeeConfig8, AspisVaultTerminalPrefix8 -> AspisMarkerCreationFold32[sound-only], AspisParseReplace[sound-only], AspisPoolCopiedDeltaPhysical[sound-only] (+7 more)` |
| `AspisVaultTerminalPrefix8` | `via AspisVaultTerminalToken8 -> AspisPoolLoggedRuntime28[sound-only], AspisPoolWriteSourceChecks[sound-only], AspisStateTokenExtraction9[sound-only]` |
| `AspisVaultTerminalToken8` | `direct: AspisVaultTerminalSystem8[sound-only], contracts.RuntimeCpi_poolTokenTransferChecked[sound-only]` |
| `AspisVaultTransferPlans` | `direct: AspisVaultTokenOpcodes[sound-only]` |
| `AspisVaultWriteDeposit6` | `direct: AspisVaultWriteLogRanges6[sound-only]` |
| `AspisVaultWriteInit6` | `direct: AspisVaultWriteLogRanges6[sound-only], AspisVaultWriteOwnership6[sound-only]` |
| `AspisVaultWriteInitializeHandler6` | `via AspisStateHandlerLogs5, AspisVaultWriteInit6 -> AspisStateWriteLogs5[sound-only], AspisVaultWriteLogRanges6[sound-only], AspisVaultWriteOwnership6[sound-only]` |
| `AspisVaultWriteLoads6` | `via AspisVaultWritePages6 -> AspisCombinedLog30[sound-only], AspisVaultWriteOwnership6[sound-only]` |
| `AspisVaultWritePages6` | `direct: AspisCombinedLog30[sound-only], AspisVaultWriteOwnership6[sound-only]` |
| `AspisVaultWriteTerminal6` | `direct: AspisCombinedLog30[sound-only], AspisVaultWriteLogRanges6[sound-only]` |
| `AspisWeak24_49` | `direct: AspisFrozenVault49[sound-only], AspisWithdrawCpiFrame24[sound-only], AspisWithdrawTagFlag26[sound-only], AspisWithdrawTokenEffects24[sound-only] (+1 more)` |
| `AspisWeak29_49` | `direct: AspisGenesisPhysical29[sound-only], AspisWeakFresh49[sound-only]` |
| `AspisWeak34_49` | `direct: AspisRolloverOwnedStatement34[sound-only], AspisWeakFresh49[sound-only]` |
| `AspisWeak40G_49` | `direct: AspisGenesisSysFrames40[sound-only], AspisWeakFresh49[sound-only], AspisWeakSysTree49[sound-only]` |
| `AspisWeak40R_49` | `direct: AspisRolloverFrames40[sound-only], AspisWeakFresh49[sound-only], AspisWeakSysTree49[sound-only]` |
| `AspisWeakDeposit49` | `direct: AspisDepositTokenEffects16[sound-only], AspisFrozenVault49[sound-only]` |
| `AspisWithdrawCarrier25` | `via AspisDepositVault16, AspisWithdrawPreparationFrontier20 -> AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only], AspisDepositDepth16[sound-only] (+9 more)` |
| `AspisWithdrawCarrierSource25` | `via AspisWithdrawCarrier25, AspisWithdrawSource24 -> AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only], AspisDepositDepth16[sound-only] (+12 more)` |
| `AspisWithdrawComplete22` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawObservations22[sound-only]` |
| `AspisWithdrawComplete25` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawObservations22[sound-only], AspisWithdrawRegistryAuth25[sound-only]` |
| `AspisWithdrawFee27` | `direct: AspisWithdrawEntryCounter24[sound-only], AspisWithdrawStages24[sound-only]` |
| `AspisWithdrawFeeSettle28` | `via AspisWithdrawFeeToken28 -> AspisAmountOccurrenceFixtures3[sound-only], AspisBorrowChangingFixture1[sound-only], AspisDepositDepth16[sound-only] (+18 more)` |
| `AspisWithdrawFeeToken28` | `direct: AspisWithdrawTokenFields24[sound-only]` |
| `AspisWithdrawJointTail21` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawObsConsistent21[sound-only], AspisWithdrawTokenFrame21[sound-only]` |
| `AspisWithdrawLayer1Statement18` | `direct: AspisDepositLayer1Statement17m[sound-only], AspisDepositLayer2Plug11[sound-only], contracts.RuntimeCpi_readonlyAccountsAt18[sound-only]` |
| `AspisWithdrawLayout20` | `direct: AspisPoolHashPageDecode3[sound-only], AspisWithdrawUnique20[sound-only]` |
| `AspisWithdrawLayout24` | `direct: AspisWithdrawEntryCounter24[sound-only]` |
| `AspisWithdrawMarkerReady21` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawMarkerValue21[sound-only]` |
| `AspisWithdrawNextBoundary19` | `direct: AspisWithdrawEncodingGoals18[sound-only]` |
| `AspisWithdrawObservations24` | `direct: AspisWithdrawLayer1Statement22[sound-only], AspisWithdrawReturn24[sound-only], AspisWithdrawValues24[sound-only]` |
| `AspisWithdrawPhysical22` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawLoad22[sound-only]` |
| `AspisWithdrawPreparationFrontier20` | `direct: AspisPoolHashPageDecode3[sound-only]` |
| `AspisWithdrawPrepare24` | `direct: AspisWithdrawSourceSteps24[sound-only]` |
| `AspisWithdrawRelativeLayout20` | `direct: AspisPoolHashPageDecode3[sound-only], AspisWithdrawAccountMetadata20[sound-only], AspisWithdrawLayoutConsistency20[sound-only]` |
| `AspisWithdrawRelativeLoad19` | `direct: AspisWithdrawEncodingGoals18[sound-only], AspisWithdrawLoadConsistency19[sound-only]` |
| `AspisWithdrawRelativePrefix22` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawAntecedent22[sound-only]` |
| `AspisWithdrawRelativePrepare21` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawPrefixConsistency21[sound-only], AspisWithdrawWrites21[sound-only]` |
| `AspisWithdrawSettle21` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawTokenBase21[sound-only]` |
| `AspisWithdrawSource24` | `direct: AspisWithdrawSourceDispatch24[sound-only], AspisWithdrawTagFlag26[sound-only], AspisWithdrawTokenFields24[sound-only]` |
| `AspisWithdrawTokenPlan21` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawTokenBase21[sound-only]` |
| `AspisWithdrawVacuityFrontier18` | `direct: AspisDepositObsConsistent14[sound-only], AspisWithdrawComputationCorrection18[sound-only]` |
| `AspisWithdrawVerify22` | `direct: AspisPoolHashRequestDecode2[sound-only], AspisWithdrawContinuationGoals22[sound-only]` |
| `FundAxiomsV14` | `direct: AspisAllKinds41[sound-only], AspisCheckpointClass58[sound-only], AspisDeliveryCarrierImage31[sound-only], AspisDeliveryCarrierRequire26[sound-only] (+16 more)` |
| `PoolV2CarrierAudit` | `direct: AspisTxExisting42[sound-only], AspisTxGenesisOwned42[sound-only], AspisTxGenesisSystem42[sound-only], AspisTxRolloverSystem42[sound-only]` |
| `contracts.RuntimeCpi_children28` | `direct: AspisValidatorAttributionGap24[sound-only]` |

## 4. Repaired Modules and Statement Changes

- **Renamed (namespace clash fix, run 1)**: `proofs/privacy/many-payments/lean-mfcarry/WireMultiStartPrivacy.lean` — renamed namespace `ManySpend.MultiStartPrivacy` to `ManySpend.WireMultiStartPrivacy` (`0` in-scope users; `1` out-of-scope user `proofs/privacy/many-payments/lean-mfcarry/WireMultiPrefixPrivacy.lean:68`).
- **Statement changes across all 144 compiled in-scope modules**: **none** (all 16 `fund-v3` and 128 `completeness` modules compiled unchanged against `pn-sound-20261208/objects` and the pin-next base roots).

## 5. Headline Status & Axiom Audits

| Headline / Module | Rule | Status | Statement Diff | `#print axioms` (Non-Std) |
|---|---|---|---|---|
| `AspisRefine.NativeSol.native_deposit_entrypoint_layer1` (`AspisNativeEntrypoints`) | `fund-v3` | **SEALED OK** | Identical | 36 Aeneas/Solana externals; 0 `sorryAx`/compiler/removed |
| `AspisRefine.NativeSol.prepare_terminal_marker_plans_spec` (`AspisNativeEntrypoints`) | `fund-v3` | **SEALED OK** | Identical | 38 Aeneas/Solana externals; 0 `sorryAx`/compiler/removed |
| `AspisRefine.NativeSol.terminal_entrypoint_stages` (`AspisNativeEntrypoints`) | `fund-v3` | **SEALED OK** | Identical | 40 Aeneas/Solana externals; 0 `sorryAx`/compiler/removed |
| `AspisRefine.Pool.prepare_terminal_creation` (`AspisPoolMarkerCreationCalls`) | `fund-v3` | **SEALED OK** | Identical | 38 Aeneas/Solana externals; 0 `sorryAx`/compiler/removed |
| `AspisRefine.Pool.terminal_handler_calls` (`AspisPoolSettlementPath`) | `fund-v3` | **SEALED OK** | Identical | 40 Aeneas/Solana externals; 0 `sorryAx`/compiler/removed |
| `AspisRefine.SemanticEndpointW4.A_semantic_withdrawal` (`AspisHonestSemanticEndpointW4`) | `completeness` | **SEALED OK** | Identical | **0** non-std (pure `propext`/`Classical.choice`/`Quot.sound`) |
| `AspisRefine.SemanticEndpointW4.A_semantic_transfer` (`AspisHonestSemanticEndpointW4`) | `completeness` | **SEALED OK** | Identical | **0** non-std (pure `propext`/`Classical.choice`/`Quot.sound`) |
| `AspisRefine.CompleteV2.Arith.matching_any_challenges` (`AspisCompleteV2ArithNonVacuousGeneral`) | `completeness` | **SEALED OK** | Identical | **0** non-std (pure `propext`/`Classical.choice`/`Quot.sound`) |
| `AspisRefine.FeeL1.withdraw_fee_layer1_30` (`AspisFeeL1Statement30`) | `fund-v3` | BLOCKED | — | Blocked on `AspisFeeL1Physical30`, `AspisWithdrawLayer1Statement25` [`sound-only`] |
| `AspisRefine.NativeSol.native_physical_sequence_solvency_additive` (`AspisNativePhysicalSeq`) | `fund-v3` | BLOCKED | — | Blocked on `AspisNativePhysicalDeposit` -> `sound-only` |
| `completeness_wallet_full` (`AspisHonestConcreteFullCompleteG32`) | `completeness` | BLOCKED | — | Blocked on `QuickRealSatisfier` [`privacy-only`] |
| G36 / G39 final theorems | `completeness` | PARTIAL (128/213 sealed OK; 85 blocked) | — | Blocked on `QuickRealSatisfier`, `CompilerRow*` [`privacy-only`/`privacy-quick-override`], `AspisRRKS14Decision`/`AspisRRKS23Auth` [`shared`] |

## 6. Environment Check & Receipts

- **Environment check** (`tools/pinnext/pinnext_env_check.py` over `OFFLOADS/pn-custody-20261208/paths.txt`):
  - `VERDICT=PINNEXT_ENVIRONMENT_OK`
  - `OWN_OBJECTS=144` (`16 fund-v3` + `128 completeness`), `TRANSITIVE_TOTAL=211` (`own`: 144, `unchanged`: 40, `pn-sound`: 13, `base-verifier`: 6, `base-pool`: 4, `base-prover-quick`: 4)
  - `PROVER_ASPIS_ALL_PRESENT=True`, `PROVER_ASPIS_FUNS_PREFIX_OK=True (expected=624b0516845d1b51)`
  - All 4 base `Funs.olean` prefixes verified: `ProverAspis` `624b0516845d1b51`, `AspisX1` `2b07e937b9aba7db`, `AspisX2` `5dc6a8bd9b81ba95`, `WrapD` `caf4e1be10254be7`
  - `STALE_CROSS_ROOT_EDGES=0`, `MULTI_ROOT_MODULES=0`
- **Receipts** (`lane_run.py` rev 7, `pin3`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`):
  - Matched green receipts (`exit=0`): **144 / 144** (`missing=0`)
  - Sum wall: **7,264.91 s**
  - Max wall: **313.80 s** (`AspisRefusalGuard3LU6G36.lean`)
  - Max peak RSS: **4,658,636 KiB** (`AspisCompleteV2Guard3Degree.lean`)
  - Max swap: **0**
  - Free disk on host: **82 GiB** (above 66 GiB floor)
- **Sealed root**: `OFFLOADS/pn-custody-20261208/objects` (`144` `.olean` files, `SHA256SUMS` sha256 `ce2819583b1033798976973fe8eef1046a59e739b14d09efb362e866533f0d5b`).

## 7. What Was Not Done

- Did not edit or compile any out-of-scope module (`shared`, `sound-only`, `privacy-*` other than the run-1 `WireMultiStartPrivacy.lean` namespace fix).
- Did not compile the 169 `fund-v3` modules blocked inside the 71-round `fund-v3` <-> `sound-only` alternation (including `AspisDepositLayer1Statement10` and `load_deposit_inputs_v1` lemmas) or the 85 `completeness` modules blocked on uncompiled privacy/shared modules.
- Did not delete the 97 `privacy-only` objects from run 1 (kept off-path in `OFFLOADS/pn-custody-20261208/privacy-only-parked/objects` until the privacy lead seals its root).
- Did not push to `origin` (pushed only to `archive`).
