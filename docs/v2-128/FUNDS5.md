# Funds pass five on the PIN-3 Pool

**Target not yet established.** We require more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement in one transaction after staging. We checked the Pool translation and measured signed payouts. The remaining obligations include the PIN-3 verifier and spend relation, the correspondence between calls and physical account states, and the history of the forest. We have no unconditional security estimate.

We used the [PIN-3 candidate](V2-PIN-3.md) on base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. All [59 integrity checks](funds5/pin3.txt) passed. The earlier local checks passed 34/34 for PIN-3, 33/33 for PIN-2 and 28/28 for PIN-1. We merged the earlier funds proofs in `35ec838fe25`. The release implementation, Rust overlays, toolchain and pin manifests are unchanged.

| Checked artefact | SHA-256 |
|---|---|
| PIN-3 Pool ELF | `8b3c6b634e0adb4527eb7f2cedb37453d8497be19666be41b38224d912f6183e` |
| PIN-3 verifier ELF used in LiteSVM | `98a4206a6bca4e872146d706db004f90ac6f00d72580e626d748b5853985957e` |
| PIN-3 `AspisV2Pool/Funs.lean` used in Lean | `e8d69bd3acb4da5f4f7790cde7e2d8da378224ddaa5a6d5e5c76c2c953867caa` |
| PIN-3 `AspisV2Pool/Types.lean` | `9efb4f949da12e6faea3245ba82efedd2fa1bc02effdbd73427797d0930fbf96` |

## Proved statements and remaining premises

The classifications below refer to [REFEREE-FUNDS4 §2](REFEREE-FUNDS4.md). CLOSED means that we proved the stated implication for the indicated inputs. REDUCED identifies the premises still required. OPEN means that we have no derivation from the listed runtime rows.

| Fact | Status | Scope and remaining work |
|---|---|---|
| Four outer handlers, `hPlan`, `hSettle`, `hPrep`, `hWrite` | CLOSED | From successful processor dispatch and the matching magic, we recovered the calls in [Outer](funds5/Outer.lean), [Handlers](funds5/Handlers.lean) and [Selection](funds5/Selection.lean). The native constructors require a native identity. We used the rent returned on that dispatch. |
| `hPayMatch`, `hAmtEq`, `hMasterKey`, `hMarkerIdx` | CLOSED | [Payment](funds5/Payment.lean), [Deposit](funds5/Deposit.lean) and [Terminal](funds5/Terminal.lean) construct the payment, amount and lane from the decoded request and use the master at index zero and marker at the layout index. This selects the master for one root. A trace must identify that key with its fixed master. |
| `hMarkerMatch`, `hVaultMatch` and the four root constructors | REDUCED | [Physical](funds5/Physical.lean) proves indexed agreement given entry account agreement. We still require the binding of the selected token position to the tracked vault, the common master and rent across the trace, and agreement of the canonical nullifier bytes with the injective trace encoding. [Creation](funds5/Creation.lean), Deposit and Terminal construct witnesses conditionally. |
| Native settlement and page effects | REDUCED | [Effects](funds5/Effects.lean) derives the two aggregate effect links from ordered primitive transfers and writes, including the two writes in an append. The remaining premise identifies each occurrence and its adjacent states. |
| Initialisation, checkpoint, deposit and terminal write links | REDUCED | We proved the account and image indices for initialisation, both checkpoint calls, and the page selection for deposits and terminals. The states between writes and their correspondence with the transaction remain to be derived. |
| Marker owner and 48-byte length before the final write | REDUCED | [Marker](funds5/Marker.lean) derives both facts from a checked, already zeroed account with no CPI or from the final signed copy at index 1. We need SDK account agreement and the signed readback at that occurrence. [Terminal](funds5/Terminal.lean) proves preservation through both debits and the lane and page writes. |
| `hPagePrepVaultSame`, `hMarkerPrepVaultSame`, unsigned `hReadback` | OPEN | Pool ownership gives a non-decrease of lamports. Equality needs exclusion of credits to that vault during preparation. The native deposit uses an unsigned two-account wrapper. |
| Master, lane and checkpoint reads | CLOSED | Given entry account agreement and borrow fidelity, we recovered successful decodes of physical bytes, the master asset bound, the checkpoint sequence and anchor, and the output lane. [Lanes](funds5/Lanes.lean) checks all eight lane reads and the global-root computation against the tracked lane roots. |
| `PhysicalForestDecodeOpenPremise` | REDUCED | In [Forest](funds5/Forest.lean) we proved `ImageTrace → ValidForestTrace24` from genesis. In Creation we derive publication given lane agreement and a checkpoint encode/decode round trip. We still need the round trip, maintenance of lane agreement through physical writes, and provenance of each terminal read in the earlier publications of that pool, including rollback. |
| `OtherPoolOrV1FrameOpenPremise` | REDUCED | [Frame](funds5/Frame.lean) proves the frame for a refined native V2 root tracking the other vaults with distinct keys. We proved separation for V1 fixed writes and page appends. [Effects](funds5/Effects.lean) composes these actions. We still need a decomposition of each V1 and remaining other-pool dispatch, including source-key separation for native debits and CPI frames. Shared Pool ownership alone does not separate two vaults. |
| PIN-3 salt, bounds and sentinel | CLOSED | [Decode](funds5/Decode.lean), [Master](funds5/Master.lean), [Salt](funds5/Salt.lean) and [Sentinel](funds5/Sentinel.lean) prove the Pool facts detailed below. |
| `SplVaultCustody24` | REDUCED | [Custody](funds5/Custody.lean) proves the balance inequality and preservation of live custody for a sequence of classified actions. Outstanding work includes mapping each dispatched CPI to its V1 row, establishing the initial custody and authority conditions, linking the starting amounts, verifying the unsigned copy and summing committed actions with rollback. |
| Recorded verifier CPI, extraction on covered runs, formal payout witness | OPEN | We have no PIN-3 derivation of `RecordedAsq2CpiRecord24`, cross-crate binding equality or extraction for the 139-link spend relation. The signed payout below supplies execution evidence. We have no populated Lean `ImageRun` with that payout and all these premises. |

The pass-four initialisation implication quantified over arbitrary successful writes. For example, substituting the first lane and its image at all eight positions imposes a frame on every other lane. That substitution cannot describe the eight distinct writes of an initialisation. The deposit and terminal implications also omitted the computed page operation. In [scope_writes.py](funds5/scope_writes.py) we retain those index and selection equations in the proof source generated for this pass. We rechecked the preservation arguments, both consumers of each link and the dependent theorems. We make no claim to have proved the unrestricted implications in the original pass-four file. [port.py](funds5/port.py) also adapts the earlier append lemmas to the lane argument and the checked nonzero limb. None of these transformations changes the emitted Pool module.

### PIN-3 deposit and output checks

For a successful load we proved that the decoded lane is below 8 and the requested index equals the stored next leaf index, which is below \(2^{20}\). The amount is positive and below \(2^{30}\), and the asset is below \(p=2^{31}-1\). The input to the salt permutation has lane and index at coordinates 0 and 1, domain `0x41530006` at 14, length 2 at 15 and zero elsewhere. We proved injectivity of this bounded input encoding and equality of the translated salt with the digest of the permuted state. Injectivity of the truncated digest does not follow. This result concerns valid Pool deposits. It leaves the separate unbounded model in [REFEREE-MODEL](REFEREE-MODEL.md) unchanged.

We proved that limb 9 of the deposited commitment is nonzero in the field and that the other half of the pair is the empty digest. We also proved the translated nonzero limb checks for both private-transfer outputs and the withdrawal change output upon successful return validation. The spent input requires the verifier relation.

### Runtime scope

We kept the SDK and physical definitions in [RuntimeRows24](funds2/RuntimeRows24.lean), including the write and transfer predicates at lines 148–181 and the ownership predicate at line 195. We did not adopt any runtime fact. In particular, the following conditions remain **PROPOSED** wherever the pass-four proof requires them beyond the specified rows.

* A correspondence between each primitive Result and its two adjacent physical states is required at the writes in `AspisV2Pool/Funs.lean` lines 35311–35328, 38397–38430, 40424–40477, 41954 and 42368–42373, and at the transfers on lines 37926–38100. The external signatures alone carry no physical state. Entrypoint execution, fee preprocessing and return-data attribution do not specify those intermediate states.
* An exclusion of lamport credits during page and marker preparation is required at the functions starting on lines 41626 and 37202. The signed marker copy is the call on lines 27916–28028. We used the selected-account form of `SignedCopyCpiReadbackRow32`. The separate signed owner-and-account row does not cover every wrapper.
* `NativeCopy` and `CreditReadback` require the second returned copy to equal the physical vault at the unsigned invocation on lines 41767–41816. Compare the V1 native rule in `proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean` lines 201–229, which is specific to AS8D. We have no authorisation to extend it to AS2D.

For SPL we used the V1 row definitions at `archive/e2e-spl2`, commit `e5fd631afb497a950503ff4a0a11e2e7640093b3`, in `proofs/end-to-end/E2ESplRows.lean`. The relevant lines are 501–520 for R1, 781–802 for R2, 878–911 for R3, 999–1004 for R4 and 1084–1092 for R5. The Lean action hypotheses are projections after the side conditions of those rows. The proof still requires an execution satisfying the projections. We did not use the similarly named proposed pass-three rows as adopted facts.

R3 permits a frozen vault with state byte 2. In [Spl](funds5/Spl.lean) we proved that the pass-three parser invariant excludes that byte. We therefore track the V1 custody bytes, both live states and the safe authority owner. We read the unsigned little-endian balance at bytes 64 through 71. In [Balances](funds5/Balances.lean) and [Credit](funds5/Credit.lean) we proved the exact debit and credit arithmetic from successful plans, validation and the relevant readbacks. If \(B_0,B_1\) are the raw balances, \(D,W\) the credited and debited value units including fees in \(W\), and \(u\) the base-unit scale, we proved \(B_0+Du\le B_1+Wu\) for the classified sequence. Outside credits explain the inequality.

## Conditional bound

In [Bound](funds5/Bound.lean) we constructed a refined trace from an `ImageRun` and proved `conditional_funds_Q96`. For \(Q=2^{96}\) queries and at most \(2^{20}\) submissions and ledger events, the inherited full-byte bound on failure of native funds conservation and solvency is strictly below \((661/1000)2^{-37}<2^{-37}\). The numerical lemma [Cost3Soundness24](funds4/Cost3Soundness24.lean#L604) also gives a collision term below \(2^{-89}\) at its stated work budget.

This uses the earlier verifier hypotheses, including allocation success, the recorded CPI on each committed terminal, the collision bound and the stated event limits. The cached verifier proofs still refer to the earlier extraction `d43f8547…`. We verified the hash of the PIN-3 verifier extraction `f5be1739…` and did not port the verifier proofs to it. We have no deduction of more than 128 bits of overall classical security from this calculation.

## Measured payout

We ran the existing optimised [signed lifecycle harness](pin3/v2_pin3_lifecycle_matrix.rs#L682) in LiteSVM from genesis with a private copy of eight cached proofs. Each asset had nine deposits and two checkpoints. All eight terminal cases succeeded with a signed limit of 1,299,999 CU and 65,372 staged proof bytes. The carrier and Pool instructions ran in one signed transaction. We checked the destination, relayer and vault deltas, the lane, page and marker bytes and rejection on replay with eight protected accounts unchanged. See [the checks](pin3/v2_pin3_lifecycle_matrix.rs#L852), [raw results](funds5/payout.json) and [run log](funds5/payout.log).

| Asset | Transfer, fee 0 | Transfer, fee 37 | Withdrawal, fee 0 | Withdrawal, fee 37 |
|---|---:|---:|---:|---:|
| SOL, CU | 1,257,037 | 1,259,425 | 1,259,407 | 1,259,486 |
| SPL, CU | 1,256,528 | 1,267,235 | 1,268,483 | 1,277,726 |

For the withdrawal of 250 units with a fee of 37, the SOL vault paid 250,000,000 lamports to the destination and 37,000,000 to the relayer. The SPL vault paid 250,000 and 37,000 base units respectively. The peak left 22,274 CU below 1,300,000. These two signed transactions measured 1,560 and 1,659 bytes respectively. We did not establish network packet fit. There was no deployment or network transaction.

The harness binary SHA-256 was `a365de6440ff82e2bf50a8a444e4a8af84c4fe5b7551935177ca402a58c1b080`, the no-op carrier ELF SHA-256 was `79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9`, and the payout JSON SHA-256 was `10bf3b488d74efdf20809acc6709a6524eae20438bd75f8b1b45017cd5f18dcd`. The harness exited 0 in 0.09 s with 32,060 KiB peak RSS and zero swaps.

## Replay and audit

At proof revision `ae413f9dade2d35d8d281042c55da9f83c23917d` we checked the generated source digests against the [45 target receipts](funds5/runs.tsv). These are the final successful single-file measurements, in dependency order. Their summed wall time was 253.96 s and the maximum RSS was 5,371,556 KiB in `funds3.Poseidon24Match`. The 22 pass-five targets took 47.55 s in total and peaked at 4,708,700 KiB. All exited 0 with zero swaps. We stopped an exploratory salt elaboration and replaced a large definitional comparison with a symbolic equality before the successful measurement. No memory limit was raised.

The [202 axiom reports](funds5/axioms.txt) include 49 from pass five. There were no warnings or uses of `sorryAx` in the recorded runs. The numerical bound uses `propext`, `Classical.choice` and `Quot.sound`. The processor and conditional funds results also depend on translated SDK and runtime externals. Axiom printing does not discharge theorem hypotheses.

For a focused replay use an isolated Linux build directory with Lean 4.36.0-rc2, the PIN-3 raw Pool module directory, and the pass-four dependency cache. Set `FUNDS_DEPS` to the colon-separated cache roots in the order of [check_funds4.sh](funds4/check_funds4.sh), excluding the prior private output and the Aeneas roots. Set `AENEAS_LEAN` to the pinned backend and `LEAN_BIN` to the Lean binary. From the repository root on the build host, with `WORK` pointing to the private build directory, run the following commands.

```bash
F="$PWD/docs/v2-128/funds5"
python3 "$F/prepare.py" "$RAW_POOL" "$WORK/src"
cd "$WORK"
bash "$F/check.sh" $(awk 'NR > 1 {print $1}' "$F/runs.tsv")
python3 "$F/receipts.py" src logs "$(git -C "$F" rev-parse HEAD)" audit
```

Each compile uses a separate user scope with 6 GiB high, 8 GiB maximum, no swap and one Lean worker. To replay a changed target with its dependencies already built, pass only its module name to `check.sh`. We used the cached release harness with `SIM_SIGNER` set to a retained simulator key, `RAYON_NUM_THREADS=2` and the same scope limits, with arguments in the order Pool ELF, verifier ELF, carrier ELF, result JSON and private proof cache.
