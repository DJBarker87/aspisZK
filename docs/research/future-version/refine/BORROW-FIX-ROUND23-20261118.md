Consumer: Layer 2, through `deposit_layer2_plug11`; the proved correction is `deposit_layer2_plug17m`.
Answer (3): `relative_whole_and_consistent23` proves the Statement17m joint witness relative only to adopted rows, the stated domains and the primitive observation boundary. The two handle/guard injectivity hypotheses are derived from adopted item 13 and eight distinct keys; item 12 is cited as the adopted `PubkeyBytesTotality14`. WritePhysicalAdmission16 is a conclusion. No suspension is lifted.

# Round 23 — adopted account separation and the complete deposit joint witness

19 November 2026. Status: target not yet established.

The ExistingSamePage deposit Layer 1 theorem `deposit_layer1_17m : Statement17m` and its admission derivation were accepted in round 18. This round supplies their joint witness with the former candidate A/B boundary resolved by owner decisions 12 and 13. Its conclusion is exactly `relative_whole_and_consistent17m`'s conclusion: same carriers, quantifiers, inputs, images, observation predicate, independent check, constructed physical trace and successful handler. No computation target or physical admission is assumed.

[Exact statements and locations](BORROW-FIX-ROUND23-20261118-evidence/STATEMENTS.md), [new compile receipts](BORROW-FIX-ROUND23-20261118-evidence/COMPILES.json), [axiom audit](BORROW-FIX-ROUND23-20261118-evidence/AXIOMS.md), [ordered path](BORROW-FIX-ROUND23-20261118-evidence/LEAN-PATH.txt).

## Adopted occurrence contract and local consequences

[Owner decisions 12–13](../OWNER-DECISIONS-20261118.md#12-to-15-four-standard-library-sdk-and-runtime-rows-adopted-owner-19-november) are the authority. Item 12 is the existing `AspisRefine.BorrowFix14.PubkeyBytesTotality14` in `AspisDepositConsistency14.lean:13`, now adopted. Its definition is reused unchanged.

Item 13 says: “Each distinct account address handed to a program has its own data and its own borrow state; two different addresses never share them.” The new `AspisContracts.EntryAccountSeparation.poolAccountsAt23` in `contracts/EntryAccountSeparation_poolAccountsAt23.lean:12` is its occurrence form for this one eight-account Pool invocation. For indices i,j, unequal account keys imply unequal carried data handles and unequal designated per-account guards. The guard family is this invocation's supplied family used by Obs14, not a quantifier asserting separation for arbitrary unrelated guards. No statement is made about an address listed twice, no equality is inferred from repeated keys, and no cross-invocation state relation or borrow success is asserted.

`AspisDepositAccountSeparation23.lean:10` (`dataHandlesDistinct14`) and `:21` (`refGuardsDistinct14`) prove the two injectivity conclusions from exactly that contract and the injective eight-key family. If data handles or guards coincide, distinct positions would give distinct keys, contradicting the corresponding separation clause. These are local consequences of an adopted runtime contract, not new SDK axioms or complete source refinements. No Obs or successful borrow equation occurs in either proof.

The contract is instantiated on `a = Accounts13 pool token loader raw`, the actual entry family of the witness. Accounts13 preserves every key and data handle; hence the same key injectivity hypothesis and the derived data injectivity apply to raw as well. Repeated lane/page reads still use the identical guard and release function for their repeated index.

## Exact premise change and witness

New theorem: `AspisRefine.BorrowFix23.relative_whole_and_consistent23`, `AspisDepositRelativeWitness23.lean:24`.

Before: `relative_whole_and_consistent17m` takes `keyReturnTotality14 : PubkeyBytesTotality14`, `dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data)` and `refGuardsDistinct14 : Function.Injective g`, alongside its other premises.

After: the byte predicate is cited as adopted item 12 (`adoptedBytes`); the two injectivity arguments are absent. The theorem takes one adopted item-13 occurrence `separation : poolAccountsAt23 (Accounts13 pool token loader raw) g` and derives both old arguments before applying the accepted witness. This is a discharge of the unadopted boundary through explicit adopted contracts, not a proof of SDK totality or runtime fidelity from pure Lean logic. Adopted rows remain visible hypotheses.

The unchanged conclusion selects the zero key, seven compatible key representations, the actual 384-byte master and 768-byte entry-lane encoder outputs, loaded inputs, root bytes and 8256-byte page image. It proves the master-value identity, ObsConsistent13, own-cell agreement at all eight positions and the seven byte-return equations before taking the conditional S2/Obs14 boundary. From that boundary it returns HandlerSuccess10, HypothesesExceptHandler10, Antecedent16, TokenFrame17m and WritePhysicalAdmission16 for the SAME WitnessRoot10. Source/vault amounts are the accepted one-unit 1→0 / 0→1 values. The background bank remains arbitrary.

The entire five-stage source composition and handler are reused from rounds 14–15 and 18. POOL-HASH's corrected one-unit request and emitted fixed-table theorems remain in the dependency closure. The refuted wide-request and arbitrary-empty-table targets are not reinstated. The independent finite check is preserved exactly and still precedes Obs14; it is not inferred by assuming Obs14.

## Every remaining hypothesis by class

All value parameters are shown in full in STATEMENTS.md. Pool/Token/loader/vault-authority keys, raw infos, four 32-byte bindings, five bumps, base account, arbitrary background bank, Rent/runtime, lamport-cell interpretation, guards/releases and clone backwards functions are supplied values. Supplying those carriers does not assert a successful external call.

| Class | Remaining proposition | Authority and use |
|---|---|---|
| Adopted argument-determined row | `fixed : Fixed10` | Unchanged round-10 conjunction; every component is expanded below. |
| Adopted SDK row | `adoptedBytes : PubkeyBytesTotality14` | Owner item 12; selects compatible byte representations independently of Obs14. |
| Adopted runtime occurrence | `separation : poolAccountsAt23 a g` | Owner item 13, for this invocation only; derives both injectivity conclusions. |
| Adopted std row | `chunks : CoreSliceIteratorModel.poolChunksM31_12` | Owner item 11; field-word iterator projection and totality, used by the proved note computation. |
| Domain | `programsDifferent : pool ≠ token` | Distinct program domain, unchanged. |
| Domain | `unique : Function.Injective (fun i => (raw i).key)` | Eight distinct supplied addresses, unchanged. |
| Domain | `tokenKey : (raw 7).key = token` | Token-program position, unchanged. |
| Domain | `nonzeroKeys : NonzeroKeyDomain14 token raw` | Master, mint and Token differ from the zero-byte constructor key; original nonzero identity domain. |
| Domain | `nonzeroBindings` | Each of deployment, registry, authority and binding differs from 32 zero bytes; unchanged master-codec domain. |
| Conditional adopted SDK row | `PoolBorrowCarried cells` | S2TrustedSdkBorrow; successful reads are of their own carried cells. Taken after cells are constructed. |
| Conditional adopted SDK row | `poolAccountInfoClone` | S2TrustedSdkBorrow; successful clones share the supplied info/cells. |
| Conditional observation boundary | `Obs14` at the selected values | Explicit primitive observations under the adopted rows and runtime join; expanded below. No deployed-observation existence is proved. |

Fixed10 has eleven components: `poolPubkeyEq`, `poolPubkeyBytes`, `poolAccountMeta`, `poolSliceArrayEq`, `poolSliceArrayNe`, `poolIsOkAnd`, `poolResultOk`, `poolDeposit10`, `poolAsRef10`, `poolFind10`, `poolChunks10`. Their classes, respectively: SdkTypeModels (equality and byte inverse/construction), SdkInstructionBuilders (metas), CoreArraySliceOps (two comparisons), CoreOptionResultCombinators (three predicates), SdkTypeModels (conditional as_ref), SdkAddressDerivation (find/create projection), CoreSliceIteratorModel (successful byte-iterator projection). The adopted texts and exact predicates are unchanged from the round-10 and round-14 records. No stronger class-wide totality is inferred.

Obs14 is the unchanged conjunction of ObsLoad13, ObsSelect14, ObsPlan14, ObsSettle14, ObsWrite13, three eight-entry metadata families and the two height observations. Its primitive families are: master/lane/page/mint/source/vault borrows and matching dereferences; master/lane/Token bytes and the mint/source-authority/vault-authority constructors; two stored-bump CREATEs and page/vault/authority FINDs; Token and loader constants; clones in order 4,3,6,5,7; one unsigned invoke-copy-two at indices 0 and 2; three writes (lane 0..768, page 128..160 and 56..58); data_len/data_is_empty/lamports at each entry info; observed stack height and transaction-level height 1. The exact repeated arguments, returns and row quotations are the accepted [round-14 inventory](BORROW-FIX-ROUND14-20261118.md#final-obs-and-its-independent-finite-check) and [round-12 external-site table](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md). Same arguments retain the same answers, including releases. There is no assumed successful Aspis helper.

EntryData, EntryLamports, EntryOwner, ReadMetadata10, the one reached copy and amount effect, the three write rows, source/event identity, reached root, dispatcher height and all-calls-success are generated members of HypothesesExceptHandler10/Antecedent16, not additional assumptions of this witness. Their semantics and physical interpretation remain the adopted join boundary. TokenFrame17m is established on the constructed trace. The complete Layer 1 theorem consumes the corresponding adopted once-per-occurrence rows on a deployed invocation.

## Admission and accepted receipts reused

The admission proof `write_physical_admission17m` remains `AspisDepositAdmission18.lean:38`. It obtains source write bounds/length reads, links them to entry data, uses RuntimeCpi R:131 at the one Token CPI's instruction METAS, proves lane/page unpassed from the eight keys and the emitted TransferChecked instruction, then transports the bounds through preceding writes. It never universally varies the CPI pre-state.

Reused exact-source X21 evidence in [round-18 COMPILES.json](BORROW-FIX-ROUND18-20261118-evidence/COMPILES.json):

| Target | Accepted attempt | Purpose |
|---|---|---|
| AspisDepositAdmission18.lean | BFIX18-metas-admission-03 | Derives WritePhysicalAdmission16 from the adopted METAS frame. |
| AspisDepositLayer1Statement17m.lean | BFIX18-deposit-layer1-02 | `deposit_layer1_17m : Statement17m`, complete Layer 1 theorem. |
| AspisDepositRelativeWitness18.lean | BFIX18-deposit-joint-06 | Same common execution and independent finite check, admission included. |
| AspisWithdrawLayer2Plug18.lean | BFIX18-withdraw-plug-01 | `deposit_layer2_plug17m`, corrected one-deposit consumer. |

The [round-15 receipts](BORROW-FIX-ROUND15-20261118-evidence/COMPILES.json) supply `closed_targets15` and the computation-premise discharge; the [POOL-HASH round-3 receipts](POOL-HASH-ROUND3-20261118-evidence/COMPILES.json) supply its fixed-table/codec predecessors. These are reused evidence, not new compile runs.

## Exact proposed VAULT-CONS review scope

For the landing lead to put to the owner: lifting VAULT-CONS for this result would cover the **ExistingSamePage deposit execution kind only**, at pin 25693841f3e, under Statement17m's adopted rows, eight-key and branch/Token domains, accepted depth observation and runtime identification. The Layer 1 conclusion is the six unchanged local physical clauses (RootSuccess, Endpoints4, Frames4, Nested4, TokenEffects4, Scope4), with the entire source-determined TransferChecked instruction, ordered account infos, receipts and vault derivation. This round supplies the complete relative joint satisfier under adopted rows and a separately proved consistent observation boundary.

The transaction consequence is precisely the existing `deposit_layer2_plug17m` correction of `deposit_layer2_plug11`: ONE committed transaction whose sole root is this deposit, with exactly one Pool invocation in the full tree. The plug additionally requires System≠Token, adopted preprocess13, commitment, complete root enumeration and the singleton root identity, Thread21, and exact scoped receipt assembly. It concludes PhysicalTransaction and, through layer2_proved7, SolvencyConclusion4 for `[rss]` and the actual transaction before/after states: initial vault amount plus counted deposits is at most final vault amount plus counted debits. It does not cover a transaction with additional root instructions or supply those transaction identifications from handler success alone.

Still suspended/out of scope: other execution kinds (fresh-page deposit, rollover, withdrawal, transfer); P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. Neither this record nor the adoption of rows 12/13 lifts any suspension. Only the lead's review of the complete Layer 1 theorem plus its joint satisfier can authorize a lift. The overall source-to-model security target remains open.

## New validation and resources

Merged origin/future-version first; already current at b61b355e484. The later merge d6fe1428910 incorporates the unrelated RR round-180 sources and lead records; no deposit dependency changed, so its compiled evidence is reused. Read the full governing AGENTS.md, the round-10 through round-22 lead reviews, round-10 through round-14 records and Lean sources, POOL-HASH's three lead reviews and round-3 record, and the round-12 external-site table. The X21 pin is 25693841f3e; installed Pool Funs/Types hashes were rechecked as `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.

The existing runner and reference links were reused. Own objs-x21 first, followed by the read-only phash, state-rekey, rekey, vault, vcons, sraw overlays and the X21 joint roots; no retired lane overlay is used. The committed ordered path-list SHA256 is `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`. Each new compile has its exact committed source digest/revision and ordered relative LEAN_PATH in COMPILES.json. Raw logs remain on the build host under the lane's receipts directory.

| Target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---|---:|---:|
| contracts/EntryAccountSeparation_poolAccountsAt23.lean | BFIX23-contract-01 | 0 | 0:00.89 | 2681004 | 0 |
| AspisDepositAccountSeparation23.lean | BFIX23-separation-01 | 0 | 0:01.51 | 4611300 | 0 |
| AspisDepositRelativeWitness23.lean | BFIX23-relative-witness-01 | 0 | 0:01.72 | 4745140 | 0 |

Smallest new module first, then its two local consequences, then the joint witness. HOLD was absent before each launch. Each compile ran alone in an eight-GiB capped slot, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Three attempts, all exit 0, no raised limits. No unchanged compile, full replay, heavy arithmetic, Rust, Aeneas or SBF job was run. No new counterexample or unmet sub-claim arose.

All three new top theorems printed axioms. The two separation theorems use propext and four emitted type carriers. The final witness prints the same three logical axioms and 52 pinned emitted declarations as its predecessor; every external is individually mapped in AXIOMS.md. No new axiom is introduced.

New sources/evidence/round record only, with the expressly requested Round 23 append to the lane index. Mac free space was checked before every commit and merge, above 160 GiB. No wallet, key, funds or authority operation occurred.

landing check exits 0.
[LANDING.json](BORROW-FIX-ROUND23-20261118-evidence/LANDING.json).

Remaining blocker: explicit lead review of the adopted-row occurrence encoding and the complete ExistingSamePage Layer 1 theorem plus this joint satisfier, before any decision on the scoped VAULT-CONS lift. Next deliverable: the landing lead's review and owner disposition of that exact scope; all other re-establishments remain separate work.

Status: target not yet established.
