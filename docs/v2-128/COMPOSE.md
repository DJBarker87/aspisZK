# PIN-5 security on a shared execution

I proved a conditional security theorem for a single experiment and specialised it to the recorded PIN-5 withdrawal. For this payment I constructed the two bounded owner programs, checked the public statement and reduced the replay condition to one visible list of hash requests. The remaining question is whether the same execution supplies both the translated Pool effects and the running prover law.

## Statement

In [Compose.lean](compose/Compose.lean) I proved the following theorem.

```lean
theorem v2_composed_security_pin5 (E : Experiment R I V h m Q k)
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t)
    (crypto : E.CryptoAssumptionsD1 t) : E.Security t
```

In [Experiment.lean](compose/Experiment.lean) I draw the coins, independent uniform wallet keys and uniform oracle words once. The adaptive byte user consumes the words. The client submits up to `k` offers from its view. I recover the Pool execution, including its initial and final states, from that same output. The visible requests must form a sublist of the full byte trace. I use the same map from output to execution on both sides of the privacy comparison.

Let

\[
 S(Q,k)=Q\,2^{-133.6}+k\,2^{-133.5}
   +\frac{\binom{Q}{2}+Q(Q+1)}{2^{256}},\qquad
 L(v)=\min(1,v/2^{128}),\quad v=t+16h+64k+64.
\]

The last summand in \(S\) accounts for SHA-256 collisions and advance references in this log. I proved the rounded byte-sampler coefficient in [SoundPerProof.lean](compose/SoundPerProof.lean). The underlying exchange estimate already suffices without the nonnegative submission term. Neither the soundness estimate nor the funds conclusions include the privacy campaign charge or a union over protected owners.

1. **Extraction.** With probability at most \(S(Q,k)\), some settled query lacks an authorised matching offer and extracted witness. I require the Pool's `AcceptedW24`, the actual invocation, agreement with the submitted public data and proof, and acceptance on the recorded trace. I obtain a witness from `runBatch` on these bytes with the model's claims, order and stopping counts. It satisfies `D1AirRelation` and `SpendHolds`. For matching bytes issued by the linked honest attempt under its execution premises I also prove the prover layout and length of 65,372 bytes. I make no assertion about calls outside the settlement log.
2. **No double spend.** The Pool identifiers are distinct, initially fresh and occupied at the end. Old markers persist.
3. **Conservation.** Final vault cash plus outflows equals initial cash plus inflows. For note conservation I additionally require a history of openings, binding to identifiers, splits, issuance, pair collision resistance and exclusion of zero pair leaves. In [Inventory.lean](compose/Inventory.lean) I include the opening balance in issuance. In [AuditProbe.lean](compose/AuditProbe.lean) I proved that the old formula would force final cash to be at least initial cash. Deriving the inventory from the extracted D1 witnesses remains open.
4. **Custody.** For every spend I obtain the matching verifier call and agreement of the two crate bindings. A strict cash drop requires a positive payment or fee on such a call. Outside the exceptional exchange event I extract from that call.
5. **Redirect resistance.** For one protected input fixed before sampling, the probability of an authorised offer with fresh public bytes and the protected serial is at most \(S(Q,k)+3L(v)\). Two bounded programs output the key and salt of a fresh opening. A different opening gives a nullifier collision. The same opening gives a key hit, bounded by single-target Pre plus PRF via EXTRACT10. I use the 128-bit work convention in [Bound.lean](joint/Bound.lean) for these three assumptions.
6. **Privacy.** I proved `Close` for the observed law including the execution and the simulator with the same public projection. I fixed the free dimension at 8,246 and the four privacy parameters at \((2^{20},2^{96},2^{20},2^{20})\). For this distance I proved an upper bound between \(620900/10^{45}\) and \(620901/10^{45}\), approximately 130.24 bits. The bound applies to the seeded model under the coupling.

## Refinements and hypotheses

| Item | Status and scope |
| --- | --- |
| BCH25 Theorem 4.6 over G | Discharged by [BCHLink.Proximity](bchlink/BCHLink/Proximity.lean) from ArkLib. I applied `v2_proximity` inside the exchange reduction in [Security.lean](compose/Security.lean). |
| Verifier | Discharged at the exact recorded-handler type by `V2.Refine.Iff.verify_iff_model_recorded_pure` in [RefinementInterfaces.lean](compose/RefinementInterfaces.lean). I derived trace hygiene on the covered event, transported the packing and used Option B3 occupancy without either lane-9 sentinel. |
| Prover | Discharged at the exact conditional types of `prove_f5w24_attempt_refines_wire_of_valid`, `Withdrawal.attempt_layout` and `Withdrawal.driver_stop` in [Prover.lean](compose/Prover.lean). I retained `SingleOracle inst hash O` and the 13 library contracts for comparison, range containment, fresh insertion, zeroizing, box initialisation, reserve, truncate, clear, error testing, sorting, deduplication and both bit reversals. Success, fast SHA agreement, terminal evaluation, material and draws, sum and replay obligations remain premises where required. A retry stopping rule does not establish the distribution of the host prover. |
| Runtime | In [Replay.lean](compose/Replay.lean) I derived recorded acceptance by induction on the verifier execution. The [generated adapter](compose/interfaces.py) retains every conjunct of [funds10/Adapter.lean](funds10/Adapter.lean) and identifies the statement, slices and proof in the successful call. The general result assumes a translated history and replay agreement for each sample. |
| Owner reduction | The general theorem assumes two programs that recover the exact opening of each fresh authorised extraction. For the redirect event I proved that a candidate with the same serial suffices whenever the fresh offer matches the target. The extraction clause still requires the full D1 witness from the submitted bytes. |

## The recorded withdrawal

The [signed LiteSVM measurement](FUNDS10.md) for Chain Step 3 was 1,264,808 CU. The vault fell from 970,000 to 683,000 units, with 250,000 paid to the recipient and 37,000 to the fee account. I checked agreement between the two recordings on the nullifier, pool, destination, fee account and amounts. I also checked the 429 request bytes and four trailing hints against the [signed instruction](funds9/withdrawal.json).

In [Linked.lean](compose/Linked.lean) I fixed the payment and envelope before drawing the wallet key. I proved public validation, including the frontier update. For the two programs I used the key and salt from the public test vector. I [reconstructed](compose/serial.py) the twenty input words from fixed cells in rows 412 and 428 and proved in Lean that their two Poseidon2 blocks give the submitted nullifier. Each program loads one literal and reads no wallet port. I proved an interpreter charge of 128 per literal, hence 256 for the pair and 400 including the 144 units of [EXTRACT10](EXTRACT10.md) overhead. These are model prices.

For this fixed payment I can use the same candidate on every tape. Equality of the candidate and the protected input entails an owner hit. Distinct inputs on a match give a nullifier collision. For the stronger opening requirement on this recording, the remaining equality is that every fresh authorised extracted opening equals this key and salt. For variable payments one still needs two programs chosen from the coins and oracle tape before the wallet draw, with a common bound on their combined bill. They must reproduce the serial on every fresh authorised extracted target match, or the entire opening for the original theorem.

### Numerical hypotheses

In [Withdrawal.lean](compose/Withdrawal.lean) I specialised to one owner, one protected input, one submission and \(Q=2^{96}\). I used the designers' 128-bit claim for width-24 Poseidon2 over M31 with eight full and 22 partial rounds as the reference level. I assumed at most \(400/2^{128}\) separately for random-input owner preimages and single-key PRF advantage at work 400. The PRF covers the joint owner, serial, change and recipient interface. I also assumed at most \(400/2^{128}\) for a collision between the fixed serial input and the registered input under a uniform wallet key. These specific inequalities require assumptions beyond the [parameter choice](PROOF128.md#poseidon2-assumptions-and-generic-bounds).

For SHA-256 I used the \(2^{128}\) collision work scale and the existing random oracle for the byte trace. The denominator \(2^{256}\) in \(S\) accounts for uniform 256-bit replies. Collision resistance alone would not justify the random oracle. Under these hypotheses I proved

\[
 \Pr[\text{failed extraction}]\le S(2^{96},1)<2^{-37},\qquad
 \Pr[\text{redirect}]\le S(2^{96},1)+1200/2^{128}<2^{-36}.
\]

For derived keys I used the 13 December HKDF-SHA256 PRF assumption for the redirect event, with one user and four domain-separated derivations. The assumption bounds the absolute change in probability by \(4(t+q)/2^{128}\) at work \(t\) and \(q\) queries. The oracle tape stays independent. With the illustrative allowances \(t=2^{112}\) and \(q=2^{96}\) I proved a conditional redirect bound below \(2^{-13}\). I have no measurement of that distinguisher's work. This transfer makes no statistical privacy claim for derived keys.

### Existence of the joint experiment

In COMPOSE3 I used the 16 December rule only in [NonVacuity.lean](compose/NonVacuity.lean). I assumed a top-level stack height of one, clearing zero bytes of return data, and one successful Clock and Rent read apiece. I derived entry and dispatch to the ASQ2 handler from the instruction bytes and the translated terminal call. In [Isolation.lean](compose/Isolation.lean) I checked both security statements before importing the witness module. The opaque stack syscall occurs in the axiom lists through the definition of execution. Neither theorem assumes that it succeeds.

I constructed the seven account keys and both vault images using the SDK byte round trip. For supported client coins I proved support for every wallet key and oracle tape. I then fixed the submitted proof bytes and selected a singleton spend when the visible request list equals the chosen list, leaving the state unchanged otherwise. Using cache consistency and inclusion of the visible requests in the full trace, I [proved replay](compose/Visible.lean) from the digests in that one list. Under the hypotheses below, `joint_withdrawal` gives all six clauses and a supported withdrawal with its authorised serial equal to the protected serial. Extraction on that sample remains conditional on avoiding the failure event.

### The recorded withdrawal (COMPOSE4)

**Measured.** In the [signed LiteSVM run](funds9/withdrawal.json), verification and settlement together used 1,264,808 CU. This left 35,192 CU below the limit on that transaction. I reused the receipt and checked the [Step 3 files](b3replay/chain-fixtures) against its hashes. The 433-byte instruction consists of a 429-byte ASQ2 request followed by the four bytes 255, 0, 254 and 253. The staged account contains the 848-byte candidate state followed by the 65,372-byte proof. The SHA-256 digests of the proof and the return are respectively `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` and `b83982f3be0880efc9e2275cfdf512610ec245e7211bb3449adc01bd2b5d57d6`.

**Proved.** A 792-byte return is impossible on this path. In [ReturnLength.lean](compose4/ReturnLength.lean) I proved that the PIN-5 decoder rejects every length other than 888. The eight bytes `ASR24V01`, a 32-byte binding hash and the 848-byte state account for the full return. Every `AcceptedW24` spend has this length. Under the adopted SDK rows, `no_short_payout` excludes a Pool spend with 792 return bytes.

I checked the canonical slices, statement and payment validation in [Caller.lean](compose4/Caller.lean) and [Valid.lean](compose4/Valid.lean). For the recorded proof the one model acceptance statement in [Sample.lean](compose4/Sample.lean) is

```lean
def Fixture (z : Trace) := Iff.ModelAccepted pay envelope z.length z withdrawalProof.data
```

I applied `verify_iff_model_all_interfaces` to this statement under the SHA and allocation contracts, trace agreement with SHA and the four conditions of `CleanTrace`. I obtained both translated acceptance and inclusion of all executed verifier requests in the same list. For any such list of length at most \(2^{96}\), I [constructed an oracle tape](compose4/Tape.lean) with that visible list, including repeated queries. In the resulting experiment I fixed the registered salt, the protected key on the supported sample, the public payment and the proof bytes. I proved equality of the protected and submitted serials. The same payment could be submitted with different staged bytes.

**Conditional Pool execution.** In [Step.lean](compose4/Step.lean) I derived the translated entrypoint call, `processAtW24` and `AcceptedW24` from individual subcalls. In [Handler.lean](compose4/Handler.lean) I used the returning verifier program ID as well as the bytes. In [Bridge.lean](compose4/Bridge.lean) I proved agreement of the effect link with that same call by determinism of the subcalls. The [two plans](compose4/Plans.lean) use 250 and 37 payment units, each worth 1,000 base units. Given the signed calls, readbacks and validation equations, I [derived](compose4/Custody.lean) the successive vault balances 970,000, 720,000 and 683,000. In [Settlement.lean](compose4/Settlement.lean) I used the same mint, vault, authority and token program for the fee, with the payout account as destination.

I proved the 40-byte encodings of the nullifier and next root using [one symbolic iteration](compose4/Encode.lean) for each of the ten words. I [derived the write routine](compose4/FinalWrites.lean) from the three length checks, page selection inputs and four external writes. I [constructed the final state](compose4/Writes.lean) with the 928-byte lane, the new root at page offsets 144 to 183, the count three at offsets 56 and 57, and the 48-byte occupied marker. These writes preserve the vault. I separately checked the six signed SPL images and reconstructed the pre-payment page hash in [stage.py](compose4/stage.py).

**Joint sample.** In [Joint.lean](compose4/Joint.lean) I proved a necessary and sufficient condition for `Runtime` of the constructed experiment, given the Pool step, SDK and shared external contracts, verifier assumptions and fixture above. Every actual call in `Invoked` for this request and return must satisfy `CommonCaller` for the payment and have the recorded proof bytes. Necessity follows by applying runtime replay at the supported spend. For sufficiency I applied the verifier equivalence separately to each matching call. This gives all its requests on the same visible list. The cache gives the same replies throughout the full trace, including on repeated requests.

In [stage.py](compose4/stage.py) I generated `V2.Compose.Step3.recorded` by applying `step` and `joint` with the same parameters. The conclusion includes a supported sample, a translated history on its initial and final states and the three vault balances. Authorisation on this sample still requires the agreement above. The hypotheses include the subcalls in `step`. I have not proved their joint existence. In particular I cannot reduce this instance to just `ProverRefinesModel5` and `Fixture`.

### Signed account snapshots and joint withdrawal (COMPOSE5)

**Measured.** I reran Step 3 in LiteSVM with signature verification enabled, fee 37 and the PIN-5 executables. Verification and settlement in one transaction after staging used **1,264,808 CU**, leaving 35,192 CU below 1,300,000. I compared the whole [earlier receipt](funds9/withdrawal.json) after omitting the timing line. All other fields agreed. I changed the simulator host only. I made no changes to either executable or to the release tree.

I recorded [the trace](compose5/evidence/trace.json) just after each instruction context was pushed and just before it was popped. There are six pairs of records, for the carrier, Pool, marker creation, verifier and two SPL transfers. Each contains the instruction, program, return program ID, return bytes and all instruction accounts in order. For each account I recorded its key, owner, lamports, rent epoch, signer, writable and executable flags, data length and SHA-256. The files in [bytes](compose5/evidence/bytes) have the corresponding digest as their name. The SHA-256 of [SHA256SUMS](compose5/evidence/SHA256SUMS) is `110ee01ffec154c2e26cc5f34c157c759329a55a33fa23172d7b97484f1fa5e3`. The digest of the trace is `8f92265d9e337bed198bdc17fd4eff0ceee8c9637007ab9c7952b8bd8703ed43`.

The verifier returned 888 bytes under its own ID. The Pool returned identical bytes under the Pool ID. I checked this at both return points. The registry and entry contain the simulator's distinct mock executable hashes, 32 repetitions of `a5` and `5a` respectively. I checked the ELF digests separately. These mock fields cannot establish compiled correspondence.

I independently [checked](compose5/check.py) the 1,263 SHA-256 answers against the packed REFINE10 table, the three public slices, staged proof, return binding, delivery digest, marker seed and address, selected registry fields and every Pool post-image. Only slots 2, 3, 4, 5, 12, 13 and 16 changed. The payer funded the marker with 1,224,960 lamports. The following balances are in token base units.

| Account | Entry | After recipient | After fee |
| --- | ---: | ---: | ---: |
| Vault | 970,000 | 720,000 | 683,000 |
| Recipient | 23,000 | 273,000 | 273,000 |
| Fee destination | 54,000 | 54,000 | 91,000 |

**Proved under the hypotheses below.** In [Withdrawal.lean](compose5/Withdrawal.lean) I proved `V2.Compose.Step3.Capture.jointWithdrawal`. I constructed a supported sample, a translated Pool history with one withdrawal, the three vault balances and the actual and recorded verifier calls on the same public data and proof. I also derived `AcceptedW24` and equality of the submitted and protected serials. This is a conditional existence result.

* I [generated](compose5/generate.py) the 19 entry records and [proved](compose5/Accounts.lean) their agreement with the initial state for any handles with the specified projections. I proved injectivity by distinguishing the first two key bytes, then proved the [translated uniqueness loop](compose5/Unique.lean). I checked the input identities, payer, system account, account positions, owner and loader tests, and proof account constraints, conditional on the specified decoders and registry selection.
* I proved the [carrier check](compose5/Carrier.lean) from both instruction ranges in the 1,573-byte sysvar and the digest of the 192-byte suffix with its domain. I checked the [root page](compose5/Header.lean), including the live root at offset 104 and all 5,040 unused bytes. I decoded the serial and root one word at a time. I [packed](compose5/Pack.lean) four seven-byte blocks of the marker hash into 32 seven-bit digits and derived marker preparation from the exact system call and readback.
* I proved the mint and token parsers, both [custody plans](compose5/Custody.lean), the [exact delta checks](compose5/Delta.lean) and [settlement](compose5/Signed.lean). In the fee plan I distinguished the entry vault balance from the balance after payment. I used 720,000 for the second debit. In [Concrete.lean](compose5/Concrete.lean) I derived the lane, page and marker write effects.
* I used `fixture_true_iff_true` in [Frozen.lean](compose5/Frozen.lean) for model acceptance. I extended the consistent finite log by an arbitrary function outside its domain and proved trace agreement. The SHA syscall law for this extension remains explicit. I proved the [forwarded account projection](compose5/Forward.lean) in order 10, 0, 1, 2, 7, 8, 17, the [statement construction](compose5/Statement.lean), [adapter execution](compose5/Adapter.lean) and [exact invocation](compose5/Invocation.lean). I checked the 429-byte request and the shared binding input, constructed the 888-byte return and matched it to the tagged CPI result. The opaque CPI success row alone would give no translated verifier execution.

**Witness conditions.** The recorded bytes fix the values of the borrows. The translated `Rc`, `RefCell` and `Ref` types are opaque (`AspisV2/TypesExternal.lean`, lines 34, 41 and 62). I have no construction of these types from bytes alone. I require [handles](compose5/Accounts.lean) with the recorded projections and the SDK and shared external contracts, including key conversions, derived addresses, clock, rent, reads, metadata, allocation and SHA. I used the following successful external actions only for the sample.

| Call | Exact scope | Source in `programs/aspis-pool/src` |
| --- | --- | --- |
| [Marker](compose5/Creation.lean) | 124 instruction bytes, four infos, one 48-byte copy at index 1 | `account_write.rs` lines 146–166 |
| [SPL](compose5/Signed.lean) | Two 10-byte checked transfers, five infos each, 165-byte copies at indices 0 and 2 | `vault.rs` lines 727–743 and `account_write.rs` lines 194–225 |
| [Verifier CPI](compose5/Cpi.lean) | Seven read-only metas, eight infos, 429 input bytes and 888 return bytes from slot 9 | `account_write.rs` lines 228–235 |
| [Writes](compose5/Concrete.lean) | Lane [0,928), page [144,184) and [56,58), marker [0,48) | `account_write.rs` line 21 and `AspisV2Pool/FunsExternal.lean` line 293 |

I also required stack height one, clearing the return buffer and publication of the specified bytes. I did not add success hypotheses to either security statement.

### Closing the Pool-side withdrawal obligations (COMPOSE6)

**Measured.** With [signed.py](compose6/signed.py) substituting the pinned PIN-5 executable SHA-256 digests (`48502802…` for `aspis_pool.so` at registry offset 216 and `72256713…` for `aspis_r1_cost_probe_program.so` at entry offset 200) into the simulator fixture accounts, I reran the signed LiteSVM Step 3 withdrawal on the same three pinned executables without changing either executable or the release tree. The optimised host build finished in 55.03 seconds at 546,556 KiB peak RSS, and the signed LiteSVM run finished in 12.12 seconds at 70,364 KiB peak RSS with zero swaps ([run.txt](compose6/evidence/run.txt)). In [snapshot.py](compose6/snapshot.py) I verified that all six pairs of instruction contexts (`carrier`, `pool`, `marker`, `verifier`, `recipient`, `fee`) and all 32 byte blobs in [evidence](compose6/evidence/SHA256SUMS) agree identically with the COMPOSE5 capture after substituting those two 32-byte digests. The SHA-256 of [SHA256SUMS](compose6/evidence/SHA256SUMS) is `d87ebe40b473f18ba4bc952bb160ca5aecde1b74fb07f50d0f18fbc21a700a95`, and the SHA-256 of [trace.json](compose6/evidence/trace.json) is `35692fcafe478001cdd495561b971fad74808fdb2d5e0b6151d4795c79042ac3`.

**Proved.** All four Pool-side obligations left open by COMPOSE5 are now closed or reduced to their exact minimal condition on the real PIN-5 ELF-digest capture, assembled in `V2.Compose.Step3.Capture.jointWithdrawalClosed` ([Withdrawal.lean](compose6/Withdrawal.lean)):

1. **Twelve translated codec equations plus all four registry/entry decoders.** Using the chunked symbolic evaluator in [Machine.lean](compose6/Machine.lean), [Sizes.lean](compose6/Sizes.lean), [Chunks.lean](compose6/Chunks.lean), and the generator [codecs.py](compose6/codecs.py), I proved all seven Pool-side codec equations (`Decodes`: master, checkpoint, lane, request and return decodings; payment and updated-lane encodings) directly from `AspisV2Pool/Funs.lean` (`5b6689ea`), all five verifier-side decodings (`vRequestProved`, `vMasterProved`, `vCheckpointProved`, `vLaneProved`, `vAfterProved`) directly from `AspisV2/Funs.lean` (`323ccaad`), and all four registry/entry decoders (`pRegistryProved`, `pEntryProved`, `vRegistryProved`, `vEntryProved`) on the real-ELF bytes. When the naive interpreter evaluation of `PairForestLaneState24.encode` over the 928-byte output buffer hit the Lean heartbeat limit during `isDefEq`, I removed it from the generated file and proved the symbolic encoder lemma `encode_lane_of_tree` and `writeLane` in [LaneEncode.lean](compose6/LaneEncode.lean) (7.65 seconds, 2,852,648 KiB RSS). In [Codecs.lean](compose6/Codecs.lean) I discharged `decodesProved` and all nine companion equations using only `[propext, Classical.choice, Quot.sound]` (no `native_decide`, no huge `rfl`).
2. **Both registry authentication checks on real PIN-5 ELF digests.** In [RegistryAuth.lean](compose6/RegistryAuth.lean) I proved both `poolSelectionProved` (`AspisV2Pool.registry.authenticate_verifier_selection_v1`) and `verifierRegistryProved` (`AspisV2.r1_pool_adapter_w24.authenticate_registry_w24`) for every `slot : U64` on the real-ELF registry and entry accounts (`48502802…`, `72256713…`, flags `3#u8`, immutable registry and deployment bits set, `activation_slot = 0`, `retirement_slot = u64::MAX`), discharging the entire COMPOSE5 `Remaining` record (`remainingProved`). In [Hashes.lean](compose6/Hashes.lean) I additionally proved symbolically over the 12 cases of `keyOfSpec` that no key in the 1,263-entry `frozenTrace` has length 92, 216 or 489 (`frozenTrace_lookup_none_of_len`, three standard axioms), discharging `CarrierHash`, `SeedHash` and `digestRow` directly from `SHA (extendLog poolContinuation)` and `JointExternalAgreement24`.
3. **Joint realisability of opaque borrow handles and external witness rows.** In [Realisability.lean](compose6/Realisability.lean) I defined a parametric runtime interface (`ExternalRuntime`) and the conjunction (`JointObligations`) of the 19-slot `Handles` projections on the real-ELF snapshot, all eight owner-adopted rows of `AdoptedV1SdkRows24`, all ten cross-crate agreement rows of `JointExternalAgreement24`, `VerifierAllocations` (`120`, `64`, `60`), `SHA (extendLog poolContinuation)` simultaneously with all three Pool/adapter SHA-256 digests under one deterministic `hashv`, all 16 Pool and verifier PDA checks via nine pairwise distinct `(rawSeeds, prog)` entries under one deterministic PDA function, and every witness-only liveness row required by `jointWithdrawalClosed` (including both distinct 10-byte SPL `TransferChecked` calls, marker creation, verifier CPI and the four account writes). I proved `joint_external_realisable` by exhibiting the concrete Lean model `concreteModel` (`Pubkey := B32`, `Rc := id`, `RefCell := id`, `Ref := id`, `Rent := Unit`, `Hash := B32`), depending only on `[propext, Classical.choice, Quot.sound]`.
4. **Minimal reduction of `OtherCalls` and `Agreement`.** In [OtherCalls.lean](compose6/OtherCalls.lean) I proved unconditionally (`invoked_forced_fields`) that for every successful invocation `c` satisfying `Invoked (withdrawal k) c` (sharing the recorded 429-byte request and 888-byte return), ten of the twelve fields of `(c.pub, c.slices)` are uniquely determined by the translated adapter code itself: `payment`, `candidate_afterstate`, `output_lane`, `checkpoint_sequence`, `live_snapshot.{pool, deployment_domain, sequence, next_pair_index}`, `pay_bytes` and `afterstate_bytes`. Because `encode_result_w24` hashes `live_seq` and `pay_bytes` and copies `afterstate_bytes` rather than `live_tree_bytes` or `proof`, and `Invoked` existentially quantifies over the account slice and proof buffer, only the 848-byte `live_tree_bytes` (which fixes `live_snapshot.{current_root, frontier}` via `decode_lane_tree_of_live_slice`) and the 65,372-byte `proof` remain unfixed by the request and return bytes alone. I proved the exact equivalences `otherCalls_iff_two_slices` (`OtherCalls k ↔ TwoSliceAgreement k`) and `agreement_iff_eq_signed` (`Agreement k ↔ ∀ c, Invoked (withdrawal k) c → c = signedCall`), and propagated both into `jointWithdrawalClosed`.

### Remaining obligations

1. **Running-prover distribution coupling (`prover11`).** Supply the running-prover coupling on this same experiment, including honest data, seed law, entropy, masked execution and equality of the running marginal. Support of the chosen tape is insufficient. Applying the honest layout clause still requires successful issuance of these bytes.
2. **Existentially quantified other invocations.** For `jointWithdrawalClosed`, `F.Runtime` is proved equivalent to `TwoSliceAgreement k` (equivalently `∀ c, Invoked (withdrawal k) c → c = signedCall`). Closing this without assuming uniqueness of accepted proofs would require either binding `live_tree_bytes` and `proof` in the return data or narrowing `Invoked` to the executed CPI context rather than an arbitrary existential witness sharing the request and return bytes.

Target not yet established. The objective also requires a derivation of more than 128 bits of classical security without grinding, correspondence with the compiled programs and a worst-case bound of 1,300,000 CU for verification and settlement including Pool operations in one transaction after proof staging.

## Reproduction and audit

I used [V2-PIN-5](V2-PIN-5.md), verifier translation `323ccaad`, prover `6dd16b61`, Pool `5b6689ea`, verifier ELF `72256713` and Pool ELF `48502802`. The overlays leave the Rust base at `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. I compiled individual Lean files on BUILD_HOST as BUILD_USER using Lean 4.36.0-rc2, revision `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`. I used fresh private object directories and read-only PIN-5 dependencies. The HKDF convention is in `proofs/end-to-end/E2EHKDFKeyIndependence.lean` at `172f6c5e0f7`, lines 86–107 and 163–165.

From the repository root, set `STAGE`, `SNAPSHOT` and `REFINE9_BASE` to fresh locations and provide the three raw translation directories. Use the case-preserving archive for the Linux stage. The two dependency commits supply the prover and verifier sources.

```bash
bash docs/v2-128/pin_check5.sh .
python3 -B docs/v2-128/port5b/stage.py --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW" \
  "$STAGE" --tar "$STAGE_TAR"
mkdir "$SNAPSHOT"
git archive HEAD docs/v2-128 | tar -xf - -C "$SNAPSHOT"
git archive 89efab74ba94b5ccec98c43d39a4462b32a2a265 docs/v2-128/prover7 | tar -xf - -C "$SNAPSHOT"
git archive c9cf3c84d2b89133caf958fe410004297a0f8b63 docs/v2-128/refine | tar -xf - -C "$SNAPSHOT"
V2="$SNAPSHOT/docs/v2-128"
python3 -B "$V2/compose/refine9.py" "$V2/refine" "$STAGE/src" "$REFINE9_BASE"
```

For an existing same-pin verifier cache, omit the last command and use its root as `REFINE9_BASE`. Otherwise [refine9.py](compose/refine9.py) reconstructs the 255 source files in [refine9.sha256](compose/refine9.sha256) and their dependency order. Compile missing verifier modules in that order into a fresh private `lib` with the PIN-5 base, BCHLink and Aeneas packages on the Lean path. The last module is `iff/TopIff`. The source preflight needs no verifier objects.

On BUILD_HOST export `STAGE_TAR`, `POOL_RAW`, `VERIFIER_RAW`, `PIN5_BASE`, `REFINE9_BASE`, `BCHLINK_LIB`, `AENEAS_LEAN` and `LEAN_BIN_DIR`. Use separate empty directories for preflight and compilation. The [runner](compose/check.sh) checks hashes, generates the overlays and runs each named target with the following limits.

```bash
(cd "$PREFLIGHT" && bash "$V2/compose/check.sh" --preflight)
(cd "$BUILD" && bash "$V2/compose/check.sh")
# Single-file command used by the runner
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  lake env lean -j1 -M7000 -DElab.async=false -o "lib/$n.olean" "src/$n.lean"
```

### Measurements

At source revision `37a0a0853e20cde46f08c05c63cb29b423cab648`, I checked all 86 source hashes in a fresh preflight. Of the [86 receipts](compose/runs.tsv), I measured 26 Pool and 22 composition targets in this pass. All 48 exited zero in a combined 176.85 seconds, with peak RSS 5,109,068 KiB and zero swaps. For the 38 unchanged prover dependencies I checked both translation hashes and all source digests, reused the objects through `LEAN_PATH` and retained the measurements from `786643c35e8b274d1e32f27a0894dd464298b060`. I used `receipts.py --reuse-prover` to collect these results.

I also compiled [19 verifier dependencies](compose/verifier-runs.tsv) privately. All exited zero in a combined 165.27 seconds with peak RSS 6,431,768 KiB, zero swaps and eight linter warnings in `RevFinal`. The read-only forward cache groups the declarations in `OnlineRoots`, `OnlineReports` and `OnlineSlices` where the reproduction script uses imports. I regenerated those three groups individually with `module` in `refine/online_sources.py` at `c9cf3c84d2b` and compared their bytes. The other forward sources matched the manifest.

| Target | Exit | Wall seconds | Peak RSS KiB | Swaps | Axioms for the indicated result |
| --- | --- | --- | --- | --- | --- |
| `compose/Compose` | 0 | 1.85 | 5,041,292 | 0 | 117 for the headline |
| `compose/Serial` | 0 | 5.97 | 5,090,692 | 0 | 3 for the nullifier equality |
| `compose/Linked` | 0 | 3.77 | 4,915,296 | 0 | 3 for the cost equality |
| `compose/Withdrawal` | 0 | 2.12 | 5,066,184 | 0 | 117 for security |
| `compose/Isolation` | 0 | 1.68 | 5,039,676 | 0 | 117 for each statement |
| `compose/Visible` | 0 | 1.80 | 5,043,272 | 0 | 12 for log inclusion |
| `compose/NonVacuity` | 0 | 23.36 | 5,109,068 | 0 | 117 for the joint withdrawal |

The [58 composition axiom reports](compose/axioms.txt) include five declarations for the verifier refinement and 38 for the conditional prover refinement. The 117 include opaque SDK and library declarations. No report uses `sorryAx`, `ofReduceBool` or `trustCompiler`.

An earlier attempt to copy the prover signature exceeded the Lean memory threshold at 7,807,432 KiB, as did two diagnostic variants. I retained the replacement that uses the checked kernel types and constructor injectivity. Its original compilation took 2.25 seconds at 4,829,276 KiB under the same cap.

### COMPOSE4 reproduction

I used the gate above and the same pinned raw emissions. For the initial `port5b/stage.py --compiled-only --with-prover5` step I used the source snapshot at `ffee04ee8186e3211f1225e34b6adde19417935b`. The later `ParseRows` file lacks a delimiter that the earlier generator expects. The stage contained all 1,241 sources with the expected digests. For the rest I used the COMPOSE3 snapshot procedure above, with the `compose4` directory from this change. I kept the verifier and prover at `323ccaad` and `6dd16b61` throughout and compiled the Pool at `5b6689ea` privately.

Use the same environment variables as for COMPOSE3. With the [focused runner](compose4/check.sh), use separate empty directories for preflight and compilation. For a cache with grouped forward modules, check the three generated groups as described above. The runner expects the source layout produced by [refine9.py](compose/refine9.py). It compiles the targets individually in the order printed by `python3 -B "$V2/compose4/audit.py" --targets`.

```bash
(cd "$PREFLIGHT" && bash "$V2/compose4/check.sh" --preflight)
(cd "$BUILD" && bash "$V2/compose4/check.sh")
```

At source revision `44fcb87b75bf540aad584ac8b47138d7e9277b74`, I checked the [67 source digests](compose4/runs.tsv) in a fresh preflight. All 67 single-file compilations exited zero, with combined wall time 264.96 seconds, peak RSS 5,265,932 KiB and zero swaps. The 26 COMPOSE4 targets took 124.24 seconds. I used private objects with a 6 GiB high threshold, an 8 GiB limit and no swap. When the first read-only verifier cache became unavailable, I checked both base translation hashes and the 255 verifier sources including the three grouped files before using a second cache for the final checks.

| Target | Exit | Wall seconds | Peak RSS KiB | Swaps | Axioms for the indicated result |
| --- | --- | --- | --- | --- | --- |
| `compose4/ReturnLength` | 0 | 2.00 | 2,827,496 | 0 | 83 for `no_short_payout` |
| `compose4/Valid` | 0 | 3.82 | 4,962,764 | 0 | 3 for `caller` |
| `compose4/Sample` | 0 | 1.79 | 4,938,976 | 0 | 12 for `sample` |
| `compose4/Digests` | 0 | 9.38 | 2,891,908 | 0 | 3 for `root_encoding` |
| `compose4/Step` | 0 | 1.48 | 2,793,208 | 0 | 83 for `step` |
| `compose4/Joint` | 0 | 2.17 | 4,938,348 | 0 | 84 for `joint` |
| `compose4/Recorded` | 0 | 1.81 | 4,936,992 | 0 | 84 for `recorded` |

I recorded [51 axiom reports](compose4/axioms.txt). None includes `sorryAx`, `ofReduceBool` or `trustCompiler`. The [Pool](compose4/Isolation.lean) and [composition](compose4/SoundProbe.lean) probes checked the absence of the witness rows before importing the witness. For the full headline I checked the 86 original source digests and the 83 staged modules in the import graph of the earlier [Lean isolation probe](compose/Isolation.lean). No witness module occurs there. I verified the two original 117-axiom reports for each security statement against one another. I did not rebuild the unchanged prover or rerun the full headline.

### COMPOSE5 reproduction and audit

I used source revision `6be2634f12952d5b7f1c2ec3dee2bae8a4acbac4` for the final Lean sources. I ran the PIN-5 gate before staging. All 1,209 base and 32 prover source hashes matched in the fresh `--compiled-only --with-prover5` stage. I reused the COMPOSE4 generated sources after checking all 67 hashes and used fresh verifier and Pool object directories. I used the same Lean version, dependency pins and per-file caps as above.

For the signed run, start in a new private directory with private copies of the FUNDS9 `harness` and cached `target`, and unpack the unmodified `solana-program-runtime` 4.2.1 crate as `runtime`. Set `ELF` to the directory of the three pinned LiteSVM programs and `SIM_SIGNER` to the retained simulator signer. Invoke `bash "$V2/compose5/signed.sh"`. The [observer](compose5/observe.py) records the Step 3 instruction contexts in the host runtime. The [collector](compose5/collect.py) compares the receipt, copies the public bytes by digest and records timing separately. Compare `trace.json` and all its blobs. Timing can differ between runs.

For a source replay, use the COMPOSE3 snapshot commands above, keeping an unmodified copy of this revision's `docs/v2-128` as `CURRENT`. Use the COMPOSE4 preflight for `build/src` in a new parent directory and set `REFINE9_BASE` to its sibling `vref`. Generate the 255 verifier sources there using the earlier refinement snapshot. Add the 13 fixture sources from the current revision. The [manifest](compose5/verifier-runs.tsv) places `OrderedScaled` before `TraceFromClean`. Keep the original `CURRENT` for the SHA table check.

```bash
mkdir build
(cd build && bash "$V2/compose4/check.sh" --preflight)
awk 'NR>256 {print $1}' "$CURRENT/compose5/verifier-runs.tsv" |
while read -r n; do
  mkdir -p "vref/src/$(dirname "$n")"
  cp "$CURRENT/refine/$n.lean" "vref/src/$n.lean"
done
mkdir -p vref/b3replay
cp -R "$CURRENT/b3replay/chain-fixtures" vref/b3replay/
bash "$CURRENT/compose5/replay.sh" --preflight
```

For a cold replay omit `--preflight` on the last line. The [runner](compose5/replay.sh) checks the hashes before compiling each file separately. I tested its preflight in a second source directory. I collected the following results from the individual compilation logs using [audit.py](compose5/audit.py). I did not repeat the full replay.

| Targets | Files | Exit | Total wall seconds | Peak RSS KiB | Swaps |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Optimised host build](compose5/evidence/run.txt), Rust 1.94.1, three jobs | 1 | 0 | 47.90 | 542,580 | 0 |
| Signed LiteSVM run | 1 | 0 | 12.47 | 70,584 | 0 |
| [Private verifier dependencies and REFINE10 fixture](compose5/verifier-runs.tsv) | 268 | 0 | 1,605.97 | 6,815,952 | 0 |
| [Pool and composition including COMPOSE5](compose5/runs.tsv) | 113 | 0 | 495.61 | 5,257,848 | 0 |
| COMPOSE5 subset | 52 | 0 | 228.32 | 5,156,236 | 0 |
| `compose5/Withdrawal` | 1 | 0 | 3.24 | 4,967,576 | 0 |

Two earlier attempts to reduce slices of the 66,220-byte account reached Lean's internal memory threshold after 60.11 and 58.40 seconds at 7,168,568 and 7,168,644 KiB respectively. I replaced that reduction with [symbolic prefix and suffix arguments](compose5/Slices.lean). The file then compiled in 41.93 seconds at 5,083,848 KiB. I stopped a slow sysvar reduction and indexed the individual 128-byte chunks. The revised [sysvar proof](compose5/Sysvar.lean) took 7.19 seconds at 5,104,084 KiB.

I collected [96 axiom reports](compose5/axioms.txt). The counts include 14 for `settled`, 38 each for `adapter_run` and `signedInvocation`, and 84 for `jointWithdrawal`, including opaque external declarations. No report contains `sorryAx`, `ofReduceBool` or `trustCompiler`. I [checked](compose5/Isolation.lean) the absence of the entire witness namespace before importing it and printed the axioms of `processAtW24_sound`, `Experiment.sound` and `Experiment.authorised_of_spend`. I also checked the original 86 source hashes, the 83 modules of the headline import graph and both earlier 117-axiom reports for each security statement.

### COMPOSE6 reproduction and audit

I ran `bash docs/v2-128/pin_check5.sh .` (38 passed, 0 failed) before building. On BUILD_HOST as BUILD_USER I created a fresh scratch object directory (deleted after completing the audit) and placed verified read-only PIN-5 caches on `LEAN_PATH` after checking all four translation SHA-256 digests (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`, plus the PIN-5 verifier/REFINE10 and Pool/FUNDS10 objects). I regenerated `compose5/Snapshot.lean` from `compose6/evidence` via `python3 -B docs/v2-128/compose6/snapshot.py`, generated the 80 chunked codec modules via `python3 -B docs/v2-128/compose6/codecs.py`, and compiled every `compose`, `compose4`, `compose5` and `compose6` module individually under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` using Lean 4.36.0-rc2.

All 176 active modules (`12` `compose`, `21` `compose4`, `52` `compose5` on real PIN-5 ELF digests, and `91` `compose6` modules) exited zero with zero swaps ([runs.tsv](compose6/runs.tsv)). Peak RSS across all 176 compilations was 5,263,132 KiB (5.02 GiB).

| Target | Files | Exit | Wall seconds | Peak RSS KiB | Swaps | Axioms for the indicated result |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [Optimised host build](compose6/evidence/run.txt), real PIN-5 ELF digests | 1 | 0 | 55.03 | 546,556 | 0 | host binary |
| Signed LiteSVM run, real PIN-5 ELF digests | 1 | 0 | 12.12 | 70,364 | 0 | 6 context pairs |
| `compose` + `compose4` + `compose5` (real-ELF snapshot) | 85 | 0 | 329.66 | 5,263,132 | 0 | `compose5/Withdrawal` in 1.91 s |
| Generated codec modules (`compose6/Machine`…`PWrite`) | 83 | 0 | 2,126.43 | 3,837,412 | 0 | 3 each |
| `compose6/LaneEncode` | 1 | 0 | 7.65 | 2,852,648 | 0 | 3 for `encode_lane_of_tree`, `writeLane` |
| `compose6/Codecs` | 1 | 0 | 26.09 | 5,069,492 | 0 | 3 for `decodesProved` and all 9 decoders |
| `compose6/Hashes` | 1 | 0 | 9.46 | 5,042,028 | 0 | 3 for `frozenTrace_lookup_none_of_len` |
| `compose6/RegistryAuth` | 1 | 0 | 3.52 | 5,056,124 | 0 | 51 for `remainingProved` (incl. opaque externals) |
| `compose6/OtherCalls` | 1 | 0 | 40.51 | 5,134,800 | 0 | 25 for `agreement_iff_eq_signed` |
| `compose6/Withdrawal` | 1 | 0 | 1.91 | 5,025,156 | 0 | 84 for `jointWithdrawalClosed` |
| `compose6/Realisability` | 1 | 0 | 3.43 | 5,081,288 | 0 | 3 for `joint_external_realisable` |
| `compose6/Isolation` | 1 | 0 | 3.82 | 4,948,260 | 0 | 83 for `Experiment.sound`, `processAtW24_sound` |

As recorded in [axioms.txt](compose6/axioms.txt), none of the 29 printed axiom reports contains `sorryAx`, `ofReduceBool` or `trustCompiler`. In [Isolation.lean](compose6/Isolation.lean) I verified that no declaration from `V2.Compose.Step3.Capture`, `V2.Compose.Codec` or `V2.Compose.Realisability` enters the import closure of `V2.Compose.Experiment.sound`, `V2.Compose.Experiment.authorised_of_spend`, `V2.Funds10.processAtW24_sound` or `V2.Funds10.funds_pin5_w24`. One earlier generated proof of `PWrite.writeLane` using `runCodec` timed out at the 2,400,000-heartbeat limit during `isDefEq` on the 928-byte lane array; I removed it from [codecs.py](compose6/codecs.py) and replaced it with the symbolic proof in [LaneEncode.lean](compose6/LaneEncode.lean).
