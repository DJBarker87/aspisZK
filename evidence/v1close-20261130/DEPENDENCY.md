A: law reads a private field yes when the admitted s.arith4.extraMaskOk, s.traceGuard or s.guard4 callback captures a secret; the fixed-protocol role-cover dependence is now eliminated by baseline_public (round 5).

Definition inspection completed 2026-11-30 20:39 UTC, before any v1close compile. Base a7bfc368c98dcddf7972c067e2a9428ecc67a674. No lane-specific lead notes were named or found; shared sprint/rules and worktree AGENTS were read.

The smallest surviving read is `(sourceGates32 s).extraMask9 c = s.arith4.extraMaskOk (unpack_public27 c.1).alpha`. Install `fun _ => !secret`. The result is true for false and false for true, at every decoded challenge. `lateControl32` branches on this bit, before any subsequent gate; `render32` retains this branch when the prelude and sampler succeed. This is a private closure captured in a call-record field, not a claim that the pinned Aspis guard reads pre. AuditRetryHeadline.headline_accepts_secret_guard already compiles an application of all twenty headline premises with this closure. The other accepted example is `publish0 := fun _ => secret`; publish0 is an external parameter, not a CallInputs21 field. The old sentence is false as a characterization of the unrestricted interface. A complete two-witness counterexample for the pinned protocol is NOT asserted.

Field classification (ComposeInterface21P:114; ComposeArithmetic23P:976)

* `data k`: AttemptData has variant, witness, coins, encoder, available, store. `witness : Bytes` is private. The installed encoder captures private `pre : Columns F 10`; encoderC123 ignores the witness byte argument but reads pre. `coins` are private randomness, replaced for k<8 by withCoins50; original coins at k>=8 are irrelevant to the eight-attempt call. `available` is wallet-local environment. `data k.variant` is overwritten by s.variant; `data k.store` is overwritten by the threaded store (attemptData7).
* `publicInput` is the public record (including pubBytes); `variant` is the public call variant, fixed to 2 by I52.
* `history : History` contains table, log, replies. This is wallet-local prior state, separate from on-chain public input. History is carried into call3; no direct history projection occurs in any of the six baseline functions. Its passage through the call tree must not be called an established dependency-erasure theorem.
* `helper`, `encodeC2`, `maskSum` capture private pre in I52. `arith4.columns` and `arith5.columns` capture pre, and their computed columns are private-derived. `arith4.initial`, roundValues, interpolate, boundaryOk, evalPolynomial, terminalOk, claimsRecord, endpointRecord, encodeRound, encodeClaims, encodeEndpoint and the arith5 operations consume the arithmetic data along the source call. They are fixed arithmetic operations in I52, but arbitrary functions in an unrestricted CallInputs21.
* `padding` is padding23 (no pre argument); `fallbackPadding` is the constant inactive/zero padding in I52. These are protocol fields in I52; arbitrary callbacks outside that binding.
* `arith4.extraMaskOk`, `traceGuard`, `guard4` are caller-supplied guards, used effectively by the baseline. They are not inherently public by type. In the fixed instance they are Payment.earlyGuard/traceGuard/guard4, whose inputs are received public challenges and whose code is in SatCall.
* `publicCheck` is fixed to pass23 in I52, with public g/base/geometry. Generic publicCheck may capture private data and affects call termination/role cover. It is not directly consulted by attemptLaw32: its field-law counterpart is specPassT.

Dependency table. “Cover” means the concrete, potentially witness-dependent `indexCover33 (guarded33 s store)`, not a fixed abstract index type. Its definition is `insert (.statement,0) ((roles33 p).image Prod.snd)`. `roles33` traverses all branches of p, including the witness-derived stopping decisions. Membership is tested by the decoders; this is more than an unused type parameter.

| Function | Effective direct inputs from s/data/history/store | Indirect input and private-read status |
| --- | --- | --- |
| issued42 | None outside cover. Calls challengeOf22 with fixed g, rep, ext, queryPoint, foldPoint and decodeTC40. | tcReader40 returns a supplied tape coordinate when its role is in cover, zero otherwise. Cover depends on guarded33; private-derived arithmetic control can affect coverage. Independence remains a proof obligation. |
| joint42 | None outside cover; fixed layout, words, tower, base/g/pivot; seeds are literally 0,0. | jReader42 uses cover membership and zero fallback; jointOf23 reads the resulting 42750/8192 tape. No direct witness byte/column read in jointOf23. |
| finitePublishX | `(s.data k).coins.1`, `s.publicInput`, `s.variant`. publishX constructs pubOf50 from decoded sampled field groups, TC and TR. `publish0` is applied to that publication. | TC and TR readers use cover; trAt50 uses indexEncode33 and its anchor fallback. ReplayImageX is the image over k<8, TC, sampled field groups and TR; encodeReplayX projects back on every such image. No native witness search in this publisher (unlike the unused older publish42). No direct pre or data.witness read after reader/carrier dependence is isolated. |
| dig38 | sigma at sourceAnchor35; sourceAnchor35's value is s.publicInput.pubBytes. | In baselineInput62 sigma is constant at pc.1 (anchor57 s store), so dig38 is precisely that oracle answer. No witness computation survives here; sourceShared35 is only a carrier. |
| env42 | `(s.data j).coins`, `(s.data j).available`, initial store, and earlier attempts' same two fields through stAt38. | environment31 calls getSecrets and checks whether an old store entry's second component equals the fresh nonce. stAt38 threads reserve using digest and nonce; store first components are carried but reservation reads second components. No witness/encoder/helper/arith/history/guard read. Late allocation bits are constant true. In baseline j<8 all coins are simulator coins pc.2. |
| gates42 | s.arith4.extraMaskOk, s.traceGuard, s.guard4, decoded TC. distinctCircles compares received z0/z1; queryAccepted is the scanner success bit. | Direct private closure read possible, and it survives render32. Cover dependence also present. |
| attemptLaw32 other arguments | pivot/base, aSource, bSource, bTyped, terminal, issued; cOf=id, Unit; uniform TC/TR and joint-failure probability; publicLawT over affine equation support. | No W or pre in this field-law definition. aSource/bSource depend on protocol geometry/g; terminal/g may themselves close over a secret unless fixed. Fintype carriers and render32 keep the indirect dependencies above. |
| retry31 | Only its argument's constructor: true exactly on .inr none. | No s/data/history/store/private input. callLaw31 uses eight such attempt laws, retaining success index. |
| AD57 / ADrest57 | publicInput.pubBytes plus addresses of honestCallGuarded21 (withCoins50 s pc) store, unioned over all pc. | All effective source-call fields can affect addresses/branches. Private encoder/pre-derived tree leaves and arithmetic records feed addresses. Coins are unioned out, witnesses are not. Neither finiteness nor this union proves witness independence. |
| anchor57 | publicInput.pubBytes as a subtype of AD57. | Value is public; subtype carrier has AD57's dependency. |
| enc57 | b if b∈AD57, anchor57 otherwise. | The AD57 membership test survives. Equal anchors alone do not establish equal encoders. |

Exact source-call dependency path for cover/AD57: guarded33 tests publicInput and s.variant; call33 invokes attempt33 at indices 0..7; backbone21 overwrites data.variant; attemptData7 overwrites data.store; prelude33 consumes data.witness/encoder/coins/available plus the actual store; afterPrelude33 consumes publicInput/history/helper/selected padding/encodeC2/maskSum/arith4/arith5; finishAttempt21 recomputes prefix classification and consumes traceGuard/guard4/publicCheck. All arith4/arith5 fields are thus potentially effective in the arbitrary record. For I52 the witness-capturing fields are the ones listed above. Merely replacing AD57 by a union does not replace this separate role cover.

Plan for the public part: PublicView contains publicInput, public variant, and a separately named WalletLocalState (availability for the eight attempts, starting store and history). It contains neither pre nor witness bytes, arithmetic callbacks, private coins, role cover, addresses, terminal or guards. Protocol data are supplied once for both witnesses. A simulator must remove both the role-cover dependency and AD57/Obs62 dependencies; a theorem conditional on baseline equality would only restate the missing obligation.

Carrier inspection: branch codex/pv-ms-carriers-20261130 defines addressUnion/observationUnion and transport lemmas. Its carriers are unions over a supplied finite family a : I → AspisData. They are common across members of that family, but their definition still depends on the supplied family (including its witnesses). They alone do not give a PublicView-only simulator uniform over unrestricted witnesses. A fixed finite witness universe, or a proved public envelope, is needed. No imported object from that branch is being used without source.

Further traced history detail (after the initial definition-first decision): BridgeCall.toCall reads only h.table through afterReads, placing it in JointCall.table. h.log and h.replies are not read. CausalHonest4.finishSum4/finishCircle4 carry the prior call unchanged; afterPrefix4/6 branch on reconstructed materials and current cut/challenge data; assemble8 reads only priorCall.privateRun.events, which toCall sets to projected n j independently of h. Thus no history component survives in the baseline readers/publication/env; the initial conservative table correctly did not treat the passed history argument as a demonstrated leak. A source-tree equality erasing history has not yet been formalized. It remains in WalletLocalState as explicitly requested.

Round 1 compiled dependency refinement (source 3c4b40717fe):

- Raw data.variant, data.store, original coins and data.witness are now formally
  normalized out of the complete installed call, including its labelled reads
  and full native publication/replay log. The actual private pre columns remain
  captured by the arithmetic functions. ByteWitnessSafe's encoder/column/weight
  conditions are discharged for I52 from the existing all-true allocation
  premise; total allocation functions are fixed extensionally, not newly assumed.
- The PublicView-indexed union carrier is instantiated with publicI52 over ALL
  Columns F 10. This is a finite universe. Original address sets are exactly
  those of their normalized calls, and embed by bytes into the common carrier.
- joint42's complete law, including sampler failure, is independent of private
  fields on the publicly determined entry branch. V1PublicJoint uses the proved
  lower/upper J coverage and a tape bijection; balanced successful fibres alone
  were not substituted for this law equality.
- Initial failure is completely public: baseline_public_terminal proves equality
  to terminalSimLaw for every observation event if publicEntry fails.
- issued42/gates42 still require the challenge-reader law on continuing paths.
  V1ChallengeFootprint proves it under explicit fixed-footprint coverage, which
  remains an open reachability/branch obligation. finitePublishX also requires
  the TR reader/publication-law proof. Thus the full fixed-protocol baseline's
  pre-column independence remains unproved. The unrestricted secret-capturing
  guard counterexample and original A result are unchanged.

Round 2 dependency refinement (source 4d4fe6427f2): simLaw and its common-oracle
wrapper are now compiled public-only definitions, with no selected pre/call/cover
parameter. This is a candidate, not the missing baseline equality. The full
publication/replay depends on the public query list's finite slot set; the TC
joint view includes all 115 transcript answers AND the full scanner list, beyond
the finite decoded challenge record. publishX_public_law transports its whole
law to these public tapes under explicit CoversReplayTC/CoversTR conditions.
Those coverage conditions remain unresolved from the original premises on
observable branches. The witness-dependent source cover therefore remains the
precise dependency boundary; it has not been removed by renaming a condition.

Round-five closure of the definition-level obligation: V1BaselineCommon.baseline_public proves equality to simLawOnPublicOracle for the installed call on a public union oracle. No direct or surviving indirect pre-column read remains in this fixed-protocol comparison law. The unrestricted secret-closure controls remain valid; arbitrary TwoPhase real-call distance transport and the requested headlines remain separate unfinished work. See V1CLOSE-RESULT.md.
