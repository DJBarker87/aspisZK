Findings by severity: claim exceeds theorem 4 / vacuity 1 / unmeetable hypothesis 0 / wording 1; controls caught 1 of 3 at the headline interface (2 additional T1 rejections); numbers confirmed yes.

# Adversarial privacy audit — published main 1d87fcb3d6b

This is an independent reading of the published statements, then their Lean definitions, followed by new controls. No earlier review or result report was consulted. Findings concern what the statements establish, not an allegation that the deployed prover leaks. The first finding is decisive: the headline accepts caller-supplied secret-dependent publication and retry functions, and supplies those same functions to its comparison law. Its numerical conclusion can therefore survive those defects. A public-statement-only simulation claim needs a further public-dependency restriction or theorem.

Severity: V1 high; C1 high; C2 high; C3 high for the promises if presented as current guarantees; C4 medium; W1 low. Counts are distinct findings, not counts of repeated sentences. “Caught 1 of 3” counts rejection at the headline boundary conservatively: constant coin generation is rejected; secret-dependent publication and an early rejection guard are accepted. The lower-level game correctly rejects both plaintext and retry leaks when a *single* public kernel must work for two secrets. That distinction is the central result.

All edits are under `evidence/audit-20261130/`. The required external report is a byte-for-byte mirror. No program, emitted translation, selected source, wallet, or key was changed. No full regression, certificate replay, Rust build, or network payment was run. No lane lead-notes file was named in the brief or found for this lane; the shared sprint and repository rules were read.

## V1 — The public-only dependency boundary is not enforced

**Sentence.** README: “The theorem compares a real payment with the output of a simulator that sees only the public statement.” Privacy page: “There is a procedure that is given only the public statement”; table: “a law that depends on the public statement only.” Opening: “simulated without any secret.”

**Statement.** `PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps` takes `publish0 : Publication → Pi`, arbitrary `earlyGuard`, `traceGuard`, `guard4`, attempt `data`, `history`, `store`, a terminal function, public record `g`, and the call record `s`. Its comparison law is `baselineInput62 ... s pc publish0 observe`. `attemptLaw32` reads the supplied environment, gates, issue map, joint decoder and publication function. `env42` reads availability and reservation data; `gates42` reads the supplied guards. No premise says those functions or that environment factor through `publicInput` and protocol constants independently of a witness. The name `Public` is a type name, not a noninterference proof.

**Gap and compiled controls.** `AuditSimulator.lean` re-applies the *published* theorem to the real-payment satisfier with arbitrary finite `Pi` and arbitrary `publish0`, keeping all twenty premises. `AuditControls.headline_accepts_leak` specializes it to `leakPublish secret p = secret`. `no_public_only_serializer` proves there is no one serializer independent of the secret satisfying that equation for both bit values. `AuditDirectControls.native_publication_leaks` additionally proves that extracting the bit from the exact `nativeEmitX62` output returns the secret on a publishing result. The leaked bit is supplied to both real and ideal sides. This is an accepted leaking wrapper at the observation interface, not a claim that the fixed Rust serializer contains this wrapper. On any publishing outcome the extra field reveals the bit exactly; no existence of a successful native run is silently inferred.

`AuditRetryHeadline.headline_accepts_secret_guard` similarly applies the headline with `earlyGuard := fun _ => !secret`. It uses the same exported trace, public statement, terminal, wallet law and arithmetic facts. The generic degree and validity proofs apply to this modified call, so no hypothesis fails. `secret_guard_differs` checks the two controls differ. This is a witness-dependent rejection policy admitted as a parameter; the theorem compares it to a simulator given the same policy. The separate exact eight-attempt `call31` control in `AuditControls` refuses the first attempt iff the bit is true, then publishes Unit. Its ordinary observation is success at index 0 versus index 1, proved different by `retries_visible`. `retry_rejected_by_T1` and `clear_rejected_by_T1` prove that neither leaking family admits a single secret-independent public kernel in the lower-level game. Thus the game itself has a useful noninterference condition; the headline has not packaged the required uniform public input boundary.

**Corrected sentence.** “For each fixed model call, including its publication function, public record, control functions and environment, the theorem bounds distance from the explicitly constructed comparison law. To obtain a simulator given only the payment’s public statement, those inputs must be fixed public protocol data or shown to depend only on that statement.”

**Binding.** LEAD TO CONFIRM whether the intended public input includes the entire `g`, terminal/guard functions, availability/store environment and serializer. The code determines that they are inputs to the comparison law. Renaming them public cannot establish their independence from secrets. Work continued under that binding; no lead ruling was needed to execute the probes.

## C1 — A model/fixture theorem is described as the running prover’s theorem

**Sentences.** README: “It covers the prover as it actually runs”; “the bound is a statement about that payment and not only about the model”; “all of them have been checked … for a real payment produced by the pinned prover.” Privacy table: “Every condition … holds for a real payment … so the bound holds for that payment.”

**Statement.** `real_payment_privacy_100` fixes `Payment.call`, `Payment.pre`, `Payment.terminal`, `walletMu`, empty initial history/store, and `publish0 := fun _ => ()`. It quantifies over a finite-domain two-phase observer and three library/platform propositions. There is no Rust execution, proof-byte string, checksum, compiler-return equation, devnet transaction, runtime randomness distribution, or serializer-equality proposition in its conclusion. `privacy_one_spend_inhabited` constructs twenty model premises. `PaymentBank` is a bank of exported cells and checked predicates; its defining comment explicitly disclaims that its auxiliary compilation is the native compiler’s return value.

**Gap.** The exported fixture and model are tied by data and checksums, not an execution-refinement theorem. `SatWallet.wallet_product` proves a deliberately defined uniform product distribution meets the wallet premise; it does not establish the distribution of Rust’s OS entropy or the fixture’s fixed seed. Allocation callbacks are defined to be true. These are valid mathematical instantiations, but cannot turn a checksum into a behavior proof. The privacy page’s model/code and checksum caveats state much of this correctly; they do not make the stronger README sentences true. In the opposite direction, the model observation includes a replay log with internal oracle answers, which can give an observer more information than raw publication bytes, but that does not itself prove the fixed Unit projection is a sufficient encoding of every actual published byte.

**Corrected sentence.** “The theorem covers the model’s bounded retrying call. Its arithmetic premises have been checked on a Lean value containing the exported payment trace, with a specified ideal wallet law and allocation model. Applying the bound to the Rust prover still requires the stated correspondence and randomness-law connections.”

The full checksum audit and adversarial-exporter control are below. A fixed trusted checksum rejects changed bytes; a manifest generated by the same exporter is not an independent attestation of what executed.

## C2 — The wallet assumption omits 256 uniform independent coordinates

**Sentences.** README: “Beyond these the theorem assumes the random oracle and the independence of the wallet’s per-attempt keys.” Privacy assumptions row: “eight per-attempt keys … independent … each unpublished key has at least 190 bits of min-entropy.”

**Statement.** `PC50 = (Fin 8 × CoinField50) → State`; `CoinField50` has one nonce, sixteen roots, sixteen salt seeds. `State` has `2^256` elements. `KeysProduct55 (Equiv.refl PC50) nonceKey63 mu 190 nu` requires:

1. every marginal weight is nonnegative;
2. each marginal sums to one;
3. the entire 264-coordinate law is their product;
4. every non-nonce coordinate atom is at most `1 / card State`, hence is exactly uniform;
5. every nonce-coordinate atom is at most `2^-190`.

The random oracle is sampled independently of this product. Witness independence across a family additionally needs the law fixed across the secrets being compared; a one-fixed-call type does not state a joint witness distribution.

**Gap.** Eight independent high-entropy nonces do not imply the other 256 coordinates are mutually independent, uniform, or independent of those nonces. These are stronger requirements than the published row. `constant_masks_rejected` proves the deterministic coin law cannot meet the headline wallet premise, using a non-nonce root coordinate. It fails even if the theorem’s other conditions are left untouched. `AuditDirectControls.constant_mask_prover_rejected` also constructs a literal zero-mask XOR prover in the same query-tree game and proves that its witness family fails T1. The headline-law check concerns constant mask-seed randomness, not a purported theorem that a deterministic seed produces constant field masks under every oracle: changing the field-mask decoder itself also breaks the fixed `I52` call definition.

**Corrected sentence.** “The model assumes an independent product law on all 264 private coin coordinates: the eight nonce coordinates have at least 190 bits of min-entropy and the other 256 coordinates are uniform 256-bit values. The oracle is independent of these coins. Connecting this law to wallet key and entropy generation remains an implementation obligation.”

## C3 — Promises 3/4 and “Who sees what” exceed this release’s scope

**Sentences.** Draft promise 3: “Nobody can see how much you paid or who you paid.” Promise 4: “Nobody can tell a payment came from you … connect it to your deposit or … other payments.” Draft chain-observer paragraph ends with “what they cannot see … who sent it”; the relayer “learns nothing more about you”; recipient and wallet-reader paragraphs make further negative knowledge claims.

**Statement.** The privacy headline is a one-fixed-call oracle experiment. There is no chain history, network address, relayer, anonymity set, recipient decryption, wallet history-download trace, adaptive series of payments, or deposit/withdrawal correlation in its types. It hides only the modeled observation relative to the fixed comparison parameters, subject to V1. No theorem here states unlinkability of a fee-paying Solana account. The README and privacy page explicitly say the current fee payer is the user and is visible. They explicitly exclude encrypted notes from this theorem and say many-payment privacy is unfinished.

**Gap.** The draft correctly lists necessary future work later, but its unqualified promises and “cannot see” statements read as current guarantees. Promise 3 also needs the encryption scope and the public-statement exception; recipient knowledge makes “nobody” literally wrong without an observer definition. A network address and timing can be identifying auxiliary information. Bulk reading alone does not prove every wallet/RPC interaction has the advertised pattern. This audit did not test the future relayer implementation or certify its 114-transaction claim; those are outside published main and the draft assigns them to another lane.

**Corrected sentence.** “Target for the relayer version: hide transfer amounts and recipients beyond public metadata, and reduce links to the sender. Today the one-payment model theorem does not establish sender unlinkability, privacy across payments, encrypted-note security, or protection against network and timing correlation; the current fee payer is visible.”

For “Who sees what”, label each paragraph “intended interface, subject to the listed remaining work”, retain the public edge amounts/recipient exception, and replace negative knowledge claims with exactly what bytes/requests are sent. Those observational facts need implementation evidence, not this theorem.

## C4 — A witness-uniform upper bound is called a witness-independent probability

**Sentence.** Degenerate-challenges table: “The chance of stopping at a degenerate challenge is at most about 2^-112 per attempt and does not depend on the witness.”

**Statement.** `ComposeStop46P.total_numeric46` is a rational inequality for `8 * 4096 * fibre45 / 256^32`; it contains no witness or probability measure. The event being bounded uses `poleTC45`, which is the negation of `helperClear23 pre index variant lambda chi`. That predicate tests whether `chi` equals active producer/consumer values computed from witness columns and `lambda`. The numeric upper bound is uniform in the witness; equality of event probabilities across witnesses is not its conclusion.

**Gap.** “Does not depend” modifies the chance, a stronger assertion than one common upper bound. The pole event can depend on the witness even when one worst-case constant bounds all witnesses. No counterexample to the published *bound* was found or claimed.

**Corrected sentence.** “For every witness, the probability of a degenerate challenge is bounded above by the same constant, about 2^-112 per attempt; the combined charge includes all eight attempts.”

## W1 — Distinguishing advantage is called probability of distinguishing

**Sentence.** README privacy paragraph: an observer “tells them apart with probability at most” the displayed expression.

**Statement.** The theorem bounds `|Pr[D(real)=true] − Pr[D(ideal)=true]|`. It does not bound a guessing success probability by a tiny number. Under an equally likely real/ideal bit, guessing success is at most `1/2 + advantage/2`.

**Corrected sentence.** “The absolute difference between its probabilities of outputting true in the real and simulated experiments is at most …”, or simply “with distinguishing advantage at most …”. The opening and privacy page already use “advantage”; keep that term consistently. “Reveal nothing” should likewise be read as computational/model indistinguishability with the stated nonzero error, not perfect equality of distributions.

# Exact experiment, definitions and simulator dependencies

The source references in this section are declaration names; `DECLARATIONS.md` retains their exact definitions and source locations. The probability calculation uses finite rational sums, not a continuous measure or an informal attack-work heuristic.

**Carriers.** `Byte = Fin 256`; `Bytes` is a finite list of bytes; `State` is a 32-byte vector, cardinality `256^32 = 2^256`. `F,E` are finite fields. `pre : Fin 29 → (Fin 10 → Bool) → F` is the trace carrier: 1,024 rows. The concrete payment lifts sixteen exported base-field columns and puts zero in the other columns at that input stage. The arithmetic instance constructs helper and masked columns later. The base field is M31 (`2^31−1`); the nested extensions give CM31, QM31 and WideE. `CanonicalWords18` is a bijection from canonical base-field words to the chosen subfield, with natural-number value agreement. `TowerBasis` is an additive equivalence with four base coordinates, base-linearity, reconstruction from four basis values, the embedded-base coordinate rule, and basis-zero equal to one. `ext : E5 ≃ E` is a bijection of the encoded wide values, not by itself a homomorphism assertion.

**Fixed public record.** `SpecAttempt.Public` contains coefficient order and selected indices; inactive rows; round challenges; two shift functions; circle points; a field embedding; folding challenges; domain-node function; 22 query positions and their points; 28 interpolation nodes; 29 weight functions; semantic challenges; and eta. Its name imposes no relation to serialized `publicInput`. `AspisRR.Public` has bounded public bytes and a tag. The instance and geometry hypotheses relate parts of this record to the model. They do not prove the Rust serializer/issuer computes it.

**Oracle and observers.** `AD57 s store` is the union of all bounded syntactic query addresses of `honestCallGuarded21 (withCoins50 s pc)` over every coin configuration, plus `s.publicInput.pubBytes`. `S57` is the singleton containing that public anchor. The oracle in the headline is a uniform function `H : AD57 → State`, not a quantified function on every byte string. The source-facing `Hash` is formed with `enc57`; outside the carrier that encoding defaults to the anchor. Thus the exact theorem observer asks only addresses in `AD57`. It has unrestricted computation and arbitrary retained type `R` *within that carrier*.

`Tree A B Z n` is: `done z` at horizon zero; `skip t`; or `ask mode address continuation`, with a continuation for every answer. `real` follows each query using the same table; it ignores the cache/renew annotation. `TwoPhase A B Pi R Q1 Q2` is exactly a first tree returning `R` and a function from publication and `R` to a second Boolean tree. Queries adapt to earlier answers, and skip slots allow fewer than the fixed budget. The first phase does not get the publication; there is no interleaving of observer queries with the prover. Randomized observers can be handled by fixing independent randomness and averaging, but the headline directly quantifies deterministic trees. It does not itself contain a transport theorem from arbitrary byte-string observers, adaptive budget reallocations, preprocessing correlated with this oracle, or a many-payment interaction. These restrictions must be retained when reading “observer” and “however … effort”. This audit found no restriction to a favorable test within the permitted observation type.

**Observations.** `PVSim.Causal.Publication` has three roots, row-labelled byte payload records, query indices, and query openings. Each opening has three trees; a tree opening records tree identity, position, leaf tag/payload/salt/digest and sibling states. `publishX` produces `(publish0 p, replayLogX ...)`. The log concatenates transcript reads, opened-leaf reads, authentication-path reads, and two binding/precommit reads. On the prescribed shape it has 1,437 entries. Intermediate answers come from the attempt’s transcript/tree slices; membership in that attempt’s labelled log is what `replayLogX_member` proves. A byte-level recovery or executable serializer correctness theorem is a separate assertion.

`Outcome31 Pi = Terminal21 ⊕ Option Pi`. Only `.inr none` retries. `call31` tries up to eight independent attempt tapes, increasing the attempt index on refusal, and stops on a publication or terminal tag. `Observation31 Pi = Terminal21 ⊕ Option (Fin 8 × Pi)`. A successful index is visible. Exhaustion has one symbol; the individual refusal reasons are erased. Terminal tags are visible but their attempt index is erased. Neither partial refusal transcript nor elapsed time is observed. `modelOutput31` performs exactly this erasure; `nativeEmitX62` performs the corresponding native-model projection. `Obs62` is a subtype of a finite support that includes all model and tree outputs over all coins/tapes/tables and an exhaustion default. `encodeObs62` sends unsupported values to that default; `fresh_supported62` and `model_supported62` justify support for the actual modeled paths. This is not evidence for support of an arbitrary additional runtime channel.

**Measures and advantage.** `uniform x = 1/card X`. `mass w E = Σx (if E(x) then w(x) else 0)`. `SameLaw w f v g` means equality of the masses of every output atom. `weightK51 mu` is the product of uniform oracle, wallet law `mu`, and a uniform tape of 28,427,056 256-bit states. The real `nativeG063` runs the model call with those coins and the oracle, encodes the observation, runs phase one on the same oracle, and runs phase two on that observation and retained state with the same oracle. The redundant fresh tape in this real-side measure integrates out.

On the ideal side, for each independently sampled `(H,pc)` the baseline draws eight staged attempts. `joint42` decodes received sampler tape into two mask-source elements; its failure mass is retained, not conditioned away. `publicLawT` at a challenge first tests `specPassT`. Failure produces the refusal atom. Success samples uniformly from a finite equation support. If `U` is the image of the typed-column public projection and `V` the early/later record group, that support is `{(u,v) in U×V : VPT(v)=rhsT(u)}`. `VPT` is the public end-equation map together with the base-typing quotient projection; `rhsT` is the terminal/equation right-hand side and zero quotient class. Thus these are explicit affine equations over finite additive groups, not a chosen arbitrary witness marginal.

`specPassT` means the A-mask early map is onto, the typed B-mask public map is onto, the image of the kernel of the early map under the late map equals the kernel of the public end equations at zero early record, and the circle/base geometry holds. `endGuard` is exactly that subgroup equality. Geometry includes the inactive-pivot exclusion, domain/fold identities, circle equation and nonzero denominators, characteristic not two/four, and distinct interpolation nodes. It is a protocol/challenge test, not an observer hypothesis.

`attemptLaw32` averages over challenge and tree tapes, keeps sampler failure probability, then uses `render32`: prelude terminal first; sampler refusal; late mask/circle/availability/query/trace/guard4 gates; final public refusal or publication. `callLaw31` is the nonidentical-attempt recursion: the next-attempt law multiplied by the current refusal mass, or the current nonrefusal atom. `G4` runs the first observer phase with `H`, then the second with `programmed det publication H`, which returns the publication’s determined answer where present and the original `H` elsewhere. Earlier answers remain in `R`; they are not retroactively changed. Advantage is the absolute difference of the two true-event masses.

**What the simulator can depend on.** The full typed `baselineInput62` signature includes the private trace argument `pre`, `s`, all record/geometry/terminal/control/environment parameters, `pc`, `publish0`, and the event function. Some outer arguments (notably `pre` separate from `s`) are syntactic carry-through parameters rather than direct reads of witness cells by the ideal field sampler. Types alone would overstate a leak from those arguments. The positive probes instead establish *effective* use through the publication closure and control function. The ideal field support itself has no witness argument. The baseline also uses fresh sampled private coin values in `pc`; fresh simulator randomness is legitimate and is not access to a real wallet’s secret. What is missing is a single simulation function whose only external parameter is the public statement (plus a fixed public protocol and its own randomness), uniform across the witness family. No efficient implementation or running-time bound for this noncomputable finite-support sampler is asserted by the Lean type.

# Complete hypothesis ledger

Every row below is a premise of `privacy_one_spend_final_eps`, or a bundled premise expanded here. “Discharged” refers to the **Lean model value**, conditional on the three explicit library/platform rows; it never means inferred from a devnet acceptance event. A verifier does not inspect most of these properties. The theorem is sufficient for privacy, not a theorem that accepted payments necessarily meet its hypotheses.

| Premise | Full mathematical content and responsible party | Real-payment discharge / could devnet acceptance coexist with failure? |
|---|---|---|
| `terminalShape` | Protocol: `lastRow` is in pivot plus inactive rows; shifting each physical Boolean row matches the public claim-point map; every row in that inactive set is copy-inactive. These are the inherited `PublicShape`, `SelectedShape`, `TerminalShape` fields. | `Native.terminal_shape`. Yes if an implementation/model record is misbound; acceptance alone does not prove this binding. No counterexample to the pinned record found. |
| `hfacts` | Protocol: pivot is absent from `g.inactive`; inserting it yields `Code`. | `Native.family`. Same binding qualification. |
| `hcode` | Protocol: `Code.card=810`. | `Native.code_card`; matches 810 exported inactive rows. Same qualification. |
| `instance_added` | Protocol/model: the entire supplied call equals `I52` built from the displayed arguments, including encoders, sampling/control callbacks, terminal and trace. | `instance_binding` is definitional. Not a Rust execution equality. A modified prover could still have accepted outputs while failing this correspondence. |
| `guard` | Payment public bytes: length divisible by four, first byte (default zero) is 0 or 1, in addition to the bounded byte/type fields. | `Payment.guard`, length 1,520, first byte 0. A nonconforming interface can fail; pinned fixture does not. |
| `w26` | Protocol: public weight function 26 is identically zero on every list of field values. | `Native.w26`. A misbound protocol record could fail; not a wallet condition. |
| `hpre` | Payment/compiler: columns numbered below 26 are base-subfield-valued at all 1,024 rows. | `Payment.hpre`; the sixteen columns are natural casts, other input columns zero. No all-payments compiler correctness inferred. |
| `geometry` | Protocol: for every query index below `2^18`, all four fibre-opening coefficients of every coefficient basis column belong to the base subfield. | `Native.native_geometry`. A wrong domain map can fail independently of on-chain acceptance of some bytes. |
| `chart` | Protocol: `domain(4n+k)=fibrePoint24(queryPoint(n),k)` for `n<2^18`, `k<4`. | `Native.native_chart`. Same scope. |
| `degree` | Protocol/terminal: for every oracle/coin pair and every issued challenge passing `specPassT`, the terminal oracle for **all** columns has degree <28 in each successive suffix-sum polynomial, after fixing earlier challenges. `Degree27 0` is True; its successor requires a polynomial of natural degree <28 agreeing at every field value, then the remaining suffix condition. | `Payment.issued_degree` actually proves this without the pass restriction. Runtime acceptance only tests sampled relations, not the universal algebraic property. |
| `valid` | Payment: for every oracle/coin pair and challenge, if both prefix squeeze coordinates are in the call’s index coverage, helper is clear, and `specPassT` passes, then for **every** A/B mask pair the sum over the Boolean cube of the terminal constraint on source columns is zero. This is `validCov` → `boundaryValid`; not just successful-run validity. | `Close.valid_of_bank` via `payment_bank`. All-clear, all-mask property checked for this bank. Some accepted malformed proof need not satisfy it; no inference from acceptance. |
| `nodes_distinct_added` | Protocol: injectivity of 28 interpolation nodes. | `Native.native_nodes`. Not an observer restriction. |
| `helper_balance_added` | Payment: at every lambda/chi for which every active producer/consumer denominator is nonzero, the sum of helper residuals over all rows is zero. | Real-payment helper balance from bank facts. Degenerate values are explicitly excluded; the old unconditional identity is not required. |
| `material_degree_added` | Protocol/payment: every `Material4`, every ten-round challenge vector gives an arithmetic oracle with the `Degree27` property above. | `Payment.material_degree`; symbolic algebra, not enumerated challenge values. |
| `material_cube_clear_added` | Payment: for every material, if its lambda/chi have no active helper pole, public row14 equals the Boolean-cube sum of the arithmetic oracle. | `Close.material_cube_clear_of_bank`. This is the repaired clear-only premise; no incompatible all-challenges identity used. |
| `padding_support_added` | Protocol padding: for every ready state, each active padding entry decodes to zero. | `real_payment_padding.1`. The callback is a specified mathematical function, not a claim about all host allocator states. |
| `padding_total_added` | Protocol padding: every ready state’s decoded padding entries sum to zero. | `real_payment_padding.2`. Same qualification. |
| `weights_total` | Platform/model: every allocation callback input returns true. | `weights_total`, because callback is defined true. Real memory allocation can fail; a successful payment does not prove this all-input/platform condition. |
| `evaluation_total` | Platform/model: every evaluation allocation callback returns true. | `evaluation_total`, same modeling exclusion and limitation. |
| `walletKeys_added` | Wallet: five `KeysProduct55` fields expanded in C2, 264-coordinate product, 256 uniform coordinates and eight 190-bit coordinates. | `wallet_product` for defined `walletMu/walletNu`; no proof it is the Rust entropy law. Devnet can accept a payment made with deterministic or correlated coins. |
| `hEps` | Analyst: `epsPole≥0`; the general theorem includes `8*epsPole`. | Set to zero and discharged by reflexivity. To use the arithmetic corollary with nonzero epsilon additionally require `8*epsPole≤2^-109+2^-137`. |

There are twenty bundled payment/protocol premises before the free epsilon choice. `hfacts` and shape each contain multiple clauses; counting bundles must not hide them. Additional data/type assumptions: finite fields and their full field laws; finite enumerations; a subfield (closed under field operations); canonical word bijection/value law; tower laws listed above; encoded-wide bijection; finite `Pi`; arbitrary retained `R`; natural budgets; and all fixed functions/records in the simulator signature. Classical decidability is supplied locally, not a cryptographic assumption. Nonemptiness for fields, state and product tapes follows from their structures. Zero-length observer phases remain inhabited (`done`).

The only explicit propositions retained by `real_payment_privacy_100` are:

- `I1.PlatformWord64`: `System.Platform.numBits = 64`.
- `I2.StdRangeInclusiveContains`: for every native lo, hi, x, constructing the inclusive range then applying the adopted `contains` returns `Result.ok (decide (lo≤x ∧ x≤hi))`.
- `I3.StdU16TrailingZerosAdopted16Nov`: every native U16 returns an `ok` count; zero yields 16; nonzero yields a count below 16, that bit is set, and all lower bits are clear.

These are platform/library obligations, not payment checks. They are standard satisfiable behaviors on the intended platform, but they are assumed, not implemented by Lean here. No new unmeetable hypothesis was established. The explicit `helperClear` restriction, inspected and exercised by the compiled satisfier applications, avoids claiming the cube identity at poles. A failed probe attempt is not counted as a counterexample.

# Sentence-by-sentence README comparison

| Factual sentence / clause | Exact backing and comparison |
|---|---|
| Opening: private payment system for Solana | Product characterization; privacy meaning must be limited by V1/C1/C3. No Lean declaration proves a product description. |
| Own-device Circle STARK; hash-only proof-system security; one transaction; no setup/SNARK | Architecture/deployment claims, not conclusions of any privacy declaration. Hash-only must refer to the proof system, not encrypted notes using X25519. This lane does not certify soundness, transaction count or deployment. |
| This version runs on devnet against verifier/pool | Runtime fact, not a privacy theorem. No new deployment check requested or performed. |
| Soundness and privacy proved at 100-bit classical level | Privacy arithmetic: `privacy_one_spend_eps_100`; experiment: `privacy_one_spend_final_eps`. Model/parameter scope required. Soundness half is outside this lane. |
| Attacker bound `(Q+k)/2^100` | Soundness lane: `AspisRR.RoundKSC5.campaign_D4_final`, not a privacy consequence. No independent audit of it claimed. |
| Observer real vs simulated-without-secret `(Q+1)/2^100` | `real_payment_privacy_100`, with Q=Q1+Q2 for its fixed budgets. V1 limits “without any secret”; observer type is as specified above. |
| Conditions checked one by one on real-payment data | `privacy_one_spend_inhabited`, all twenty model bundles; C1/C2 distinguish exported arithmetic data from actual RNG/environment behavior. |
| Both model theorems, compiled with fund-safety proofs, ~7,000 modules, public sources | First part correctly says models. Build count/source provenance is a build-record fact, not a theorem. No full replay performed for this audit; no prior RESULT report used to claim it anew. |
| Privacy: proof/data reveal nothing about note, value, recipient beyond statement | Not perfect secrecy. Intended interpretation is finite-game advantage; V1, C1 and observation projection apply. The field model contains rows/constraints, not a standalone theorem naming economic secret fields. |
| Visible user fee payer; contents hidden but linked; relayer next | Scope caveat consistent with absent chain-account model and C3. Operational claim needs runtime evidence, not this privacy theorem. |
| Simulator sees only public statement; displayed probability bound; “however … effort” | V1, W1. Numbers correct for every fixed Q1,Q2; no statement about adaptive total-work accounting, other byte-address queries, concurrent spends or computational runtime is obtained merely by simplifying the bound. |
| Actual running prover/retries/internal checks | `call31`, `nativeG063`, `checked_cut_mass_zero_clear`; model retries and clear arithmetic checks are covered. C1: “actually runs” overreaches. Timing, partial refusal output and terminal-attempt indices are not in the observation. |
| Every 1,024 rows, so bound about payment and not only model | `payment_bank`, `bank_cells`, finite bank facts and `privacy_one_spend_inhabited`; all 16,384 exported cells match, but implication to runtime is C1. |
| Three things as given: 64-bit/range/trailing zeros | Exact three explicit propositions above. Eleven additional opaque symbols appear syntactically; their role is below. “Three assumptions” is accurate only with that distinction. |
| Export/checksum, code/model correspondence unfinished | Accurate limitation. Checksum is external to Lean; do not undo the limitation with the stronger preceding sentence. |
| Beyond these random oracle and independent per-attempt keys | C2: product and uniformity clauses are missing. Allocation and fixed-public-context exclusions also remain. |
| One payment, many-payment privacy not yet proved | Accurate, plainly stated. |
| Encrypted recipient notes use X25519; secrecy rests on separate scheme | Correct theorem separation; privacy page additionally specifies ChaCha20-Poly1305. No encryption security theorem is audited here. |
| Where things stand: at least 100-bit deployed path is the aim | Correctly a target. |
| Remaining many-payments/copied-proofs/salt-hiding/extractor-time/honest-acceptance/fund-safety/correspondence | Not discharges inside this theorem. The listed omissions prevent promoting model results to those guarantees. Calling correspondence “ordinary proof work” is an expectation, not proof that it cannot expose a model bug or require new conditions. |
| External audit before real funds | Future-process statement; no Lean theorem backs a future action. This adversarial lane does not certify release readiness. |

# Every privacy-page table row

`AuditTable.lean` checks and prints axioms for all 25 declaration names underlying these rows. All results below retain their actual premises; no hypothesis bundle is counted as a proof of its own instance.

| Result row | Exact mathematical statement after reducing the relevant wrappers | Comparison |
|---|---|---|
| Real against simulated output — `ComposeReplayX.compose_finalW` | For each event, two one-sided inequalities between fresh-slice real observation mass **off `BadT38`** and the staged public-law mass; additive collision and eight-attempt pole/self-check charges. Parameters include public-record shape, trace typing, geometry, degree and covered-clear validity. | It is not by itself a full adaptive-oracle bound or a public-statement-only procedure. “Stated distance” is shorthand for the two inequalities and their bad-event accounting; V1 applies. |
| One spend — `privacy_one_spend_final_eps`, `privacy_one_spend_eps_100` | Absolute true-event mass difference ≤ five terms plus `8*epsPole`; arithmetic corollary under the epsilon upper bound. | Epsilon zero is justified by the current clear-only check theorem. C1/C2 and W1 limit prose, not arithmetic. |
| Real payment — `privacy_one_spend_inhabited`, `real_payment_privacy`, `real_payment_privacy_100` | One conjunction of twenty instantiated premises, then the bound for fixed model data and Unit publication callback, conditional on the three propositions. | C1: not every runtime hypothesis checked by observing one payment. |
| Symbolic self-check — `privacy_native_wallet69_charged`, `privacy_native_final69_distinct` | Same native-model bound with self-check mass charge; distinct version conditions wallet law on distinct nonces and tracks its mass. The unconditioned version pays `56/2^190`. | Accurate ancestry; distinctness is not silently assumed of unconditioned wallets. |
| Three constructions — `cover_distinct69`, `stableGood69`, `native_cellOutputGood70`, `interface69` | Hidden-address cover; stability of the appropriate good cells under coordinate replacement; equality of native output on those good cells; assembled interface. Premises include the specified native call shape, widths/prechecks and distinct-key/good-event conditions. | These are conditional transport facts, not standalone indistinguishability or a proof that a secret-dependent callback was public. The stated rare-hit interpretation uses the probability lemmas too. |
| Game bound — `privacy_final62`, `privacy_final62_distinct`, `wallet_numeric_charged67` | Bounds on the finite weighted table/coin/tape experiment; distinct law normalized by its mass; charged arithmetic deconditions bounded tests. | Accurate for that space. Not arbitrary byte-string oracle/game composition without transport. |
| Self-check — `checked_cut_mass_zero` | In the older wrapper, zero mass under its witness-validity/allocation assumptions. Current headline actually uses `ComposeCheckZero.checked_cut_mass_zero_clear` through `oneSpend_cut_transport` and uniform enumeration. | Page should cite the clear variant to identify the current exact dependency. The all-material clear identity, not the old unconditional identity, is used. No new vacuity found in the current use. |
| Degenerate challenges — `total_numeric46` | `2^-109 ≤ 8·4096·fibre45/2^256 ≤ 2^-109+2^-137`. | Numeric bound confirmed; C4 corrects witness-independence wording. |
| Exits — `PVSim.Causal.class_count21`, `ComposeWidths35P.different_kinds35` | Finite constructor counts 9,20,30; any two byte strings satisfying different one-of-thirty address grammars have unequal bytes at their prescribed lengths, with public length divisible by four. | Constructor counts, not proof every class is reachable. Different-kind separation is not all same-kind collision freedom. Wording is acceptable with that interpretation. |
| Publication — `ComposeReplayX.replayLogX_member` | For a reached successful stage in a collision-free `Glob38` run, every replay pair appears with matching attempt index/address/value in the labelled log. `replayLogX_length` separately supplies 1,437 under shape. | This proves membership and source dependence, not recovery of the whole publication from the Unit-projected concrete theorem. Recomputing intermediate answers requires oracle evaluations. |
| Real fields — `FieldInstanceW.instW` | Instantiates `compose_finalW` with actual finite-field tower, zero trace/terminal, Unit publication, event True and epsilon=1. | Does instantiate the fields, but is deliberately a degenerate fixture, not a nontrivial privacy result for a real payment. The later satisfier is the relevant real-payment bridge. |
| Rust client — `I3.entry_sumcheck_corollary38`, `checks_never_fire38`, `bind_entry32`, `hpre_join39`, `validCov_join49_literal`, `composeFinalV_degree42` | Respectively: reached successful build implies sumcheck/check facts; compiled/derived-stage equality premises imply nonfiring at covered sites; successful entry implies successful same compiled call and an attempt; successful compilation implies base typing under embedding/platform contracts; covered-clear boundary validity under compilation/native-record/library assumptions; terminal degree under native public-record/shift/weight contracts. | Not a theorem that the full call succeeds or that no error of any kind occurs. Code-attached rows retain substantially more library/execution premises than the final bank satisfier’s three propositions. Page’s introductory caveat is necessary. |
| Guards — `GuardChartPivot.chart_rank`, `SearchRank.searchColumns_rank_eq`, `GuardChartPivot.lane_accept_iff_rank_eq` | Linear rank of the selected difference chart equals rank of its functional map; rank of searched column span equals linear span rank; under the stated inclusions/dimensions, the threshold accept condition is equivalent to rank equality. | Mathematical rank characterization, not a whole-runtime guard/refusal refinement. No counterexample found. |

| Assumption row | Exact backing after unfolding | Difference from the written row |
|---|---|---|
| Random oracle | `uniform` on `AD57 → State`, in `weightK51`/`weightHK51`; independent product with coins and tape. | Finite source-address carrier; an all-byte-string observer requires transport. |
| Eight independent per-attempt keys, min-entropy 190 | `KeysProduct55` with `nonceKey63`, expanded in C2. | All 264 coordinates factor; 256 must additionally be uniform. No family-level witness independence follows merely from a fixed-call parameter. |
| Successful compilation plus witness | `I52`/`instance_added`, `Payment.call`, `payment_bank` and `privacy_one_spend_inhabited`; older code-facing bridges separately assume a successful native compilation. | The bank route does not prove native compilation returned its auxiliary compiled value (C1). |
| Valid witness | `nodes_distinct_added`, `helper_balance_added`, `material_degree_added`, `material_cube_clear_added`, `validCov`, padding predicates. | Exact all-clear/all-mask universal requirements are in the premise ledger; sampled verifier acceptance is weaker. |
| Public input length/head | `CallInputs21` public byte carrier and `guard`: length divisible by four and head 0 or 1. | Accurate for the model; it is not by itself correspondence with serialized runtime bytes. |
| Public record equals code-issued record | `SpecAttempt.Public`, `I52`, native record/geometry/terminal premises and the code-facing `I3` bridges. | A protocol correspondence obligation; not an enforced public-only dependency property on every callback (V1). |
| Allocation never fails | `weights_total`, `evaluation_total`, defined-true allocation callbacks in the real-payment model. | Named exclusion is accurate; success of one actual payment does not establish all-input allocation totality. |
| 64-bit platform and adopted libraries | `PlatformWord64`, `StdRangeInclusiveContains`, `StdU16TrailingZerosAdopted16Nov` in the final concrete theorem; more contracts in older code-attached rows. | Three explicit propositions remain; eleven opaque symbols are also inputs to the concrete statement, classified below. |

None of these is an observed devnet property merely because a transaction was accepted.

# Numbers, independently recomputed

`tools/arithmetic.py` uses Python rational arithmetic from the written constants, not Lean output. It emits `ARITHMETIC.json` with exact fractions and tests at zero, `2^100` queries in either/both phases, and `Q2=2^159`. In units of `u=2^-100`, the five terms are exactly:

| Term | Multiple of u |
|---|---:|
| Before publication | `Q1 / 2^86` |
| After publication plus fixed work | `(Q2+1256) / 2^59` |
| Degenerate challenges | `1/256` |
| Hash collision charge | `1/2^100` |
| Wallet-key collision charge | `56/2^90 = 7/2^87` |

At zero queries the total is `1/256 + 157/2^56 + 1/2^100 + 7/2^87`, approximately `0.003906250000002179` units of u. Thus “about 2^-108” is correct. At `Q1=Q2=2^100`, the first two terms are `2^14` and `2^41 + 157/2^56` units of u, with the same last three terms. If all `2^100` queries are before publication only the first slope is used; if all are after only the larger second slope is used. At `Q2=2^159`, the displayed bound exceeds one and provides no nontrivial distinguishing guarantee; that is normal, not evidence of 159-bit security.

For *every fixed* natural Q1,Q2, each slope is ≤1 and the constant sum is <1, proving the affine comparison with `(Q1+Q2+1)u`, not merely testing selected large numbers. “However the observer spends that effort” is justified for arbitrary fixed allocation between these two permitted phases. It should not be read as a theorem about runtime, a variable total-budget interface, arbitrary outside-domain oracle queries, or repeated payments.

`fibre45=(256^32−1)/(2147483647^4)+1` with integer division, value `5444517880876220229045745149051146347265`. The exact pole charge is `8·4096·fibre45/2^256`. `total_numeric46` bounds it between `2^-109` and `2^-109+2^-137`; it fits the looser published `2^-108`. It is the helper-pole/degenerate-challenge contribution, not the hash-collision `2^-200` contribution. The factor eight appears explicitly in the native conclusion and in `total_numeric46`. The current zero self-check charge does not delete the pole charge. No missing-attempt or double-counting defect was found.

# Real-payment checksum path and adversarial exporter

`gen/src/main.rs` calls `r0_fixture::prepare(false)`, serializes the public input, writes all sixteen 1,024-cell columns, emits Lean literals, and optionally calls `prove_masked_fixture` with seed `[1;32]`. It writes proof bytes and issued challenges, verifies the semantic part through the native verifier, then records byte lengths and SHA-256 hashes in `EXPORT.json`. `fetch_export.py` checks retained artifacts against that exporter-written manifest. `semantic_bridge.py` independently reserializes semantic public data into the 1,520 public bytes; `static_binding.py` compares native inactive masks/order/nodes with selected source constants. Lean consumes literal trace/public data, not the proof-file checksum.

Our read-only `tools/binding.py` independently compared public bytes, all 16,384 trace cells, and all 1,024 row-tree leaves. They agree. The old r007 manifest’s Lean-source hash differs from the currently selected source; r026 records the current source hash. The binary public/trace data still agree. The audit uses r026 for that source-file checksum and r007 for the retained proof, explicitly rather than silently replacing a failed hash check. `BINDING.json` records the checks.

Key retained hashes:

| Artifact | SHA-256 |
|---|---|
| 1,520-byte public input | `aa3a1328d16082db2270d6c44f78ca3706bc82c3564c028fc1d29f448e4849b2` |
| 65,536-byte compiled columns | `b96469345432d7692f1ff7004bcd6285bcc3adc79bd8d0f7ce512071e9a29973` |
| 57,607-byte proof | `4e99aefc97c5783eea463a49899e7be4836875480df7ac99ee55c5c0faeadd10` |
| Current `SatPaymentData.lean` | `d888469f86c0d095bd671124d9e884654a196008cfc8c6f0406f47a0d35f3b3a` |

Adversarial-exporter control: flip one proof byte in memory. The fixed original manifest rejects it. Recompute the manifest entry as a malicious exporter could: the same length/hash checker accepts the altered artifact, while all Lean trace literals and theorem premises are unchanged. No file in the original bundle was modified. This is a trust-boundary demonstration, not a hash collision. A malicious exporter could also lie about the revision/fixture label, omit side outputs/failed attempts, substitute a different self-consistent satisfying trace, or report a proof from another process. Lean’s bank checks constrain the supplied trace’s algebra; they do not attest the exporter’s provenance. They would reject arbitrary unsatisfying trace modifications if those modifications reached the checked bank. Neither a passing checksum nor this audit establishes devnet acceptance of modified data.

“Every hash computation inside it” means the algebraic hash constraints represented in this trace (including the checked Poseidon rows). It cannot mean every SHA-256 query made by the host prover, wallet, or network process: those executions are absent from the satisfier’s conclusion.

# Axioms and the eleven opaque constants

Fresh probes printed axioms on all five headline names. The generic one-spend theorem and its arithmetic corollary use only `propext`, `Classical.choice`, `Quot.sound`. The real-payment premise conjunction and both concrete bounds additionally list the same eleven opaque translated-library constants below. `AuditOpaque.lean` prints their types. They are opaque *data/functions*, not eleven axioms asserting cryptographic propositions. The three explicit propositions constrain only platform width, range containment and U16 trailing zeros. Unconstrained function symbols can still carry semantic content by changing modeled values, exits or guards.

| Opaque constant | Type/possible content |
|---|---|
| `alloc.collections.TryReserveError` | An opaque type for allocation errors; no fields or behavior asserted. It can affect error inhabitants, not assert a theorem. |
| `alloc.vec.Vec.dedup` | Generic vector and equality instance to `Result (Vec T)`; can change contents/order/length or fail without an adopted specification. |
| `alloc.vec.Vec.reserve` | Vector and requested capacity to `Result (Vec T)`; type alone does not say it preserves contents or succeeds. |
| `alloc.vec.Vec.try_reserve_exact` | Vector/capacity to result of success/error plus returned vector; can carry allocation failure and changed contents absent a contract. |
| `core.num.U16.count_ones` | U16 to `Result U32`; arbitrary count/failure at the type level. No explicit count-ones proposition in the final theorem. |
| `core.num.U16.trailing_zeros` | U16 to `Result U32`; constrained by the explicit adopted-16-Nov proposition. |
| `core.num.U32.reverse_bits` | U32 to `Result U32`; arbitrary mapping/failure absent a behavior proposition. |
| `core.slice.Slice.sort_unstable` | Generic ordered slice to `Result Slice`; type alone does not guarantee sorting or permutation. |
| `core.ops.range.RangeInclusive.contains` | Range/value with comparison instances to `Result Bool`; the Usize instance is constrained by `StdRangeInclusiveContains`. |
| `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual` | `Option Never` to `Result (Option T)`; unconstrained return/failure; although `some Never` cannot occur, `none` behavior still needs a contract if used. |
| `core.option.Option.Insts.CoreOpsTry_traitTry.branch` | `Option T` to `Result (ControlFlow (Option Never) T)`; can affect short-circuit control and data. |

These symbols enter through translated code in the statement/dependency closure. A theorem conditional on two behavior specifications can remain valid for arbitrary interpretations of the others because its statement also depends on them. That is not a verification of their Rust behavior. Therefore “three explicit assumptions” is accurate; “only three non-logical inputs” is not. The exact five-name sets and table-name sets are recorded in `AXIOMS.tsv`; failed elaborations were excluded from successful evidence, including their temporary `sorryAx` diagnostic output. No authored source contains `sorry`, `native_decide`, or a new axiom.

# What a careful reader might otherwise assume

| Scope | Plainly disclosed on privacy page? | Actual coverage |
|---|---|---|
| Many payments and chosen/provoked spends | Yes, section 4 | Explicitly unfinished. The cited composition direction does not directly fit the reprogramming simulator. |
| User fee payer and deposit linkage | Yes, section 5; also README | Visible user account; relayer is future work. |
| Encrypted notes and computational assumptions beyond hashes | Yes, section 5; README abbreviates X25519 | X25519 + ChaCha20-Poly1305 outside the theorem. |
| Timing/local errors/nonce folder/other transactions | Yes, section 5 | Excluded. The model only observes the selected terminal/refusal/publication projection. |
| Exact terminal-attempt index and individual refusal reasons | Not explicitly spelled out in prose | Erased by `modelOutput31`; spell this out if “all retries/errors” is retained. |
| Unlimited arbitrary hash-input queries | Not explicitly distinguished | Finite `AD57` query carrier in headline; external-domain transport needed for a literal all-byte-string claim. |
| Randomness product on 264 coordinates | No; only eight keys mentioned | C2. |
| Public-only dependence of all simulator parameters | Claimed rather than established by type | V1. |
| Whole Rust prover/serializer/execution refinement | Yes, section 4 | Unfinished; C1 identifies contradictory stronger wording. |
| Polynomial-time/executable simulator | No | Noncomputable finite law; no efficiency bound here. |
| Statistical error versus perfect secrecy | Formula says advantage; README mixes phrasing | W1. |
| Anonymity set, metadata intersections, RPC/network identity | Partly: fee payer and timing disclosed, draft expands intended metadata | No theorem here on these inferences. |
| Soundness/copied proofs/honest acceptance | Other README sections state remaining work | Distinct from privacy; no implication from this bound. |

# Control verdicts at the two theorem boundaries

| Deliberately broken prover | Compiled contradiction at the shared public-kernel boundary | Published headline boundary |
|---|---|---|
| Clear witness bit | `clear_rejected_by_T1`: no single `pub` satisfies T1 for the true and false witnesses. | `headline_accepts_leak` satisfies the same twenty model premises with `publish0 := leakPublish secret`; `native_publication_leaks` extracts the bit from any publishing result. No headline premise fails. |
| Constant masks | `constant_mask_prover_rejected`: zero-mask XOR exposes the bit and violates T1. | `constant_masks_rejected`: the constant coin law violates `walletKeys_added`, specifically its non-nonce uniform-marginal consequence at root coordinate `(0, root 0)`. This is the one caught headline control. A changed mask decoder separately violates `instance_added` unless its call is re-specified. |
| Witness-dependent retry | `retryRun_false/true` and `retries_visible`: the exact eight-attempt call publishes at indices 0/1; `retry_rejected_by_T1` rules out one common public kernel. | `headline_accepts_secret_guard` accepts a witness-dependent early refusal policy with all twenty premises. This checks admission of the policy; it does not assert reachability of a publishing native run for both policy settings. No public-dependency premise fails because none is present. |

The explicit public-kernel contradiction in each tiny prover is stronger than a failed attempt to apply a theorem. Conversely, the accepted headline applications are concrete compiled proofs, not just an observation that a parameter name looks private. Their reachability and fixed-implementation limitations are stated in V1.

# Controls and probes that found no defect

1. **Constant coin law and zero-mask prover:** `constant_mask_prover_rejected` separately checks the literal zero-mask XOR family against T1.  `constant_masks_rejected` derives contradiction from the actual `KeysProduct55` non-key marginal bound. It uses a symbolic delta-mass sum and the known State cardinality; no enumeration of coins/states. This control is caught.
2. **Lower-level plaintext leak:** `clear_rejected_by_T1` tests the same public kernel at two bit witnesses, with no queries and a direct clear output. Atom masses would be both zero and one. The general game rejects it. The headline parameterization in V1 bypasses this cross-witness requirement by changing the comparison inputs, not by falsifying that game theorem.
3. **Lower-level retry leak:** `retryRun_false/true` prove success indices zero/one for the exact eight-attempt `call31`; `retries_visible` confirms the standard observation retains that difference; `retry_rejected_by_T1` rejects a common public kernel. Thus success-index erasure is not hiding this control. The headline’s unconstrained early-guard parameter remains the V1 gap.
4. **No-query case:** exact arithmetic is nonzero, positive and below the claimed bound. It is not falsely advertised as zero in the formula.
5. **Large-query allocations:** exact arithmetic at `2^100` in each phase and `2^159` after, plus affine coefficient comparison for all fixed natural budgets. No arithmetic counterexample.
6. **Eight-attempt pole accounting:** independent exact fraction and source trace to the native conclusion and `total_numeric46`. No missing factor eight; no substitution of the hash-collision term for the pole term.
7. **Normalization/nonnegative mass:** inspected product marginal normalization, `keysProduct_total55`, finite uniform measures, and the staged failure-preserving construction. The constant-law control tests the decisive marginal consequence. No conditional-survival renormalization was silently used in the final unconditioned law.
8. **Witness validity at degeneracies:** inspected the actual clear-only types and compiled applications using their satisfier. No new incompatible universal-at-poles premise found. This is not a general completeness proof or a proof that a successful publishing run exists for every instance.
9. **All exported cells:** independent binary/literal/tree comparison of 16,384 cells and 1,520 public bytes. No mismatch after using the correct r026 source manifest. Old manifest/source-version mismatch was identified and retained in this report.
10. **Axiom audit:** all five headlines and all privacy-table names freshly checked/printed. No unexpected propositional axiom in the generic theorem, and no new axiom in successful controls. Opaque library symbols are classified above rather than called automatically harmless.
11. **Observer output nonemptiness:** finite support includes real/model outputs and an exhaustion value; the second phase is any function into a Boolean query tree. No favorable-observer-only hypothesis is present within that finite model. The finite address/interface limits remain explicit above.
12. **Publication Unit projection:** inspected both `nativeEmitX62` and `publishX`. The Unit callback does not erase the replay log, success index or terminal tags. Therefore “the theorem observes nothing” would be an incorrect accusation. Complete raw-byte recoverability was not inferred merely from that log’s existence.

# Compilation, source closure and reproducibility

All Lean activity was new small probe compilation on the build host, one scope at a time, admitted through `streamb-slots/turn.sh`; each scope had MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0, `lean -j1 -M5000 -DElab.async=false`, and a 120-second timeout. Free disk was checked against 64 GiB by the runner. No large recurrence or field enumeration was evaluated. Peak per-process RSS was 4,930,100 KiB (about 4.702 GiB); swap was zero in every receipt. `LEDGER.tsv` records successes and failures, exact target, wall time, RSS, swap, archive revision and source SHA-256. Raw host logs are not committed.

The runner is `tools/host_probe.py`; `tools/collect_receipts.py` extracts a short ledger and axiom sets. Its exact per-target command is `lake env env LEAN_PATH=<roots below> lean --root=<archive>/evidence/audit-20261130/lean -j1 -M5000 -DElab.async=false -o objects/<module>.olean <source>`, under the scope/time/timeout wrapper. Host lane is `project-offloads/codex-pv-audit/`. Archive directory labels were aliases; the ledger maps each to its exact committed source revision. No host user, address or home path is part of the committed evidence.

LEAN_PATH precedence: this lane’s `objects`; `project-offloads/unified-20261126/objects`; pinned package objects for Cli, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, plausible and mathlib in that order; then the pinned Aeneas objects. Lake/toolchain context is the pinned Aeneas library checkout, Lean 4.36.0-rc2. The initial development runs additionally put satisfier objects before unified objects. Final runs remove that extra root after checking the complete selected closure against the unified source and cache provenance; this environment change and missing cache-provenance evidence justify the seven focused compilations. These are reused objects for focused probes, not a claimed fresh full release replay. All project source dependencies must be present uniquely in this repository; the source-closure result below is required independently of cache availability.

Probe headline files: `lean/AuditHeadlines.lean` (five signatures/axioms), `lean/AuditSimulator.lean` (arbitrary-publication instantiation), `lean/AuditControls.lean` (three controls and T1 checks), `lean/AuditRetryHeadline.lean` (early-guard headline instantiation), `lean/AuditOpaque.lean` (eleven types), `lean/AuditTable.lean` (every table declaration), and `lean/AuditDirectControls.lean` (literal zero-mask prover and exact native publication extraction). Source commits and hashes are in the ledger. All theorem claims in these files have corresponding `#print axioms` output in the successful set. Declaration-only helper functions are not advertised as independent security theorems.

Nineteen target invocations are recorded: fourteen successful and five unsuccessful development attempts, totaling 115.09 seconds of target wall time. Every final probe file has a successful receipt at its current source hash. Final source revision is `a1c88ee189ca2d2e9f4a6b05cd953b3ce9231a52`; the final report/evidence commit adds no Lean source change. `AXIOMS.tsv` retains 44 successful declaration audits. The final successful targets are j011, j013–j016, j018 and j019; j012 is superseded only by an added axiom print in j018. No time or memory limit was hit.

Failed attempts and their residuals, retained rather than interpreted as security findings:

| Run | Residual/error | Replacement and successful evidence |
|---|---|---|
| j003 | Delta marginal sum `Σ x, if x(root 0)=0 then (if x=constantPC then 1 else 0) else 0 = 1`; also `¬(0,())=(1,())` in the observation. | Isolated the mass with `Finset.sum_eq_single`, then decided only the tiny Fin-8 inequality; j006/j018. |
| j004 | Recursion-depth error constructing membership of the enormous finite coin space in the impossible `sum_eq_single` branch. | Used `simp only [Finset.mem_univ, not_true_eq_false]` on that pure logical branch; no larger recursion/memory allowance; j006/j018. |
| j005 | Unsupported printer option `pp.maxDepth`. | Removed the option; j007/j015. |
| j008 | `rfl` could not expose `auditCall secret = I52 ... (auditEarly secret) ...`. | Explicitly unfolded the local call alias, then reflexivity; j009/j013. |
| j017 | Wrong namespace for the hash type in the direct-output probe. | Used its exact expanded type `Bytes → State`; j019. |

The initial cache preflight stopped because 842 objects no longer matched the old `OBJECTS.sha256` index. Inspection found later successful source-hash receipts in the pinned workspace's `walk.json`. The corrected preflight checks every selected source hash, object existence and either the old object hash (3,614 modules) or the matching later successful source receipt (842 modules). It records all current object hashes; the second branch is provenance from a source receipt, not a preexisting signed object-hash manifest. `CACHE-CHECK.json` has 4,456 checked imported project modules and zero errors. Toolchain/Mathlib/Aeneas remain the explicitly pinned external library roots. The two latest local probe source changes do not change that imported project closure.

Official closure checker on final Lean-source revision (`python3 closure-check.py a1c88ee189c` with all seven probe paths), exit **3**:

```text
commit a1c88ee189c: roots 7, closure modules found 4435
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 4
```

The reported duplicate names are `BinMerkle32Path`, `BinMerkleNodeCodec`, `EmptyRoots` and `Occupancy`, two paths each. The earlier scans at the initial six-probe revision and `c28ad24c5b3` also reported no missing files and these same four names. The exit status is preserved, not relabelled as a clean official-checker pass.

The four names are archival basename collisions in the published repository. The compiled binding follows `artefact/selection/SELECTION.tsv`: `BinMerkle32Path` and `BinMerkleNodeCodec` select `evidence/aspis-extraction-20261112/x6-ported-src/`; `EmptyRoots` and `Occupancy` select `evidence/pv-i1-20261117/lean/`. Namespaced `R0P.EmptyRoots` and `R0P.Occupancy` are separate modules. The checker follows the first same-basename candidate, hence its 4,435-module count is not the selected build closure. `tools/source_closure.py` resolves full module names using the published selection and verifies each selected source SHA-256. Its exact result, in `CLOSURE-SUMMARY.txt`, is: **4,463 modules; missing 0; ambiguous on selected module path 0; stale selection hashes 0**. `CLOSURE.tsv` gives every selected path/hash, including the seven audit modules. LEAD TO CONFIRM the intended published selection binding; the code and actual compiled path determine the binding used here. No selected source or archival duplicate was edited or deleted.

Artifacts: `AUDIT-REPORT.md`, `DECLARATIONS.md`, the seven `lean/` probes, `ARITHMETIC.json`, `BINDING.json`, `LEDGER.tsv`, `AXIOMS.tsv`, `CLOSURE.tsv`, `CLOSURE-SUMMARY.txt`, `CACHE-CHECK.json`, and the reproducibility scripts in `tools/`. There is no open Lean residual goal. Findings are scope/dependency findings supported by the probes, not a certification of a leaking deployed payment.
