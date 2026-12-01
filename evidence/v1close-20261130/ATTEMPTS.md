Goal B environment_public, attempt 1 (j002, source 2596113a9fe): failed at final rewrite. Pure cores withCoins_available, withCoins_publicCoins, nextStore_public, storeAt_public elaborated. Residual: environment31 ... (stAt38 ... (dig38 ... (fun _ => dig)) j) = environment31 ... (publicStoreAt ... dig j). Replacement unfolds only dig38 before applying storeAt_public; no tree or numeral unfolding.

Goal D full publication, attempt 1 (j004, source 04bb0e051ac): an invalid redundant irreducibility attribute on observationSupport62, plus elaborator recursion at dependent image membership. Full bound applications themselves elaborated without sorryAx, but the file failed. Isolated the pure dependent finite-image membership as V1FiniteImage.member_dependent_image before retrying the concrete application; protected withCoins50 from unintended expansion.

Goal D full publication, attempt 2 (j007, source 0b52d36dbcc): pure member_dependent_image compiled (j005), but its concrete Payment application still hits elaborator maxRecDepth while resolving the dependent image family. Replacement isolates the entire generic model-publication support and membership in V1PublicationModelSupport before specialization. No cap or recursion-depth increase.

D generic support preflight j008 failed on namespace resolution before its pure core could be tested: the extracted namespace context needed `open PTOP` after moving into V1Close. Corrected that scope; no proof-strategy retry or result claimed.

D model support attempt 3 (j009, source 5430696c65d): after correcting namespace resolution, the fully generic application still expands finite-enumeration/DecidableEq terms to maxRecDepth. The next isolation keeps Finset.univ opaque and removes the competing subtype DecidableEq instance, matching the already compiled carrier lane technique; no large recurrence is evaluated and no cap is raised.

D generic model support succeeds in j011 (source 1a8313eba8a) after shielding enumeration terms. Concrete specialization j013 still encountered the same competing subtype instance expansion because that setting is local, not exported. Apply the same proved isolation in V1FullPublication; this is a dependent specialization repair, not an increase in resource limits.

B role-reader pure control j012: noRole_cover and present_role_reads_one elaborated. absent_role_reads_zero failed because rewriting a dependent subtype carrier is not type-correct, and the fallback zero function needed rfl. Isolate the byte-free index value as (.arithmetic,1) before rewriting the carrier.

B public carrier j016: union membership and common anchors elaborated, but Subtype.ext inferred the source subtype for congrArg Subtype.val. Isolated the destination projection with its explicit PublicAddress/PublicObservation type. This is an inference repair; the underlying injectivity core is congrArg plus Subtype.ext.

B carrier attempt 2 (j017): kernel memory guard (-M5000) rejected the concrete Subtype.ext proofs; their diagnostic self-axioms are NOT accepted results. The union predicates were being reduced during definitional equality checking. Replacement isolates value-preserving injection and subtype value identities in V1SubtypeCarrier, makes concrete union maps opaque, and applies the generic theorem. This follows the carrier lane proof pattern and does not raise either Lean or cgroup limits.

D native emission j018 failed before proof checking because eval needed the MemoizedProgramLaw namespace. Added that open and autoImplicit=false; no theorem result from the failed file is claimed.

B public output core j022: issued42_public and publishX_public elaborated; gates42_public retained only record projections and function composition after rewriting the three fixed guard equalities. Close this definitional residual with rfl.

Round 1, j025: attempt33_replaceData retained local let-bindings after unfold,
so rw could not see the installed attemptData7 term. The pure normalized
attempt-data equality compiled. Replace the local proof by simp only on
attempt33 and the supplied equality (zeta reduction); no recursive execution
or large numeral is normalized. Dependent declarations from this failed file
are not accepted evidence.

j026 succeeds: exact labelled-tree and native-program normalization of raw
variant/store and overwritten coins. j027 isolated material33_encoder_congr
successfully but congr descended into the prelude's concrete continuation and
hit elaborator recursion. Replace generic congr with congrArg on the symbolic
bind function, and add the missing Bytes namespace. No bound or cap increase.

j028: explicit bind congruence removes the recursion problem. Residual is
material33 congruence under a let context and a match on some ns; close it
using simp only with the already isolated symbolic material theorem. The
prefix-recovery lemmas elaborate but are not accepted until the import is clean.

j029 succeeds on the five prelude/prefix-recovery declarations. j030 checks
the isolated openingCode erasure core and opening-material map successfully;
the file fails only on missing Provenance.SRun namespace and the final
record-projection equality in afterPrefix6. Add the namespace and rfl to the
remaining equality; no semantic goal is assumed.

j033 succeeds on the installed finite-witness builder and exact address-set
normalization. j034 elaborates all original-address embeddings and injectivity
but fails on a missing section opener paired with end Installed. Add that
section delimiter; no mathematical proof changes.

j035 succeeds for all installed-carrier embeddings. j036 fails on the missing
ComposeStopV namespace for CovPrefix37 and on definitional equality expanding
the concrete joint decoder at average_equiv. Isolate uniform pushforward under
a bijection as V1FiniteLaw, keep jointOf23 opaque, then specialize it. This
retains the none atom and does not condition on sampler success.

j037 compiles the pure finite-law bijection lemma. j038 specializes it without
recursion, but simp did not unfold the unapplied joint42 function. Replace
that conversion with an explicit function equality proved by rfl and rewrite
it before applying the generic lemma. This is a local definitional mismatch,
not a new coverage assumption.

j039 succeeds: joint42's complete law, including failure, equals the fixed
publicJoint law on public entry. j040 fails before the coordinate-split proof
because imported notations make ≃ ambiguous; use _root_.Equiv explicitly.
The later inference errors depend on that missing definition.

j041: the coordinate-split left inverse retains beta-redexes around the if;
split cannot see it. Add dsimp only before splitting. The right inverse and
averaging steps elaborate; no concrete table is evaluated.

j042 succeeds for the coordinate splitting/averaging core. j044 compiles the
footprint injection and pointwise decoder factorization but its concrete
uniform-law specialization expands reducible decoders or subtype enumerators.
Keep the fixed footprint, reader and decoder opaque and remove the competing
subtype DecidableEq instance at that specialization. No recursion cap increase.

j043 times out at 120.06 seconds (717568 KiB peak, zero swap), with no
completed declaration output. It is not rerun unchanged. Split native emission
input congruence into V1NativeEmitInputs; use explicit outcome cases and keep
replayLogX opaque, so rfl is never attempted on the publishing branch before
public-input/variant/nonce equalities are supplied. Compile that pure core first.
j045 succeeds on the challenge law with fixed footprint coverage retained.

j046 reduces in seconds after the split, but split still sees the outer
outcome match in its publishing case. Add dsimp only before splitting the
index guard. j047 fails on the missing T1AssemblyPivot.indicator namespace;
subsequent displayed goals depend on that unresolved identifier. Add the open
before retrying the already isolated finite point-mass core.

j048 succeeds for the native emission-input pure core. j049 leaves only
if retry o then 0 else 0 and a finite singleton sum in callLaw_first_point;
add ite_self and simplify the generic singleton sum with equality orientation
normalized. This is over an abstract finite O, with no concrete recurrence.

j051 succeeds on the generic terminal point-mass law. j050's native
specialization gave s0 and s1 as metavariables before rfl, so elaboration
incorrectly unified the two call records; pass both calls explicitly before
the public-field reflexivity proofs. The downstream native equality is already
structured as guarded-tree equality followed by this isolated emitter lemma.

j052 succeeds for the complete native observation normalization. j053's
terminal baseline application reaches a Fintype instance mismatch: the imported
baseline/attempt law retains Subtype.instDecidableEq, while the local file had
disabled it for earlier carrier work. Remove that unrelated local setting in
this file, preserving the original baseline's finite enumeration instance.

j054 succeeds on baseline_public_terminal for every observation event when
publicEntry fails. j055's extra allocation binding lemmas omitted their
section-only hw/he assumptions from elaboration; explicitly include hw he.
The pure extensional callback equalities already elaborated. No totality
condition is weakened or dropped.

Round 2 preflight j058: missing committed source after sparse-checkout git add rejection. No Lean invocation and no resource retry. Replaced with git add --sparse and committed source; j059 compiled the pure field-expectation lemma successfully.

j061 V1AttemptKernel: duplicate local instance declaration name outputFiniteKernel inherited from V1FieldKernel. The pure render label/no-sample core and field-expectation specialization had no residual goals; renamed the local instance outputFiniteAttemptKernel, preserving the symbolic proofs. Replacement j063.

j064 V1PublicationFootprint: namespace PModel was not opened, the Equiv notation was ambiguous, and unnamed coordinate metavariables remained in path/salt list membership. The core was split into pathValues_congr and openingsOf50_congr from the start. Opened PVSim, used _root_.Equiv, and supplied the exact coordinate at each membership application. No recurrence/numeric reduction or added premise. Replacement j065.

j065 V1PublicationFootprint: pure pathValues_congr passed; the remaining salt membership goals compared local q with qs.getD i 0 after simp. Isolated by giving hq the local q type before splitting its lists; no mathematical change or larger tactic/resource budget. Replacement j066.

j068 V1ReplayFootprint: parentReads_congr, pathReads_congr and queryPaths_congr passed. Residuals were unavailable List.flatMap_congr_left / flatMap_eq_flatten_map names and ambiguous Byte. Replaced flatMap proofs by its definitional map/flatten form (already used in the selected AspisPrivacyCertificate63_70c proof) plus List.map_congr_left, and qualified Prelude.Byte. Pure parent/path cores remain unchanged. Replacement j069.

j069 V1ReplayFootprint: all replay congruence cores passed. Only replaySlots_public retained List.ofFn (queryReplaySlots ∘ ...), preventing projection simplification. Added Function.comp_def at that isolated list-shape lemma so the pointwise path lengths reduce; parent recursion stays opaque. Replacement j070.

j071 V1CallExpectation: expect_callLaw_succ and callExpectation_map passed. In expect_callLaw induction, broad unfold expanded the symbolic predecessor recursion on the left into a match, so change could not recognize tail. Replaced with a single right-hand-side recursion rewrite; the proven pure one-step sum core is reused. Replacement j073.

j072 V1PublicPublicationLaw: missing Bytes namespace caused malformed definition, publishX_public required its inherited Fintype F, and Prod.ext rfl fixed the pair prematurely. Added the namespace/type instance, supplied the explicit footprint-membership unfolding, and separated pair projections. Underlying public footprint and TR-law cores remain compiled. Replacement j075.
j073 V1CallExpectation: induction reduced to equality of the same tail with expect expanded on just one side. Added expect to the final scalar simplification, without unfolding callExpectation. One-step sum and map cores remain unchanged. Replacement j074.

j074 V1CallExpectation: simplification still unfolded expect only in the tail's function argument. Replaced that induction arithmetic entirely by a separately stated expect_retry_split with tail : ℚ. It proves the scalar sum split independently; the recursive theorem now applies it without unfolding the tail. Replacement j076.
j075 V1PublicPublicationLaw: higher-order unification could not infer the reader algorithm through the publicPublication wrapper. Unfolded only that wrapper and supplied the explicit algorithm to the already compiled tr_algorithm_law. Full-publication congruence remains the separate core. Replacement j077.

j078 V1Simulator: missing namespace openings for CanonicalWords18 and TowerBasis caused cascading malformed signatures. Added PTOP.ComposeArithmetic18P and PTOP.LinkModel. The pure attempt/call/publication components were already separately compiled. Replacement j079.

Round 3 j081 V1SemanticPath: the pure step existential did not determine its
output before projecting value; the C2 count application omitted its tree
flavour; a let prevented rewriting the accepted prelude. No mathematical
hypothesis changed. Split output/continuation construction explicitly and
simplified the prelude match. Replacement j082.

j082 V1SemanticPath: existential output inference still unresolved; allowing
C2 unfolding reached the recursion limit before selecting its flavour; a
nested bind inferred the wrong split of the path length. Kept the step as a
separate pure lemma, supplied its full three-answer result, restored opaque
C2 and selected TreeFlavour36s.c2 explicitly. Replacement j084.

j084 V1SemanticPath: step_prescribed_path passed. Semantic.Success and the
final JointCall still had undetermined existential projections, and bind
lengths needed explicit association. Supplied the complete symbolic Run and
Success records, named the prefix event list and separated a typed path from
its natural-number length equality. Replacement j085. No tree evaluated.

j083 V1HelperReachability: timeout 124 at 120.03 seconds, peak 719456 KiB,
swap 0, no declaration output. It was NOT retried unchanged. Split the field
cardinality argument into V1FieldCard, replacing broad norm_num over Q4 with
card_congr followed by a symbolic Fintype.card_fun equality. j086 compiled
that pure core. The dependent helper module now imports it (j087).

j085 V1SemanticPath: step core passed; supplied Run retained z0.value/z1.value
while the simplified continuation used their sampled values. The final bind
was also missing an expected continuation type. Normalize only these record
fields and give the final continuation explicitly (j088); the output lengths
and tree-count lemmas are unchanged.

j087 V1HelperReachability: timeout 124 at 120.06 seconds, peak 709776 KiB,
swap 0, still no declaration output. Split AGAIN, not rerun unchanged:
V1SampledHelper isolates only sampled non-pole existence, prints its imported
sampler theorem before the proof, and V1HelperReachability consumes that
result. A read-only admitted 2G metadata check found the cached sampler,
sparsity and witness objects present (425320, 136544 and 113624 bytes);
V1FieldCard is 23976 bytes. No cache copied, rebuilt or deleted. j089 tests
the isolated sampled core; the dependent file waits for that result.

j088 successfully compiled the complete symbolic semantic/prefix path, wall
103.45 seconds, peak 4403832 KiB, swap 0. Standard axioms only. It is reused.

j089 V1SampledHelper timed out at 120.05 seconds with no output (712836 KiB,
swap 0). Missing output alone does not identify import versus elaboration.
Isolated the sampler import as V1SamplerImport: j090 succeeded in 7.62 seconds.
Changed the pure sampled core to keep helperClear23, canonicalRep22 and
challengeState opaque and replace simpa with explicit sampling/Equiv rewrites;
reduced the heartbeat limit. j092's mathematical core elaborated with standard
axioms, but its temporary stdout-flush diagnostic mixed BaseIO with IO. Removed
the diagnostic. j094 compiled the final core in 6.55 seconds. No unchanged
memory/time-limited job or enlarged resource cap was used.

j091 V1AttemptExpectation: expect_average passed. The pure mixture sum had a
scalar between the outer and inner sums, so sum_comm did not match. j093 tried
distributing that scalar, but still left it between the sums. j095 instead
retained the outer factor and distributed the test multiplication; its extra
factorization rewrite was redundant because the target was already
(1-failure) * sum_x sum_i (...) = (1-failure) * sum_i (...).
Removed only that rewrite; j097 retries the isolated scalar core and its
consumer. No probability normalization or coverage hypothesis is added.


j097 successfully compiled the isolated scalar expectation core and its attempt-law
consumer, wall 9.97 seconds. j096 compiled installed helper reachability, and
j098 compiled installed prefix coverage with HelperReachable discharged. j099
compiled public-field constant normalization, and j100 compiled the generic
always-refusing branch. Their exact measurements and source hashes are in LEDGER.

j101 V1ConsistentHelper: the isolated address-length census used an ambiguous
frameAddress name (Fixed versus Repaired). No semantic preservation premise
changed. Qualified AspisRR.Repaired.frameAddress; j102 passed in 7.41 seconds.
j103 then connected public entry to an actual consistent accepted prelude and
successful semantic prefix in 4.27 seconds. These are helper-boundary results,
not whole-attempt arithmetic/opening reachability.

j104 V1Round3Axioms passed, wall 7.29 seconds, peak RSS 4836628 KiB, swap zero.
All 20 audited new declarations use only standard axioms. All 52 current
source files match successful receipts. Round 3 used 24 invocations (12 success,
12 failure); cumulative 103 (52 success, 51 failure). No unchanged successful
compile or full regression was repeated. The next unused label is j105.


## Round 4: j105–j155

j105/j106 isolated material-recovery failures were projection/padding rewriting:
select the accepted padding before expanding the backbone/prelude wrapper.
The changed V1MaterialRecovery passed j108. It reconstructs the same material
at code3 and code4 and retains the helper-success witness.

j107/j109/j110/j111 were namespace/type-name errors in the symbolic arithmetic
length core (JointCall, SRun). j112 used reserved `prefix` as a local name.
After local qualification/renaming, the independent length and role cores
passed j113/j114, and installed arithmetic coverage passed j115. No arithmetic
coverage hypothesis was added to the installed result. j116 applied an extra
argument to List.length_ofFn; corrected decoder-length/refusal bridge passed
j117. j118 fixed nil-length and Boolean-guard rewriting in the abstract path
core; j119 passed. The PPath result alone was never treated as a Hash execution.

j120/j121 tested the isolated one-row consistent extension: reserved `at`, a
let-bound finite set/cardinality, and then 500000-heartbeat exhaustion while
reducing finiteOracle through sampler code (97.79 seconds). Split generic
three-answer computation into V1RowExtensionCore, keep concrete oracle abstract,
and qualify frameAddress. Core passed j123 and extension passed j125. No
heartbeat or memory increase was used.

The concrete material/salt proof produced repeated reduction failures. Each
replacement isolated a different pure core BEFORE the next attempt:
- j122: direct concrete role proof exceeded recursion depth when substituting
  sampler outputs; also corrected role-set composition notation.
- j124: sealed saltsCode but concrete material substitution reached the kernel
  memory limit (peak 5120544 KiB).
- j126: symbolic salts_path core passed; j127 used its existential output in
  concrete material, but interpreter reduction exhausted memory (5121388 KiB).
- j130: abstract two-salt-block core needed Bytes namespace; j131 passed.
  j132 applied that abstract core to concrete material, still exhausting memory
  (5121964 KiB).
- j134: abstract return continuation still unfolded concrete sampler counts;
  binding proof exceeded kernel recursion and the tail exhausted memory
  (5120312 KiB).
- j136: normalized-cursor initial_stream_path core passed. j138 used this
  symbolic path but still specialized material before proof checking; kernel
  recursion/memory failure remained (5120356 KiB).
- j140: changed the pure material definition to carry ALL three counts as
  variables, proved source-binding and salt-continuation roles symbolically.
  This passed in 10.30 seconds. j141 specialized by the definitional equality
  material_symbolic and passed in 10.32 seconds. This resolves that reduction
  goal; no higher cap, unchanged memory rerun, or six-attempt blocker remains.

j128 corrected membership/namespaces in row freshness; j129 passed the original
stronger invariant. Public-frame analysis showed that the invariant should
quantify only protocol-shaped payload widths, so the source changed and j133
compiled the final invariant. This was not an unchanged repeat. j135 corrected
namespace/simp issues in prefix freshness; j137 passed. j142's semantic freshness
failure was unqualified Fixed.challengeInput/advanceInput; j144 passed. j139
independently passed bounded retry transport for the used attempt indices.

j143/j145's precommit membership needed a named mark_roles44 application and
small path-length simplification instead of unfolding the opaque role set.
The final full prelude-publication coverage passed j148. j146 fixed a malformed
payload-length expression; j150 then exposed ready_width35/input explicitly
for omega. Complete honest-prefix freshness passed j152. j151 independently
passed the installed terminal equality from the original witness facts.

j147 isolated the consistent-row induction: corrected eval_answers8 equality
direction, removed a solved extra tactic, and generalized the earlier program's
return type across recursive extensions. j149 passed. j153's sumcheck bridge
needed the ComposeCheckZero namespace. j154 passed both the same-oracle
SumPath bridge and consistent_passing_sumcheck. The generic latter still names
freshness and room obligations; the complete installed composition is next.

j155 is the single round-four axioms audit of 56 declarations: exit 0, wall
10.70 seconds, peak 4854048 KiB, swap zero. All use standard axioms only.
Exact source revisions, hashes, status and measurements are in LEDGER.tsv.
No unchanged successful target or full regression was repeated.

## Round 5

- j158: circle_of_zero_sample reduced the zero limbs but retained the pure guard `decide (True ∧ True)`. Isolated Boolean core resolved by `true_and`; j160 succeeds. No circle exponentiation unfolded.
- j161: passing_suffix_extension retained the sumcheck expression because the preserved equality had a local `sum` alias. Pure rewriting core: unfold only this alias in hsum, then rewrite the successful cut; j162 succeeds. No changed statement or added premise.
- j164: installed arithmetic wrapper could not resolve local R52 notation. Replaced it with canonicalRep22; j166 passed.
- j165: scanner-cons continuation inference failed. Supplied the continuation/count explicitly; j167 passed.
- j168: opening material recovery retained code3/code4 aliases. Isolated the two boundary recovery equalities and unfolded only aliases; j169 passed.
- j170: opening PPath had a wrong event namespace, implicit fold argument and unresolved path count. Split the scanner/tail subpath; j171 exposed only count/alias rewriting goals.
- j171: supplied symbolic path counts and isolated the recorded salt/tree subpath. j173 then hit Lean memory limit (exit 134, 23.59 s, 5120848 KiB), without a cap increase.
- j172: opening-role attachment used an extra reflexivity goal and omitted a continuation argument. Isolated the roleSet_bind_cont44 application; j174 passed.
- j173 replacement: split the opening proof into V1OpeningTail, V1OpeningTreePath and V1OpeningPath. Tail j175 passed. The concrete salt recording in the tree-path file still hit memory in j176 (exit 134, 20.51 s, 5120796 KiB). Replaced concrete recording evaluation by record_program_path (generic structural induction), salts_record_path with symbolic n, and folded_tree_path with symbolic height. j178 and final opening path j180 passed at the SAME cap. No unchanged memory retry.
- j177: TranscriptRange wrapper used reserved binder `prefix`. Renamed it hpref; j179 passed.
- j182: late coverage retained let projections, missing env_none44 arguments and Boolean conjunction conversion. Isolated arithmetic success and opening-path attachment separately. j183 retained an explicit result hole; j185 then exposed fixed.publicInput versus s.publicInput and prior-code alias mismatches. Matched both sides of the equality and unfolded only the prior alias; j187 passed. No extra visibility premise was added.
- j184: generic full TR footprint retained 0+j. Added the elementary zero-add simplification; j186 passed.
- j188: TR partition proof retained the sourceBinding1 conditional. Simplified that site alone; j189 passed.
- j190: installed TC coverage could not infer the data argument, which precheck52 does not consume. Supplied data explicitly; j191 passed.
- j194: installed publisher law lacked the T1AssemblyPivot namespace for push. j195 then reached a recursion-depth failure at law application. Isolated hTR before applying the law in j197; the remaining issue was reducibility of finite coordinate carriers. Marked those carriers locally irreducible and removed the subtype decidable-equality instance, as in the predecessor law. j198 passed without raising any resource limit.
- j196: generic kernel transport had the same reducibility recursion and an uninferred downstream kernel. Isolated tr_algorithm_average, kept its carriers opaque and supplied the kernel explicitly. j199 proved both declarations but rejected duplicate local attributes; removed the duplicates, j200 passed.
- j202: joint visible-kernel transport left the table element type unbound at average_coordinates. Supplied State and the explicit downstream lambda; j204 passed.
- j205: finite-attempt assembly rewrote decoded control under unreduced record projections, leaving the five gate fields unchanged. Reduced only the kernel/public-gate projections before rewriting the decoder equality; j206 passed.
- j207/j209: installed attempt normalization could compose the finite-attempt law, but the sampler scalar theorem would not rewrite despite identical printed expressions. The isolated cause was different finite enumeration instances. Removing the local subtype-instance policy (j210) moved the mismatch to the outer attempt; making Finset.univ transparent (j212) did not resolve it. Exact equality composition (j214) hit recursion depth. These are elaboration/binding experiments, not six different mathematical attacks on baseline equality.
- j211: simulator terminal branch reduced to `if False then ... else c = c`; supplied the exact negative-condition proof; j213 passed.
- j215: eight-retry transport hit the heartbeat budget after 100.53 seconds at the final recursive-law application. Split decoded_observation_test into its own pure lemma, kept callExpectation locally opaque and supplied the downstream event explicitly. j217 passed in 6.74 seconds, same cap, no unchanged retry.
- j216: forcing the selected files' high-priority Classical enumeration instances timed out at 120.03 seconds. Split the whole installed wrapper into the generic covered_attempt_simulator and a short coverage-only wrapper. j218 first exposed an absent imported namespace; removed it and fixed the explicit guard bindings. The same high-priority instance route timed out in the smaller generic file (j219, 120.09 seconds).
- Replacement for the enumeration issue: V1FiniteEnumeration.push_uniform_enumeration (j220, passed) proves the pure finite-law fact by Fintype subsingleton equality. j221 used it to transport the sampler scalar without enumeration reduction, leaving only normalized simulator-kernel congruence. Unfolded only simAttemptExpect and used structural congruence; j222 passed in 13.91 seconds. The installed record is no longer unfolded by the normalization proof. No memory or heartbeat cap was increased.
- j223/j224: the shortened installed passing wrapper and exhaustive-guard wrapper both passed. No coverage, reached-opening, or passing-guard premise remains in installed_attempt_public.
- j225: the call wrapper qualified callLaw31 with CallLawPivot rather than ComposeTerminal31P. Corrected the namespace; j226 passed.
- j227: direct baseline normalization timed out at 120.07 seconds. Replaced implicit instance conversion with structural congruence after unfolding only baselineInput62/dig38 and retaining recursive/large definitions opaque. j229 proved the declaration but failed an opacity attribute placed before its namespace was opened. j231 again proved it but rejected marking reducible abbrev I52 irreducible. Removed that unsupported attribute (no unsafe-reducibility override); j232 passed in 7.84 seconds.
- j228: publicAnchor_value needs Fintype E in its existing signature. Added the same finite-target-field assumption already present in the headline; j230 passed.
- j233: baseline_public on the witness-independent common oracle passed in 8.49 seconds. The event may inspect the entire common oracle; the scalar factorization uses its source restriction only at the public anchor. Arbitrary two-phase distance transport is a separate remaining theorem, not claimed by this identity.

## Round 6, j236: raw union bridge timeout
The combined raw-observer definitions/approximation/unit file timed out at 120 seconds (721896 KiB, swap 0), before a theorem marker. Isolated the pure raw observer and model-output equality into V1RawUnionDefs, and removed high-priority Classical.decEq from that new header; the pending V1RawUnion now imports that core. No unchanged retry or larger resource cap.

Round 6 j239: publicFamily_view and familyAnchor_value elaborated, but familyAnchor_shared exhausted 800000 heartbeats at rfl comparing source and zero-column anchor maps. Replaced concrete reduction with the carried address_val projection followed by the already-isolated familyAnchor_value; no cap increase.

Round 6 j240: raw approximation still timed out at 120 seconds (721912 KiB), with the normalization core now independently green at j238. Replaced direct exact core conversion with mass_fintype_congr62 / mass_pair_plus_enum62, preserving symbolic enumeration independence; inserted command markers to locate remaining work. j241 isolated an implicit-transparency store mismatch in address_val: use the family record store on both anchor expressions.

Round 6 j244: conditioned composition completed up to the final inequality, where the outer Space mass used classical versus inherited decidable equality for the same finite oracle carrier. Isolated the outer mass equality with mass_fintype_congr62. Original-premise adapter compiled independently at j245.

Round 6 j246: outer mass conversion is discharged; the remaining residual is equality of the two printed-identical oracle/coin sums under different Fintype enumerations. Isolate that pure core as V1OracleMean.oracleMean_enumeration before applying it. j247: factorization application needs a.store rather than v.walletLocal.store while publicFamily is opaque; corrected that argument.

Round 6 j252: native observation encoding was removed using native_observation_supported; residual was the unchanged stmtOf before-phase projection, now explicitly simplified. The deconditioning boundary and outer conclusion had the same enumeration mismatch solved at j250: both now use the already-tested mass and oracle-mean lemmas.

Round 6 j258/j260: imported notation made unqualified ≃ ambiguous. Switched to explicit root Equiv / existing ≃ₑ notation. The no-tape core also required an explicit average_const application instead of simplification; no arithmetic reduction is involved.

Round 6 j262: data-oracle equivalence timed out (120.10 seconds,721136 KiB) after disambiguating its type. The generic Finset equivalence introduced a separate DecidableEq for membership, forcing concrete carrier conversion. Replaced it with direct maps between the already-typed AU/PublicOracleAddress predicates, using the independently compiled dataFamily_union only for membership. No full reduction or larger cap.

Round 6 j263: direct carrier maps also timed out at120.07 seconds/721188 KiB. Isolated just the equivalence and its byte projections in V1DataOracleCore, and explicitly aligned DecidableEq Bytes with the classical membership predicate captured by AU. The finite column enumeration is unchanged; the anchor transport is now a separate dependent target.

Round 6 j264: full-publication support compiled through real-output decoding. Removed a duplicate irreducible attribute and explicitly unfolded only the public publisher pair to show that its publication component ignores pv/nonce; pubOf50 remains opaque.

Round 6 j265: the isolated direct-map core still timed out (120.09 seconds,721640 KiB); the specific Bytes instance did not resolve it. Next isolate only equality of the two oracle TYPES (V1DataCarrierType), by unfolding AU and rewriting the already-proved finite-set equality, before building any equivalence/map. This tests whether the obstacle is carrier conversion or map construction.

Round 6 completion:
- j267 isolated only the carrier type equality and passed; j268 proved the pure finset cast value/symmetry lemmas. j269 replaced all direct map construction by Equiv.cast and passed in 11.62 seconds; j270 anchor transport passed. Thus the j262/j263/j265 timeouts are resolved without any larger cap or changed mathematical claim.
- j271 failed because rawDet's observation type was not inferable in an isolated equality. Supplied Pi explicitly; j272 proved arbitrary-data baseline factorization.
- j273/j275 could not rewrite the no-tape marginal because the source mass used a different Fintype oracle enumeration. Isolated that equality with mass_fintype_congr62, then used oracleMean_enumeration. j277 exposed a second distinction, Boolean equality's decidability, and a hidden equivalence alias in the table round-trip. j279 resolved the latter by stating the exact table equality; the remaining indicator used classical versus Boolean decidability. j280 installed ONLY the local instance for (b : Bool) = true (not broad Classical.decEq) and passed in 11.87 seconds. No numerical probability or premise changed.
- j274 reconstruction lacked the dataFamily import; j276 then isolated the remaining original source binding after callback substitution. Rewriting that binding explicitly closed the record equality at j278. Original records, all their data, and both allocation callbacks are identified exactly under existing premises.
- j281 pinned-payment file omitted the PublicProtocol import. j283 corrected the import and compiled all sixteen bundled original source hypotheses directly from privacy_one_spend_inhabited; no new premise or changed satisfier.
- j282 proved all three requested original-record simulator/two-witness/100-bit headlines. j284 proved full publication decoding for arbitrary original native data. j285 proved the fixed full-publication payment simulator and 100-bit instance. j286 rejected both old leak controls at the new fixed-protocol/shared-publication boundary.
All timing/resource/source evidence is in LEDGER.tsv. Successful generic/new privacy declarations use only standard axioms; the pinned satisfier retains the already-named library constants. No unchanged successful target was recompiled.
