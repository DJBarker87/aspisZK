# Real-payment satisfier plan

Source base: daddc81fae923085990298f2ab96dafe067056f4. Current format only.
Target: PTOP.AspisPrivacyCertificate62.privacy_one_spend_final, in
 evidence/clean-20261126/lean/OneSpendFinal.lean.
Implementation reference revisions: 3f7ef8d44b9 / c88da9f6fbd. The exporter
will record the exact current hashes of every Rust source it consumes and
compare them with these references; a reference label is not a source equality
claim. No compilation has run in this lane when this plan is committed.

The payment is aspis_prover::r0_fixture::prepare(false), which the cost-probe
timing fixtures consume. It constructs the transfer witness from the fixed
pool/deployment inputs, constructs the empty tree and live snapshot, and calls
compile_pool_v1_pair_forest_private_transfer_merged_c1_v1. The returned
semantic_c1 is the witness source, not a zero-column or balancedCopyPre model.
The public record will use the code's physical row convention, coefficient
permutation, first coefficients, inactive schedule, selected mask weights,
shift polynomials, interpolation nodes and domain. Its challenge-dependent
fields will be bound through challengeOf22/issued42, with an exported honest
challenge record as a separate identifiable example. An arbitrary constant
query point or zero terminal is not the intended binding.

Methods: A = symbolic theorem, B = small decidable fact, C = optimized Rust
certificate plus a Lean checker with a correctness theorem. The sizes below
are carrier sizes or numbers of cells, not promises to enumerate those
carriers. A C item remains open until both its checker and its application
compile. D is reserved for an actual obstruction, not an unfinished proof.
No D has been established by source inspection so far.

| Hypothesis | Concrete value and size | Proposed method and remaining bridge |
| --- | --- | --- |
| terminalShape | Public shape of the real copy-inactive schedule and code shifts; 1024 physical rows, 3 claim points, 16 trace lanes | A: physical-row/shift identities and inactive-copy lemmas; B or C for the small static schedule binding. Prove equalities of selectors, never normalize a complete terminal. |
| hfacts | Code = insert pivot g.inactive, with pivot the code's first copy-inactive row; all 810 copy-inactive rows and the pivot removed from g.inactive | A: FamilyInactiveFacts fields from erase/insert laws; B or C for schedule membership. Keep the padding pivot separate from trace dependent row 1023. |
| hcode | The same Code, cardinality 810 | A: use schedule count theorem after binding; C fallback: explicit 810 row indices, sorted uniqueness and exhaustive schedule comparison, checked by a list checker. |
| instance_added | s is literally I52 at this payment, canonical rep, native public functions and callbacks | A: equality by construction of s, without reducing payment data; record the instance definition. |
| guard | AspisRR.Public assembled from this transfer's encoded public bytes, variant tag and transcript framing | A: reduce sourcePublicCheck to framing/length/canonicality; B for fixed small tags; C for public-byte list length/canonicality if needed. Exact byte count is an exporter output, not yet measured. |
| w26 | The real selected mask weight for helper lane 26 is zero, on every list | A: selector-mask linearity and helper coefficient zero in the code-attached weight definition. Avoid evaluating the terminal registry. |
| hpre | Lift the actual 16 by 1024 M31 compiled cells into F, lanes 16 through 28 zero; 16384 base cells, 29696 model cells total | A plus C: canonical-cell certificate and typedColumns membership. I3.hpre_join39 is an alternative only after its actual CompileReturn32 and platform premises are discharged. A runtime compile return alone is not a Lean proof of that premise. |
| geometry | Native query chart of size 2^18, 4 points per fibre, with the code's coefficient order | A: field/base closure and circle-fibre lemmas applied to the native chart; C for any fixed permutation binding. Do not enumerate 2^18 by 1024 geometric equalities. |
| chart | Native domain of size 2^20 and its fibre query chart | A: quotient/remainder index identities and native domain formula. |
| degree | The code terminal attached to the transfer's semantic public record, universally over pc and issued challenges | A: I3.composeFinalV_degree42 for every withCoins50 s pc.2 after constructing OraclePublicRecord42 (weights, shifts, 56 coefficient identities) and the platform fact. The theorem is not merely an honest challenge fact. Alternatively apply degree_join42_of_record to arbitrary columns. No finite challenge enumeration is proposed. |
| valid | The same compilation, every pc and covered clear passing issued record | A plus C: I3.validCov_join49_literal after its standard-library contracts, PlatformWord64, CompileReturn32, semantic-public correspondence and length-ten shift are established. If a concrete compilation refinement is too expensive, isolate the algebraic value/copy agreements from certificate-checked compiled columns and use model_all_masks49 at that pure core. Do not assume either route's premises. |
| nodes_distinct_added | Code interpolation nodes, 28 F elements (Fin 28) | A: embedded natural nodes injective below the prime characteristic; B only for small index bounds. |
| helper_balance_added | Copy helper of the actual compiled pre, index from compiled next-pair index, transfer variant; 1024 rows, 136 links | A plus C: certificate of each link's producer/consumer value equality and endpoint inventory, followed by symbolic cancellation of paired rational helper terms for arbitrary lambda and chi. No 1024-term concrete field sum reduction. The clear premise remains exactly as stated. |
| material_degree_added | oracle23 on the actual pre for every Material4 and alpha | A: degree_join42_of_record at a public record with semanticChallenges22 from the arbitrary material and arbitrary alpha; proof does not depend on material values. This is stronger than the target's passing-issued premise. |
| material_cube_added | row14 equals cube for every Material4, including parse defaults | A plus C: symbolic cube linearity, Boolean interpolation, and compiled relation/copy certificates extended through the actual source masks and balancing. The stronger all-material quantifier must include pole operands and parse defaults. Check that no clear/challenge premise has slipped into the supplier. If this is false, compile its smallest counterexample and stop without changing the target. |
| padding_support_added | padding23 of every Ready21; 1024 cells, active set complement of 810 rows | A: balanceColumnsAt support and bSource2 padding support, transported by canonical rep. Parsing failure uses readyPair23 = 0 and satisfies the same generic support lemma. |
| padding_total_added | Same padding, every Ready21 | A: balancing has zero sum; reindex by layout.phys and canonical rep. Use a symbolic sum theorem rather than an exported sum for one ready record. |
| weights_total | allocateWeights := fun _ _ => true | A: constant callback application. Permitted by the theorem. This represents successful mathematical allocation; native code uses fallible reserve/allocation, so this is not a totality assertion about actual memory allocation. |
| evaluation_total | allocateEvaluation := fun _ => true (256 evaluation cells) | A: same successful-allocation model, with the same native allocation limitation. |
| walletKeys_added | nu cn := uniform on State; mu pc := product over 264 coordinates; 8 nonce coordinates; State has 2^256 values | A: product construction, positivity, finite sum of uniform = 1, and 2^190 <= 2^256. Never enumerate State or PC50. This instantiates the wallet probability law, not a deterministic fixture seed and not the payment's owner key. |

The typeclasses and law-bearing arguments are also obligations:

| Argument | Intended value, size and method |
| --- | --- |
| F, Field F, Fintype F | The exact M31 quadratic tower QM31Exact used by I3 (4 prime limbs, cardinality (2^31-1)^4). A: existing exact-field instances; prove any identification with the FieldInstance54 tower before reusing its words/tower. |
| E, Field E, Fintype E | The code wide extension, 8 prime limbs. A: existing field construction plus a proved transport from its base to F if needed; not a product ring. |
| base | Image of M31 in F, cardinality 2^31-1. A: canonical prime embedding. |
| words | CanonicalWords18 base, Fin 2147483647 equivalent to base with the natural-cast value law. A: reuse or transport the existing words54 proof, never assume the law. |
| tower | TowerBasis base, 4 additive coordinates with base linearity, reconstruction, embedded-coordinate and basis-zero laws. A: reuse or transport tower54 or construct directly from quadratic algebra coordinates; no basis law is a premise of the final satisfier. |
| ext | E5 equivalent to E (8 canonical prime limbs). A: coordinate equivalences and their inverse laws. |
| Pi, Fintype Pi | Unit with publish0 the constant Unit publication; size 1. B/A: existing finite instance. It is a permissible observer parameter and does not change the payment witness. |

Remaining data arguments: terminal is terminal40 at the code semantic public
record, never a placeholder zero function. pre/index/variant are extracted from
the compilation. store and history can be the empty initial store/history.
AttemptData must use the current-format encoders and exported fixture operands;
retained challenge lists and witness columns will be hashed separately. The
public domain/query/fold charts use the native formulas. Guard callbacks will
use the code-attached current predicates where applicable. For existential
observer parameters choose R = Unit, Q1 = Q2 = 0 and the constant terminating
TwoPhase observer. These observer choices do not discharge arithmetic premises.
All unresolved implementation bindings will be labelled LEAD TO CONFIRM, with
the code-determined binding used for continued work.

Certificates will contain canonical integer limb lists, source hashes and
small algebraic witnesses (endpoint equalities; explicit sums; sparse row and
coefficient maps; polynomial coefficients if needed). Any rank obligation
encountered will use an explicit selected square submatrix and its inverse,
checked by one product with a correctness lemma, not a rank oracle. No current
plan item relies on a brute-force rank computation. The generator lives in
 gen/ as an independent crate with workspace dependencies by relative path;
it runs only as cargo --release on the build host. Heavy time will be labelled
compilation, generation, or one named arithmetic step before launch.

Order: commit this plan; author and compile small A/B cores; build exporter and
C checkers; check generator manifest; compile affected certificate chunks;
assemble the existence theorem and the specific-public-input statement; run
one axioms audit and one changed-module manifest replay. Compile budget is
120 host Lean invocations, with a mandatory 50-compile checkpoint listing the
number of real-instance hypotheses actually discharged and C/D status.
Every Lean invocation goes through turn.sh with MemoryHigh=5G, MemoryMax=6G,
MemorySwapMax=0. Rust uses a 4G cap and optimized release profile. Pause below
62 GiB free disk. Cached objects are read-only, in the clean lane's recorded
order after this lane's new objects. Source closure comes from this commit,
exactly once per selected module; sparse checkout expansion changes no source.

Deliver SATISFIER-RESULT.md, its infra mirror, MANIFEST-ADD-SAT-66.tsv, a short
job ledger, attempt residuals, committed sources and scripts. Run the supplied
closure checker against each headline source commit and record its three
summary lines. Record source hashes, exact targets, exits, wall time, peak RSS,
swap and axiom results. Do not put host identity, addresses or home paths into
committed or reported content. No runtime suite or frozen full regression is
authorized by this new proof-only scope. No keys are deleted or modified.

Source-closure refinement after the first three focused invocations: the
published tree does not contain docs/research/v8-r0-zk-20261009/z4 or c3,
although the selected cost-probe manifest requires those path dependencies.
The pinned production Rust files are therefore retained byte for byte under
 gen/vendor, with build-path mappings and hashes in RUST-VENDOR.tsv. The
exporter deployment maps them to the manifests' original paths, without
editing a selected crate. They come from c88da9f6fbd; git diff against that
revision reports no changes in the four consumed workspace crates. This is
source recovery for the exporter, not a change to a selected implementation.

The helper balance route is split further: SatCopyCore generalizes the
existing zero-pattern fold to an arbitrary common tagged tuple value on
both endpoints of each link. It retains symbolic inverses, so cancellation
includes pole operands. The exported tuple equality certificate must still
be connected to those model patterns; a runtime JSON equality flag is not
accepted as that connection.

Real-export inspection: 115 of the 136 producer/consumer tuples agree as
unweighted arrays. The 21 differing links are WithdrawalOnly and the 20
AppendCurrentRight links; their actual transfer/index-zero weights must be
zero. The checker obligation is therefore weight = 0 OR endpoint equality,
not unconditional equality. SatCopyCore's common-value lemma is a useful
pure core but needs a zero-weight extension before application to this
payment. This is not a counterexample to helper_balance_added. No requested
hypothesis has been shown false.

The r007 export uses the existing --proof mode at the retained seed [1;32].
Expected heavy time is in native proof generation (domain commitments and
semantic messages), then the named guard4 and CoreCheck/public-check
arithmetic steps. Dependencies are cached at the fixed hash-checked paths;
no debug executable or suite is involved. This is one fixture export, not
a runtime regression. It must finish before any further mutation of the
fixed generator build workspace.

Continuation round 1: Native.g now fixes the exported issued operands, native
circle-power chart, stored-child chart, native line nodes, S2 coefficient
order, first 56 indices, 28 nodes, selected-mask unit-lane weights and polynomial
statement shifts. Static export constants match the selected symbolic sources
in cert/STATIC-BINDING.json. The full semantic public data, including snapshot
fields omitted by public_bytes, is retained in cert/r009/semantic-public.json.
Its independent reserialization is exactly the retained 1520-byte input.
SatSemanticData is generated from that hash-checked JSON and fixes the actual
I3.terminal40 terminal. No source helper theorem is substituted by a zero
terminal or Boolean-decode shift. The fourteen exact A/B applications are
composed in real_payment_fourteen; all C obligations remain uncounted.

Degree route refinement: SatDegreeCore uses a proved auxiliary representation
of the model's arbitrary 56 coefficients to construct OracleEncoding42. This
representation is an algebraic proof device, not an assertion about native
Variant.coefficients. The native public order/first remain fixed. It avoids
an unnecessary native coefficient-return contract for the degree argument.
The compiled degree_algebraic still retains PlatformWord64, and its exact
all-challenge/all-material applications are not yet assembled. Its audit and
the actual emitted terminal data both include the opaque function constants
core.num.U16.count_ones and core.num.U16.trailing_zeros, in addition to the
three logical axioms. No degree premise is counted as discharged by this
conditional core; the fourteen-premise theorem uses only the three logical
axioms. Standard-library binding and the platform-free or platform-backed
pure degree route still need an explicit resolution in the new sources.

The lane-26 weight became fast only after the mask read-set congruence lemma
kept constructors symbolic and gave every higher-order argument explicitly.
SatMaskCore and SatNativeWeights permanently retain this replacement; no
concrete polynomial coefficient recurrence or field numeral is normalized.

Continuation round 2: seventeen exact premises are now discharged together.
The instance is Payment.call, constructed literally with I52, the actual pre,
terminal, public record, charts, model encoder and selected emitted guard
computations. The all-coin/all-issued and all-material degree premises now use
the new platform-free line representation and symbolic Boolean aggregation.
No PlatformWord64 is asserted. The generic index-transport shape lemma is a
permanent replacement for expensive conversion under natDegree/eval.

The helper certificate is now emitted by the optimized generator and checked
by SatTupleChecker with a correctness theorem: 115 active equal-limb links and
21 inactive differing links. Its connection to R0P pattern reads and helperR
is still C work in progress. The generator exports each merged-column read
and cell-plus-offset quotient. Balanced row data is an additional representation
of the same binary witness for bounded future lookup, not a silent replacement
for Payment.pre. No C premise is counted until its concrete readback and
all-challenge/all-material joins compile. valid and material_cube remain open.

The complete native guard definitions expose additional inherited opaque
standard-library constants. The audit enumerates them; no authored axiom or
sorry is accepted. These constants are not silently discharged source contracts.

Continuation allocation, 27 November after 096477eb521: NEW 80 compiles.
Priority is material_cube_added exclusively until decided, then valid.
Current pass spent 13 compiles exclusively on material-cube transports,
its exact std-law dependency and clearance exclusion. No new target premise
is counted. A real semantic-attachment ruling is pending; no standard-library
contract is silently supplied. VALID-JOIN.md records independent source
inspection without a validity compile. The 30-new-compile checkpoint is not
reached. The exact early residual is in CHECKPOINT-NEW-013.md.
