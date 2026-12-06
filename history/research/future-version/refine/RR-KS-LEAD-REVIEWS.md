# RR-KS lane: lead reviews (soundness lead, session zk-a9)

Parallel lane of redirect resistance opened 23 November 2026 on the owner's approval of parallel workers. Branch
aspis/rr-ks-20261123, created from aspis/rr-lean-20261116 at 9d648cbc926.

## Lead review of round 1 (Sonnet worker): FreshKS at the N-call trace length (23 November 2026)

Accepted. Checker exit 0; 2 of 2 clean in X20; "raised limits: none"; no co-author trailers; one failed attempt
(namespace opens) replaced, not cited.
Proved for every number of calls n and every interleaving, with only the existing AdvBudgetN read-count premise:
gen_run_view_N (view equality), prodN_length (the prover prodN is the erased game followed by the submitted input; its
length is bounded by round 203's block count), mean_freshKS_N: mean over injective tapes of the FreshKS score <=
ksEps(traceLenN n + Q_H), traceLenN n = n*786,507 (1,573,014 at n = 2, matching round 190). RR_end_N_ks: round 207's
RR_end_N_of_fresh with the FreshKS term replaced by ksEps(traceLenN n + Q_H); all other premises kept
(FreshChainBound, the fresh-salt inventory, the budgets). RR obligation 13: the FreshKS term for N calls is CLOSED at
model level; ksEps is the model knowledge-soundness endpoint, whose own attachment to the main chain is not part of
this lane.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 2 (Sonnet worker): the D4 campaign theorem, black-box form only (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
camp (AspisRRKS2Campaign): one adaptive adversary submits k proofs against one shared lazily sampled oracle, every
verifier pass in the log; win = some accepted run without an extracted witness; built on the single-pass per-proof
experiment (ksEps = AspisNumeric.rhs by rfl). campaign_le_sum_ksEps: win <= sum_{i<k} ksEps(Q_i), Q_i the prefix
prover's log; campaign_le_total: <= k(Q_tot + 1)/2^100 for Q_tot <= 2^150; campaign_one recovers (Q+1)/2^100.
This black-box composition charges the per-proof figure at the cumulative budget k times; sum_exceeds_target compiles
Q + k < k(Q+1) for k >= 2. So the contract's campaign claim, success at most (Q_tot + k)/2^100 (OWNER-DECISIONS-20261117
item 4, "still owed"), does NOT follow from it: by this route t/eps(t) >= 2^100 holds only for k = 1. This is a limit of
the composition, not an attack; the claim stays owed and is not to be stated as established anywhere.
Next: the white-box composition: reopen the per-proof proof so the collision and query-hit terms are charged once over
the single campaign log and only the per-verification terms per submission; the record's candidate shape
kappa(Q_tot + 1111) + Q_tot*capMax + k*(verifierCharge40 + 2^-126 + 2^-454) is not proved.
Status: target not yet established.

## Lead review of round 3 (Sonnet worker): white-box campaign theorem; the D4 reading REJECTED as a change of metric (23 November 2026)

Theorems accepted; the D4 derivation rejected. Checker exit 0; 4 of 4 clean in X20; "raised limits: none"; no
co-author trailers.
Accepted: the term split (rhs_split: shared kappa(Q+1111) + Q*capMax; per-verification verifierCharge40 + 2^-126 +
2^-454), camp_weight, camp_collision_mass, camp_hit_mass, and campaign_white_box / campaign_white_box_scan:
campaignWin <= kappa(N+1111) + N*capMax + k*(verifierCharge40 + 2^-126 + 2^-454), where N bounds the length of the
WHOLE campaign log, the adversary's reads AND the reads of all k verifier passes. Each shared event is bounded once on
the one log: this is the white-box composition that round 2 lacked.
REJECTED: campaign_additive / campaign_D4 as a statement of the contract. The contract (OWNER-DECISIONS-20261117 item
4) defines t as the ATTACKER's hash invocations plus one per submission. Taking t = N + k with N including the
verifier's reads redefines t (AGENTS.md section 2: no silent change of metric). In the attacker's count Q_tot, N can be
as large as Q_tot + k*V (V the verifier's reads per pass), and N*capMax then charges about V*capMax per submission;
with V of order 1111 and capMax <= 2^-105 that is of order 2^-95 per submission, above the contract's 2^-100 per
submission. The theorem is true; it does not establish the contract's campaign figure. The record's sentence that the
choice "over-counts" is wrong as a justification: it over-counts t, which flatters t/eps.
Next (round 4): charge the earlier verifier passes' reads as the single-pass proof does (through verifierCharge40, not
capMax each), so that the bound is stated in the attacker's own count:
win <= kappa(Q_tot + (k+1)*1111) + Q_tot*capMax + k*(verifierCharge40 + 2^-126 + 2^-454), and only then the D4
derivation with t = Q_tot + k. If the verifier reads of earlier passes cannot be charged that way (for example
because the adversary can choose inputs that make a verifier read fresh and decoded), compile why and state the
best proved form in the attacker's count.
Status: target not yet established. The campaign claim of the contract remains OWED.

## Lead review of round 4 (partial, Sonnet worker): the campaign bound in the attacker's own count; the verifier's tail reads (23 November 2026)

Accepted as a partial round. 6 compiles exit 0; checker exit 0; "raised limits: none"; no co-author trailers.
camp_weight_origin: weight <= advReads*capMax + n*(verifierCharge40 + 1111*capMax). The verifier's TAIL reads (the
Merkle leaf and node reads after the 40 rows) are not shown to be rejected by the decoder decFinal, so in a campaign
each is charged capMax in every later prefix; the single-pass proof never charges them.
campaign_attacker_count (and _scan): for every adversary with at most Q reads of its own,
  win <= kappa(Q + (k+1)*1111) + Q*capMax + k*(verifierCharge40 + 1111*capMax) + k*2^-126,
the per-submission term between 31/2^100 and 31.7/2^100. campaign_D4_attacker: win <= (Q + k)/2^100 when 32k + 1 <= Q
(t = Q + k exactly as the contract defines it); bound_exceeds_work: for k >= 1 and Q < 30k this bound exceeds
(Q + k)/2^100. So the contract's campaign figure is established at model level only for attackers making at least
about 32 hash queries per submitted proof. This is a property of the bound (the tail reads are over-charged), not an
attack; the contract's campaign claim remains OWED in general.
Next: a decoder lemma: decFinal rejects the addresses of the verifier's tail reads (Merkle leaf and node frames), or
the count of tail reads that can decode; then the per-submission term drops toward round 3's ~0.152/2^100.
Status: target not yet established.

## Lead review of round 5 (partial, Sonnet worker): leaf reads never charged; node reads possibly decodable (23 November 2026)

Accepted as a partial round. Ten compiles exit 0; checker exit 0; "raised limits: none"; no co-author trailers.
decFinal_leaf: the decoder rejects all 66 leaf reads of a verifier pass at every table (the parser's canonical-limb
scan forces byte 33 of a leaf frame below 128 before any Merkle read). node_class: a node read decodes only if byte 31
of its left child is 0 and byte 0 of its right child is in 161..199; neither shown empty nor inhabited; at most 909
node reads per pass. camp_weight_origin2 / campaign_attacker_count2: per-submission term between 25.8 and 25.9 units
of 2^-100. campaign_D4_attacker2: win <= (Q + k)/2^100 for 26k + 1 <= Q; bound5_exceeds_work for Q < 24k.
Lead's note, to be settled before anything else: the node read's input is left child || right child, and the
attacker chooses the Merkle path siblings in the proofs it submits. If the decodable node class is inhabited, a
submission lets the attacker have the verifier evaluate up to 909 chosen decodable inputs for one unit of t. Then this
is not merely loose accounting: either the decoded start's bad mass for such frames is much smaller than capMax (to be
proved), or the contract's unit (one step per submission) under-prices what a submission buys, which is an owner-level
question about the security contract (or a domain-separation question about the protocol). No claim either way yet.
Status: target not yet established. The contract's campaign claim remains OWED.

## Lead review of round 6 (Sonnet worker): a verifier node read CAN decode as a transcript frame (23 November 2026)

Accepted. Checker exit 0; "raised limits: none"; no co-author trailers.
node_class_inhabited (AspisRRKS6Witness.lean:324): an explicit table and children with c 0 31 = 0 and c 1 0 = 161 at
which decFinal(nodeInput c) decodes, as row 1 (semantic class), with a 31-byte message; decFinal_sub: the decoder
ignores message bytes for rows 1-31 except 26; a row-31 node only conditionally (node_decodes_of_row_frame).
Attacker choice: partial. In a real pass one child is the verifier's own running digest; with the digest on the right
the left child is a sibling the attacker supplies; with the digest on the left, the left must reproduce 31 bytes of a
table state. Bad mass of such a start: capMax at label 191 (row 31), at most capMax/8 otherwise (rowCap_le_eighth).
FINDING (lead): Merkle node inputs and transcript absorb frames are not domain-separated in the decoder's view: a
node read can be parsed as a transcript frame. In the accounting a submission may therefore buy up to 909 decoded
starts for one unit of t. The worker's argument (record, not compiled) puts the expected number near 909/256 because
the label byte is the running digest's first byte, which the attacker does not control; that would make the
per-submission charge about 3.6*capMax, roughly 0.1 units of 2^-100, inside the contract. Not proved; and it is not an
attack. Design note for the owner, not a request: a domain tag on node hashing would remove the question entirely, but
that changes the verifier and its pin; the proof route is the probabilistic charge.
Next (round 7): the probabilistic charge for node reads (the label byte is an oracle answer the attacker cannot set
before the read), then the campaign theorem and the D4 derivation for every Q >= 0, k >= 1, or the exact remaining
condition.
Status: target not yet established. The contract's campaign claim remains OWED.

## Lead review of round 7 (partial, Sonnet worker): expected node charge; cached digests can be re-paired (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers. One repeat check of an
unchanged source (rr-ks-R7Lab-x) is recorded and not cited: a lapse.
fresh_right_expect / fresh_left_expect: a node read consuming a FRESH uniform digest costs (23/1024)*capMax (digest on
the right) or capMax/256 (on the left) in expectation; labels 161-199 other than 191 dominate, about 20.4*capMax, 0.58
units of 2^-100 per pass, not the (909/256)*capMax of my brief. expW_cached: a read whose digest is CACHED (read before
by the attacker or an earlier pass) gets no averaging, and it cannot be charged to the attacker's queries because a
cached digest can be re-paired with a new sibling in every pass: about 66 reads per pass at capMax, about 1.87 units
(analytic). campaign_attacker_count3 takes PassExpected P as a premise (proved only at round 5's value);
campaign_D4_all: the contract's (Q + k)/2^100 holds for every Q and k >= 1 exactly when P <= 0.899 units per pass;
with the best route here (P about 2.6 to 2.7, arithmetic) it needs (P - 0.999)k + 0.1 <= 0.97Q, i.e. roughly Q >= 1.7k.
Lead's assessment: if P stays near 2.7 units after a careful charge, then under the accounting a submitted proof is
worth about 2.7 attacker queries, so an attacker that mostly submits proofs would be bounded near (Q + 2.7k)/2^100
rather than (Q + k)/2^100, roughly 1.4 bits short of the contract at worst. That would be an owner-level question
(the contract's unit for a submission, or domain-separating node hashing in the verifier). Not raised yet: round 8 first
charges cached reads with per-label caps (capMax only at label 191, at most capMax/8 otherwise) and counts how many
reads per pass can reuse a cached digest, to get the exact P.
Status: target not yet established. The contract's campaign claim remains OWED.

## Lead review of round 8 (partial, Sonnet worker): the per-pass charge cannot be brought under 0.899 in this accounting (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
verifyMerged_shape (runLevel_level, runLevels_chain): every node read in a merged slot consumes the answer of an
earlier read of the same slot (a leaf, or a node of the previous level), each answer at most once; the other child is a
proof sibling. Counts per pass: at most 66 leaf reads, 909 node reads, and 66 node reads that are fresh and consume only
cached digests (blocks_typeA_total, under the hypothesis NCall that fails only on an unbounded collision event).
P is not proved below round 7's pass_expected_pathwise. FINDING (hand arithmetic, not compiled): digests whose first
byte is 191 (right child) or last byte 0 (left child) are produced by earlier verifier passes as well as by the
attacker, so they cannot be charged to the attacker's queries; no table-independent P below about 2.56 units of 2^-100
holds in this accounting, and even with no such digests cached P is about 0.92, above the 0.899 that the contract's
campaign figure needs for every Q.
Lead's assessment: the obstruction is structural. The verifier's node input is 0x12 || left || right, and the
decoder accepts frames that begin with 0x12 followed by attacker-influenced bytes (rounds 5-6, 216), so node hashing
is not separated from transcript framing. Within the current verifier and contract the campaign claim can be proved
only above a query threshold (about Q >= 1.7k). Put to the owner with options (lead, 23 November).
Status: target not yet established. The contract's campaign claim remains OWED.

## Lead review of round 9 (Sonnet worker): the decoder's frame grammar; the node layout for the new pin (23 November 2026)

Accepted. Checker exit 0; "raised limits: none"; no co-author trailers.
decFinal_grammar: a decodable frame is either an init frame (first byte 85, length exactly 75 + P, P in {1427, 1455}
for parsed statements) or an absorb frame (length >= 34, byte 32 = 0, byte 33 (the label) in 161..199, bytes 0..31 the
free running state); squeeze, advance and every other shape are rejected at every table. Not proved: the 3751 upper
length and the lengths of rows 26 and 32-39 (not needed for the verdict, which rests on bytes 32/33).
nodeA_not_separated: the candidate 0x12 || T || l || r is NOT separated for any T (byte 32 is l[30], free; 66 is an
accepted length). Proved separated (NodeTagSeparated): nodeC t = 0x12 || l || t || r (byte 33 = t) for any t outside
161..199, and nodeB t = 0x12 || l[0..30] || t || l[31] || r for any t != 0. RECOMMENDED: nodeC with t = 0xFF (children
contiguous; one oracle call; a function of (l, r) only; 66 bytes, a length in none of the landing/privacy leads' lists
for the parsed P values; those lists were taken from the leads, not re-checked here).
Under NodeSep: pass_expected_sep (per-pass weight verifierCharge40, no node term), campaign_attacker_count5, and
campaign_D4_sep: the contract's campaign figure, success <= (Q_tot + k)/2^100 with t = Q_tot + k, for EVERY Q and every
k >= 1, per-submission term 0.152 against 1. Leaf layout: no change needed (decFinal_leaf rests on byte 33 of a leaf
frame being below 128, independent of the node layout).
This is a MODEL result about the redesigned node input: NodeSep is false of the pinned nodeInput
(nodeInput_not_separated), so it becomes a claim about the verifier only after the new pin replaces nodeInput and the
verifier is re-extracted and the substitution proved.
Status: target not yet established. The contract's campaign claim remains OWED until the new pin.

Correction to the round 9 review (privacy lead, 23 November): P in {1427, 1455} are the PRE-binding lengths of
public_bytes. At the source of record 881b95545d0 (pair_forest_semantic_terminal.rs 2181-2245, read by the privacy
lead, not run) the binding tail is appended: P = 1520 (transfer) and P = 1524 (withdrawal), both divisible by 4. Only
width_not_public_family (AspisRRKS9Layout.lean:99) has P in {1427, 1455} as a hypothesis; NodeTagSeparated and the
campaign theorems do not depend on P (they rest on byte 33). The width conclusion holds for every P with P % 4 = 0
(66 is not divisible by 4; 112 + P and 75 + P exceed 66 for every P); the next RR-KS round restates it in that form,
and the init-frame row of decFinal_grammar must be re-read against the post-binding lengths.

## Lead review of round 10 (partial, Codex Terra worker): the item-29 emission (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none";
no co-author trailers. Results are stated against extraction 6e52deafce8 of codex/node-tag-20261123, which is not yet
a pin of record.
Item 1, part (AspisRRKS10Emission.lean), statements read:
- emitted_node_tag and emitted_node_separator: the emitted constants are 18 and 255;
- binary_parent_parts: the emitted binary_parent equals d.digest hash (parts left right);
- parts_bytes: the four slices flatten to 0x12 || left || 0xFF || right.
REVIEW POINT: binary_parent hands the Digest32 interface d a slice of FOUR slices. That the concrete Digest32 instance
on the prover and verifier paths hashes their flattened concatenation in ONE oracle call is not shown. This is
zk-1a's "Digest32 is a generic interface" caveat. Until it is shown, together with the merged_level_loop body and the
verifier's node call sites, NodeTagSeparated for the emitted paths is not established.
Item 2, done (AspisRRKS10Width.lean): width_not_public_family for every P with P % 4 = 0, including 1520 and 1524. The
init-frame lengths are 1595 and 1599, against the 66-byte node input.
Item 3, not reached: no campaign figure for the emission.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 11 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRKS11Digest.lean:7): the emitted default digest_into delegates to digest with the same slices. The
concrete prover instance (prover.HostSha256) forwards to the external aspis_prover.host_hashv.
Lead pointer for the next round: host_hashv is the client SHA-256 row the owner approved on 15 November
(ASPIS-PIN-READINESS.md, client externals). RR-LEAN round 11 already states its reading as the named hypothesis
HostHashvReadsOracle: for all slices p, host_hashv p = ok (oracle (p.val.flatMap val)), i.e. ONE oracle call on the
flattened concatenation (RR-LEAN-ROUND11-HISTORY-STATEMENTS.md, host_leaf_ok). The prover side of item 1 is therefore
host_leaf_ok's pattern applied to binary_parent: no new row is needed. The verifier side must be identified
separately, since the on-chain verifier's Digest32 instance is not the client's. Name its external, and its adopted
row if there is one.
Not delivered: the node call sites, NodeTagSeparated for the emitted paths, and the campaign figure.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 12 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none"; no
co-author trailers.
Delivered:
- the concrete prover binary_parent reads the oracle once at 0x12 || l || 0xFF || r, under the named hypothesis
  HostHashvReadsOracle;
- a digest_into helper for the tagged node input.
The axiom output lists the external aspis_prover.host_hashv. That is accepted: it is the owner-approved client SHA-256
row of 15 November, and its reading is the named hypothesis, as in RR-LEAN round 11. It is a pinned external, not a
new axiom.
Verifier: identified the on-chain program's SolanaDigest, resting on rows RuntimeSha256Value and SdkTypeModels. The
landing lead confirms (24 November) that extraction 6e52deafce8 is the CLIENT union emission. Its verify_unobserved
and verify_hooked are the client library's native verifier, generic over Digest32. The deployed verifier (AspisX1,
using solana_sha256_hasher.hashv) changed with item 29 and needs re-extraction at c88da9f6fbd, which is queued by the
landing lead. Until that exists, NodeTagSeparated is claimed for no deployed-verifier call site.
Not delivered: the merged_level_loop call site and the campaign figure.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 13 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: client_host_digest_into_parts (AspisRRKS13ClientDigest.lean:10). Under HostHashvReadsOracle, the concrete
client host digest returns the oracle value at the concatenation of four slices. It is a local helper; the
merged-loop branch, the caller's tag and sibling lengths, and the client call sites are open.
FINDING, recorded by the lead as a VACUITY WARNING: campaign_D4_sep (round 9) takes NodeSep as a premise ABOUT THE
MODEL'S node input, which is the OLD 0x12 || l || r. For that input, round 9 itself showed separation fails. So as
stated, campaign_D4_sep rests on a premise that is false for its own model; it is vacuous until the model's node
address is the item-29 one. RR-LEAN round 223 found the same for NodeSepModel. The about 0.152 per submission figure
is therefore a figure for a model not yet built, not a theorem about any existing model.
Required: a model transport. Restate the KS campaign model with the node address as a parameter (RR-SALT round 9 did
this for the tree grammar: nodeAddrT), instantiate it at nodeC = 0x12 || l || 0xFF || r, prove NodeSep there from round
9's nodeC separation, and re-derive campaign_D4 on that model. Only then is there a campaign figure for the item-29
format.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 14 (partial, Codex Terra worker): the model transport, begun (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none"; no
co-author trailers.
Delivered:
- the node address is a parameter through the merged multiproof, the verifier decision and the shared-oracle
  campaign;
- the old-address instance equals the existing model;
- round 9's nodeC 0xFF separation is reused for the new address.
Not delivered: the verifier-weight and soundness proofs over the parameterised model, and so campaign_D4 at nodeC,
the campaign figures and the client call site. The vacuity warning of round 13 stands until campaign_D4 is re-derived
at nodeC.
Next: the parameterised verifier-weight and soundness proofs, then campaign_D4 at nodeC with figures.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 15 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Four X20 compiles, receipts recognised (4 of 4); checker exit 0, "raised limits: none"; no
co-author trailers.
Delivered, on the model parameterised by the node address and instantiated at nodeC = 0x12 || l || 0xFF || r:
- parameterised node reads have the required address shape;
- the verifier pass has decoder weight at most verifierCharge40 (about 0.15 units of 2^-100), with separation
  PROVED at nodeC, not assumed.
This is the core of the campaign figure for the item-29 format, now without the vacuous premise.
Not delivered: the transport of the single-pass soundness and campaign proofs, which still use the old decision, so
campaign_D4 at nodeC and its figures are still open. The round 13 qualifier stands until they exist.
Scope: model theorems at the node format of client extraction 6e52deafce8; not a refinement of the real program.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 16 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none"; no
co-author trailers.
Delivered:
- the campaign trace and the decoder-weight accounting, generalised to an arbitrary decision;
- with round 15's proved nodeC separation, the shared campaign's classifier-hit mass bounded in the attacker's own
  query count.
At nodeC, the verifier passes add no charge beyond verifierCharge40 each.
Not delivered: the parameterised single-pass extraction and collision proof, and so the verifier-read budget,
campaign_D4 at nodeC and its figures. The qualifier stands.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 17 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers. The worker reports one missed disk check before a merge commit; the check afterwards showed 134 GiB free.
Delivered (AspisRRKS17Collision.lean): the prefix read budget, and a shared collision-mass bound for an arbitrary
campaign decision.
Size note: the budget hypothesis covers the WHOLE campaign log, verifier reads included. That is acceptable for a
collision term, which is quadratic over 2^256. It must not migrate into t: the D4 figure is still compared with
(Q + k), where Q is the attacker's own hash work.
Not delivered: the single-pass extraction and the collision-event implication at nodeC, and so the verifier-read
budget, campaign_D4 at nodeC and its figures.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 18 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRKS18Collision.lean): for any decision, a collision in a selected single-pass prefix, or in that
prefix with its verifier segment repeated, implies the shared campaign collision event.
Not delivered: the connection from nodeC's single-pass extraction failure to that event, and so the verifier-read
budget, campaign_D4 at nodeC and its figures.
The next round is narrowed to that one connection and then campaign_D4.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 19 (partial, Codex Terra worker; narrowed brief) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRKS19Canon.lean): for any decision, canonicalising a submission preserves the single-pass log and the
decision, and preserves the extractor's same-view relation.
Not delivered: the nodeC extraction-failure link. The clean-check and word-alignment arguments still need transport to
the parameterised decision. campaign_D4 at nodeC is still open, and the qualifier stands.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 20 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRKS20Clean.lean):
- acceptance transfers to an arbitrary decision;
- acceptance under the parameterised node decision implies the transcript guard and the validity of the first 33
  canonical rows.
Acceptance is an event premise; the forgery event requires it.
Correction to my brief: I asked for a collision-only implication, "extraction failure implies collision". The old
single-pass theorem's conclusion is failure OR collision, where failure is its own charged event. The transport must
keep that form, not strengthen it. The next round ports the old single-pass theorem exactly as stated, with its own
event and mass, to the parameterised decision at nodeC.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 21 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: rows_eq (AspisRRKS21Rows.lean:21). On accepted runs, the recorded canonical rows are reconstructed under the
parameterised decision.
Not delivered: the clean checks, word alignment, the failure-or-collision transport, and so campaign_D4 at nodeC.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 22 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Three X20 compiles, receipts recognised (3 of 3); checker exit 0, "raised limits: none";
no co-author trailers.
Delivered: acceptance under the parameterised decision exposes the parsed input, the query vector, a successful merged
verification and the arithmetic checks, for any node.
Blocker identified: the existing Merkle authentication lemma is tied to the OLD node input. Its nodeC counterpart
(authentication paths with 0x12 || l || 0xFF || r nodes bind leaves to roots, outside Coll) is the next deliverable.
New input from the landing lead (24 November): the ON-CHAIN verifier is now re-extracted for item 29
(codex/node-tag-20261123 at caeba5ecb92, evidence/node-tag-20261123/ONCHAIN-EXTRACTION.md). Its only real changes are
the three merged_level declarations and BINARY_NODE_SEP, and its digest is SolanaDigest via
solana_sha256_hasher.hashv (row RuntimeSha256Value). The deployed verifier's call sites can now be stated against
that emission, named as the item-29 extraction, not a pin of record.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 23 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRKS23Auth.lean): nodeC authentication. Two recorded paths with the same slots and root bind their leaf
inputs and node-input traces, outside the existing collision event.
Not delivered:
- the clean-check transport (accepted parameterised merged multiproofs produce the recorded nodeC paths, connected to
  recovery);
- the on-chain call sites;
- the campaign figure.
Ordering for round 24: the on-chain call sites FIRST. They are independent of the campaign chain and are the first
statement about the deployed verifier's node inputs.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 24 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (2 of 2); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRKS24Digest.lean): the existing X20 SolanaDigest returns the oracle value for the four-part nodeC input
under the named RuntimeSha256Value reading.
Blocker: the compiled objects of the item-29 on-chain extraction caeba5ecb92 carry the same module name as the earlier
X20 verifier object and are not in the lane's search roots. The lead has asked the landing lead for their host path and
the LEAN_PATH order. Until then the changed merged_level call sites cannot be proved.
Next round: item 2 (the clean-check and recovery transport at nodeC) first; the on-chain call sites once the path
arrives.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 25 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised; checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: accepted_merged (AspisRRKS25Terminal.lean:18). An accepted parameterised terminal run successfully verifies
each of its three merged trees and keeps each tree's reads in the merged verifier log.
Not delivered: the construction of nodeC recorded paths, the link to the terminal log and recovery, word alignment,
the failure-or-collision transport and the campaign figure.
The on-chain objects path has arrived from the landing lead. Round 26 takes the on-chain call sites first, then the
nodeC path construction.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 26 (Codex Terra worker): no theorem, a packaging finding (soundness lead, session zk-a9, 24 November 2026)

Accepted as a finding round; no new theorem. Checker exit 0, "raised limits: none"; no co-author trailers.
FINDING: the item-29 on-chain extraction caeba5ecb92 uses external-module packaging that differs from X20's. A mixed
import compiles, but it does not give one coherent dependency closure with the X20 theorems. The worker correctly
refused to state the call-site theorem over a mixed closure. The lead has asked the landing lead for an
X20-packaged emission of the on-chain verifier and a closure check.
Next round: the nodeC path construction and recovery transport (item 2); the on-chain call sites once the
X20-packaged objects exist.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 27 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (6 of 6); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: an accepted nodeC run reaches the committed root in the parameterised level program, for each of its three
trees.
Not delivered: the construction of recorded nodeC authentication paths, their link to the terminal log and recovery,
word alignment, the failure-or-collision transport and the campaign figure. The on-chain call sites wait for the
X20-packaged emission, which the landing lead is running.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 28 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: accepted_nodeC_paths (AspisRRKS28Accepted.lean:30). For each queried position in each of the three trees of
an accepted terminal run, it constructs a round-23 nodeC path that reaches the committed root and whose inputs occur in
the merged verifier log.
Not delivered: the inclusion into the full terminal log, round 23's authentication applied to nodeC recovery, word
alignment, the failure-or-collision transport and the campaign figure.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 29 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (5 of 5); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered (AspisRRKS29Terminal.lean): the recorded paths of an accepted nodeC run have their leaf and node inputs in the
FULL terminal log.
Not delivered: the nodeC cut-recovery construction with round 23's authentication, word alignment, the
failure-or-collision transport and the campaign figure.
Pin update, 24 November (landing lead): item 29 is CARRIED OUT and devnet run 7b passed with the new immutable
verifier. The source of record is codex/node-tag-20261123 3f7ef8d44b9. The on-chain emission caeba5ecb92, X20-packaged
at 14bd4af052e (evidence/node-tag-20261123/X20PACK.md), is the PIN OF RECORD for RR-KS statements. The X20 closure check
passed with exactly the four permitted changes. Round 30 takes the on-chain call sites first.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 30 (partial, Codex Terra worker): on-chain call sites, first step (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (6 of 6); checker exit 0, "raised limits: none"; no co-author
trailers. Environment note: the new compile ran with the item-29 X20 package FIRST on LEAN_PATH (pin of record,
14bd4af052e), as instructed. The checker does not classify it as an X20-environment compile because the first entry
is the package. The record names the environment as "X20 with the item-29 on-chain verifier package". This is
expected, not a defect.
Delivered (AspisRRKS30Dispatch.lean:8), against the pin of record: the emitted on-chain node constants, and that
merged_level passes them to its loop.
Not delivered: the five digest call sites of the loop body, with their four input slices and sibling width, and their
oracle trace; then NodeTagSeparated for the deployed verifier; nodeC recovery and the campaign figure.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 31 (partial, Codex Terra worker): on-chain loop-body values (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (8 of 8), in the item-29 X20-packaged environment (pin of record);
checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: under the existing RuntimeSha256Value.digest contract, a value-level equality replacing all FIVE emitted
digest calls of the on-chain merged_level loop body with their oracle values, plus the four-slice flattening lemma.
Every node hash value on the deployed verifier path is now the oracle value at a four-slice input.
Not delivered:
- the 32-byte width of the sibling range at a successful call;
- the operational query trace (one read per call);
- the NodeTagSeparated attachment for the deployed verifier.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 32 (partial, Codex Terra worker): deployed-verifier node calls (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (5 of 5), against the item-29 X20-packaged on-chain emission (pin of
record); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered:
- a successful sibling range has exactly 32 bytes, with no platform-width assumption;
- each four-slice digest call has a one-read reification whose value agrees with the emitted call under
  RuntimeSha256Value;
- the decoder REJECTS that four-slice input when its left slice is 32 bytes.
Every individual node hash call in the deployed verifier is now a single oracle read at a non-decodable input.
Not delivered: the composition of the five-branch trace (the operational query trace of the loop), and so the
attachment of NodeTagSeparated to every deployed-verifier node input; then nodeC recovery and the campaign figure.
Process change: the next brief runs two consecutive passes (rounds 33 and 34) with one lead review.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 33 and 34 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (7 of 7), against the item-29 X20 package (pin of record); checker exit
0, "raised limits: none"; no co-author trailers.
Delivered:
- round 33: the three operand arrangements used by the five on-chain digest sites. Fixed arrays and successfully
  extracted siblings have width 32, and the decoder rejects each arrangement. The only execution hypothesis is
  successful sibling extraction, a branch condition;
- round 34: body_done, the finished branch of the emitted loop body.
Every node-hash input shape the deployed verifier can produce is now proved non-decodable.
Remaining for NodeTagSeparated on the deployed verifier: the operational trace of the five branches, i.e. that the
loop's oracle reads are exactly these inputs.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 35 and 36 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (13 of 13), against the item-29 X20 package; checker exit 0, "raised
limits: none"; no co-author trailers.
Delivered:
- round 35: the missing-sibling branch;
- round 36: five local results for the successful paired and sibling digest branches. Each connects the emitted body's
  value to a one-read reification under RuntimeSha256Value.digest, given branch-specific success conditions.
LEAD ROUTE for the trace: NodeTagSeparated needs only an INVARIANT, not the full operational semantics. State it as:
every oracle read the emitted merged_level performs is one of the three non-decodable operand arrangements of
round 33. Prove it by induction on the loop index. Each body step, success or failure, adds either no read or exactly
one read of those shapes: a failure before a digest adds none, and a failure after a digest adds that digest's read.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 37 and 38 (partial, Codex Terra workers, two-pass): the trace question (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (15 of 15); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 37: the out-of-bounds result after a paired digest's failed index lookup;
- round 38: two digest programs can return the same value with different oracle traces, so value equalities alone
  cannot give a trace invariant. Correct and useful.
LEAD ROUTE (refinement, not instrumentation). The emitted code calls a pure external, hashv, and has no oracle trace
of its own. Traces exist only in the MODEL's verifier, and NodeTagSeparated at nodeC is already proved there (rounds
14-15 and 27-29). So the missing link is a value-level REFINEMENT: the emitted on-chain merged_level equals the
parameterised model's merged-level function at nodeC, for every input, under the RuntimeSha256Value reading. Rounds
31-36 already give value equalities for every branch, so this is their composition by induction on the loop index,
with failure results matched (out-of-bounds equals the model's failure). The model's trace invariant then applies
through that refinement. Record it as a source-to-model refinement of merged_level, against the pin of record.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 39 and 40 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (17 of 17); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 39: a compiled COUNTEREXAMPLE to the unrestricted merged_level refinement I proposed ("for every input"). The
  emitted and model functions differ on unordered or ill-formed index inputs. Correction accepted: the refinement
  holds on the caller's domain, with ordered indices and array, count, cursor and model-list invariants established by
  the caller, the verifier's own preprocessing;
- round 40: terminal_auth (AspisRRKS40Terminal.lean:18). An accepted nodeC terminal opening agrees with a separately
  recorded path at the same slots and root, unless Coll.
Next:
- the refinement on the corrected domain, with the caller invariant proved from the emitted verifier's preprocessing;
- then NodeTagSeparated for the deployed verifier;
- in parallel, constructing the recorded comparison path from the cut, for recovery.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 41 and 42 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (2 of 2), in the item-29 X20 package; checker exit 0, "raised limits:
none"; no co-author trailers. The checker's "not X20-classified" note is the expected effect of the package being
first on LEAN_PATH, as in round 30.
Delivered:
- round 41: the verifier's count gate;
- round 42 (AspisRRKS42Gate.lean:8): every emitted verifier Done result, Done false included, passed
  well_formed_merged on the selected index slice.
Next: ordering derived from well_formed_merged, the caller invariants kept across levels, the refinement on the caller
domain, then NodeTagSeparated for the deployed verifier.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 43 and 44 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (6 of 6); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: gate-step helpers. A true continuing step of well_formed_merged starts from a true accumulator, advances its
cursor, and reads an index below the leaf bound.
Next, narrowed: ONE loop-wide invariant of the well_formed_merged gate, proved by induction on the cursor: the indices
read so far are strictly increasing and below the leaf bound. Then the caller invariants, the refinement and
NodeTagSeparated. The workers report not finishing the reading, so the next brief limits it to the RR-KS reviews from
round 30 on and the AspisRRKS3*.lean and AspisRRKS4*.lean files.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 45 and 46 (partial, Codex Terra workers, two-pass), with a reprioritisation (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (8 of 8); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: a successful emitted gate has a finite sequence of actual loop-body executions. Its first index is below the
leaf bound, and every recorded continuing step reads an ordered adjacent pair below the bound. Open: cursor coverage
and non-wrapping arithmetic, then the full gate invariant.
REPRIORITISATION (lead). RR-LEAN's many-submission bound now reduces to THIS lane's campaign theorem at nodeC (RR-LEAN
rounds 266-267 review: prodNK, then the RR-KS campaign mass). So from round 47 the order is:
- (1) campaign_D4 at nodeC on the MODEL, i.e. the nodeC cut recovery with round 40's terminal_auth, word alignment, the
  failure-or-collision transport (round 20 correction: keep the theorem's own form) and the campaign figure, this
  lane's original item;
- (2) the deployed-verifier refinement (rounds 30-46), continued afterwards.
The deployed-verifier work is not abandoned; it is the link from the model to the pinned code and resumes after (1).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 47 and 48 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (11 of 11); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: terminal model facts aligned (round 47), and nodeC accepted-row alignment: an accepted canonical nodeC model
run exposes parsed values, queries, successful merged and arithmetic checks, and aligned rows (round 48).
Next: the comparison path derived from the cut (for recovery), then the failure-or-collision transport and
campaign_D4 at nodeC. INTERFACE REQUIREMENT from RR-LEAN (rounds 268-269 review): state the campaign theorem with the
read split of round 224's ksEpsG. capMax goes only on the adversary's OWN reads, and the total reads (honest and
simulator reads included) enter only collision-type terms.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 49 and 50 (Codex Terra workers, two-pass): no theorem; the dependency gap is not real (soundness lead, session zk-a9, 24 November 2026)

Neither round produced a theorem. Checker exit 0, "raised limits: none", no co-author trailers.
CORRECTION to round 49. Its record says the round 28, 29 and 40 objects were missing. The lead checked the build host:
AspisRRKS28Accepted, AspisRRKS28Paths, AspisRRKS29Terminal, AspisRRKS40Terminal and AspisRRKS48Rows all have objects
in the lane overlay W/p0/rr-ks/objs-x20. Round 40 also needs the item-29 package output first on LEAN_PATH, exactly as
in its receipt. The next brief gives the exact LEAN_PATH for importing round 40.
Round 50's boundary is accepted: round 40 authenticates a SUPPLIED comparison path, and the existing cut recovery uses
the old node grammar. Next, ONE deliverable: build the comparison path from the cut at nodeC (port the old cut-recovery
construction to the nodeC grammar), then apply round 40.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 51 and 52 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (2 of 2); checker exit 0, "raised limits: none"; no co-author trailers.
Round 51's compile put the item-29 package first, as round 40 requires; the checker does not classify that order as
X20, which is expected.
Delivered:
- round 51: the nodeC comparison path built from indexed layers;
- round 52: AspisRRKS52Trace, with no hypotheses: that path's trace equals the recursively enumerated node inputs from
  an indexed cut.
The dependency gap of rounds 49-50 is closed; round 40 imports correctly.
Next: link the accepted run's actual commitment cut to the indexed layer (round 48's accepted_aligned gives the parsed
values and rows), show its node inputs are in the terminal log (round 29), then apply round 40's terminal_auth to
recover the committed values. After that, item 2.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 53 and 54 (partial, Codex Terra workers, two-pass): content accepted, landing HELD for raised limits (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (5 of 5); checker exit 0; no co-author trailers.
Delivered:
- round 53/54 terminal: accepted nodeC rows and terminal authentication share one parsed run;
- accepted_cut_auth: an indexed comparison cut either authenticates or yields a collision, given its starting
  digest, root and recorded inputs.
Not yet proved for the actual commitment cut: that link is the next deliverable.
Scope: model theorems at nodeC. The record cites client extraction 6e52deafce8, whose node format is the same 66-byte
0x12 || l || 0xFF || r layout as the on-chain pin of record. Round 40 ties the model to the on-chain emission
caeba5ecb92 / 14bd4af052e. Neither is a source refinement.
LANDING HELD. "raised limits: [('set_option maxHeartbeats 800000', 2)]": a FILE-WIDE heartbeat raise in
AspisRRKS54Cut.lean and AspisRRKS54Terminal.lean. The rule is declaration-scoped raises only, each with a reason. The
next round must replace each with "set_option maxHeartbeats N in" on the one declaration that needs it, with a comment
giving the reason (or remove it), recompile both files, and update the receipts.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 55 and 56 (partial, Codex Terra workers, two-pass): landing still HELD; the brief conflict was the lead's (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (7 of 7); checker exit 0; no co-author trailers.
Content accepted:
- round 55: recorded terminal paths aligned;
- round 56: AspisRRKS56Cut, accepted rows aligned with the conditional cut authentication on one parsed run.
  Hypotheses: acceptance and a first-read budget. It still takes the proposed cut's starting digest, root and
  recorded inputs as given.
LANDING STILL HELD. The two file-wide raises (AspisRRKS54Cut.lean:7, AspisRRKS54Terminal.lean:6) remain. The worker
correctly declined to edit existing files, because the brief also said new files only. That conflict is the lead's
error. The next brief explicitly PERMITS editing exactly those two files, for the heartbeat scoping only.
Snapshot note: the consolidation snapshot uses rr-ks ff09d362f52, which is before rounds 53-56.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 57 and 58 (partial, Codex Terra workers, two-pass): hold LIFTED; a route for the actual cut (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (8 of 8); checker exit 0; no co-author trailers. The raised-limits line is now "[('set_option
maxHeartbeats 800000 in', 2)]": two DECLARATION-SCOPED raises, at AspisRRKS54Cut.lean:21 and
AspisRRKS54Terminal.lean:20. The reason is in the comment above each: elaboration of a composed authentication
theorem. No concrete hash, tree or recurrence reduction is involved. Accepted; the landing hold of rounds 53-56 is
LIFTED.
Delivered: AspisRRKS58Terminal (line 19). An accepted nodeC model run has terminal-recorded authentication paths, and
each authenticates a recorded comparison path or yields a collision. Hypotheses: acceptance and a first-read budget.
LEAD ROUTE for the actual cut. The link to the actual cut has been open for six rounds. The old-grammar recovery,
BinRawByteCutRecovery.recover_at_first_commitment, is built over BinMerkleRecordedLog.nodes and BinMerkle32Path. Do
what round 14-15 did for the verifier weight:
- parameterise BinMerkleRecordedLog.nodes and BinMerkle32Path by the node-address function;
- prove the old-address instance equals the existing definitions;
- re-prove recover_at_first_commitment for an arbitrary node function, or for any node function whose decision is the
  parameterised one;
- instantiate at nodeC.
Read the old proof first and list where it uses the concrete node grammar; if a use is essential, report it.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 59 and 60 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (11 of 11); checker exit 0; raised limits are the two
declaration-scoped entries accepted in rounds 57-58, none new; no co-author trailers.
Delivered, following the lead route:
- round 59: node-address recovery groundwork. It located the one grammar-specific step of the old recovery: its
  chronological argument uses a child parser for the old node layout;
- round 60: the old child parser rejects nodeC inputs. Replacement nodeC child targets come with a collision mass of
  6 Q^2 / 2^256, plus child-before-node ordering outside that event.
Size: 6 Q^2 / 2^256 is a collision-type term, quadratic over 2^256, so total reads may enter it: about 2^-170 units of
2^-100 at Q = 2^40 + 10^9. It must not be charged at capMax.
Next: put the replacement event into the parameterised recovery, recover the actual cut at nodeC, compose it with
terminal_auth (round 40/58), then item 2.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 61 and 62 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (14 of 14); checker exit 0; raised limits are the two accepted
declaration-scoped entries, none new; no co-author trailers.
Delivered:
- round 61: nodeC children propagated into the commitment cut;
- round 62: recorded node tables parameterised by the address function. The generic table needs the address to be
  injective, which is discharged for nodeC.
The round 62 cut lemma takes four hypotheses: trace consistency, a first-read budget, and local read and value
relations. The budget is allowed. The other three are execution facts that must be DISCHARGED from the accepted run
when the recovery induction uses the lemma; they may not survive into the composed theorem.
Next: the generic recovery induction with the nodeC child event, giving the actual cut path; composition with
terminal_auth; then item 2.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 63 and 64 (Codex Terra workers, two-pass): one helper, then nothing; an exact template (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (15 of 15); checker exit 0; raised limits are the two accepted declaration-scoped entries, none
new; no co-author trailers.
Delivered: round 63, chain_in_cut_or_collision (AspisRRKS63Cut.lean:19). Round 64 produced no commit and no compile.
The recovery step has now stalled across several rounds, so the lead read the old route.
EXACT TEMPLATE: merged_member_recovery (AspisPairResidualMerkle.lean:41) and the per-query form in
AspisOneTxMergedSlot.lean:180-205. They discharge the old recovery's hypotheses as follows:
- consistency (forall q in tr, q.2 = H q.1): true of every oracle log by its eval shape, (b, H b);
- the budget firstReads tr <= Q: kept as a budget;
- no collision: the event;
- the path: from BinMultiproof.accepted_path on the accepted run;
- every trace read is in tr: unfold the leaf program's fullTrace and use the accepted path's sub-trace inclusion.
Round 62's "trace consistency and local read/value relations" are these same facts. The nodeC version is
merged_member_recovery with:
- round 28's accepted_nodeC_paths for the path;
- round 29's terminal-log inclusion for the reads;
- rounds 60-63's nodeC child event and chain lemma in place of BinRawByteCollisionTargets.pred.
Next, ONE deliverable: nodeC_member_recovery, a copy of merged_member_recovery's proof shape at nodeC. Then compose it
with terminal_auth.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 65 and 66 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (18 of 18); checker exit 0; raised limits are the two accepted
declaration-scoped entries, none new; no co-author trailers.
Delivered: AspisRRKS66Propagation (line 20). nodeC child-chain propagation into the accepted run's terminal log, with
log consistency and path-read inclusion DERIVED from evaluation; they are no longer hypotheses, as the template
required. Two hypotheses remain: a linked chain drawn from the accepted path, and its top input already in the cut.
LEAD ROUTE for the remaining one. The cut is the log prefix before the commitment frame, and the root is what that
frame commits. With round 60's child-before-node ordering outside the collision event, induct DOWN the chain from the
root: each child is read before its parent, so every chain input precedes the frame and lies in the cut. The chain
itself is the accepted path's node inputs (round 28 accepted_nodeC_paths). Then recover the committed values and
compose with terminal_auth.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 67 and 68 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (3 of 3); checker exit 0, "raised limits: none" (round 68's files add
none); no co-author trailers.
Delivered: AspisRRKS68Chain (line 41). The accepted path's reversed trace is a linked chain, and the propagation result
applies. One hypothesis remains: the chain's first input (the top node input, whose output is the root) lies in the
commitment cut.
LEAD ROUTE for that hypothesis. It is the prediction event, not ordering. The frame satisfies pred j frame = some root,
so the frame already contains root. Suppose the top node input were first read AFTER the frame. Then a fresh oracle
answer equals a value the earlier frame had already recorded. That is exactly a hit of the targeted-collision event,
AllAddressCollision.bad with the predicate set, which the old recovery excludes through hout. Its mass is
target-count / 2^256 per fresh read, a collision-type term.
So: top input in the cut, OR the targeted-hit event. Derive it from the oracle log's first-read structure (firstReads)
with the root as the target, then finish recovery and compose with terminal_auth.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 69 and 70 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (7 of 7); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (lead route of rounds 67-68): if a recorded frame predicts the path's root, then either every path input is
in the cut or the targeted-collision event occurs. Path reads and consistency are derived from the accepted run.
Remaining: the actual commitment frame's read and prediction properties.
LEAD POINTER, exact. The old chain discharges exactly these two facts in
docs/research/future-version/lean/AspisOneTxRun.lean:
- frame_read40 (line 194): the frame read is in the run's log, via frame_eq40 and chain_reads40;
- targets40 (used at line ~346 as rootTargets): the prediction pred (selectors k) (frames k) = some (committed root).
Both are statements about TRANSCRIPT frames, sampler rows below 40. Neither mentions the node grammar, so they should
carry to the nodeC-parameterised run with at most a change of decision argument.
Next: instantiate frame_read40 and targets40 for the nodeC run, or re-prove them over the parameterised decision if
they are stated for dV_aspis only; feed them to round 70's lemma; then recover the committed values and compose with
terminal_auth.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 71 and 72 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (11 of 11); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 71: the commitment frame's cut membership derived, using the frame facts of the rounds 69-70 pointer;
- round 72, AspisRRKS72CutAuth.lean:20: the accepted nodeC cut path composed with authentication of a supplied
  comparison path that is terminal-recorded and folds to the committed root. Hypotheses: acceptance and a first-read
  budget.
Naming: the round 54 file also has an accepted_cut_auth. They sit in different namespaces; cite them with their
round.
The remaining gap for item 1 is now one object: the comparison path built FROM THE ACTUAL CUT. Rounds 51-52 built a
nodeC path from an INDEXED cut and identified its trace (AspisRRKS52Trace). So the missing step is to show the actual
commitment cut is such an indexed cut, i.e. to index the actual cut's node reads by level and position (round 62's
parameterised tables). Then the path of rounds 51-52 is recorded and folds to the root, round 72 applies, and the
committed values are recovered.
This lane is the critical path for both redirect-resistance lanes; item 2 and the campaign figure follow.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 73 and 74 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (12 of 12); checker exit 0, "raised limits: none"; no co-author
trailers.
- Round 73 stopped at the reading boundary. The lead's "Read ONLY" list (AspisRRKS1*, 2*, 40*) left out the round 51-72
  files the deliverable builds on. That is the lead's error, the same one RR-LEAN hit in rounds 288-289. The next
  brief widens the list and adds a standing permission to read any Lean file the deliverable directly uses.
- Round 74: accepted nodeC paths have level-indexed reads in the terminal log, and their trace length equals the
  number of path slots. This is the indexing the rounds 71-72 review asked for, on the path side.
Next: index the actual commitment cut by the same levels (round 62's tables), identify rounds 51-52's indexed path
with it, apply round 72, and recover the committed values.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 75 and 76 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (15 of 15); checker exit 0, "raised limits: none"; no co-author
trailers. With the widened reading list, both passes produced theorems.
Delivered:
- round 75: the actual cut table's entries indexed;
- round 76: a nodeC cut-table lookup returns the recorded node's children, or the combined collision event occurs;
  applied at every level of an accepted path.
Next: build the indexed comparison path from those lookups (rounds 51-52's construction over the actual table), apply
round 72's accepted_cut_auth, and recover the committed values. After that, item 2.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 77 and 78 (Codex Terra workers, two-pass): item 1 DONE, cut recovery at nodeC (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (24 of 24); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered:
- round 77: selected openings recovered from the ACTUAL nodeC commitment cuts;
- round 78 (AspisRRKS78CutChecks.lean:26): for an accepted model run with a first-read budget, the cut-derived words
  satisfy the R33 checks, or one of two collision events occurs.
Item 1, the nodeC cut recovery that started at round 47, is complete as a model theorem, with a budget and collision
events only.
Next, item 2:
- parameterise the run-word builder (BinCompiledRunWordStability.wordsFromRun and its stability and probability
  transport) by the node address, and align it with round 78's words at nodeC;
- then the single-pass failure-or-collision theorem at nodeC, in its own form, with separate masses (round 20
  correction);
- then item 3, campaign_D4 at nodeC, with the read split (adversary reads at capMax, total reads in collision terms
  only).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 79 and 80 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (29 of 29); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 79: nodeC word recovery and the terminal checks, parameterised;
- round 80, words_law (AspisRRKS80Law.lean:16): compiler replay preserves the marginal law of the parameterised
  recovered words for every rational-valued observable.
That completes the word alignment and the probability transport of item 2.
Next: the joint extraction-failure transport, i.e. the single-pass failure-or-collision theorem at nodeC in its own
form, with SEPARATE failure and collision masses (round 20 correction). Then item 3, campaign_D4 at nodeC with the Q/Z
split, and the figure.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 81 and 82 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (31 of 31); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRKS82Joint (line 15). Compiler replay preserves the JOINT law of public input, recovered words and
acceptance, for every node function, decoder, decision, prover and observable.
Next:
- the extraction-failure event at nodeC as an observable of (public input, recovered words, acceptance);
- with round 82, the single-pass failure probability transported;
- the collision masses separately.
UPDATED INTERFACE for item 3, from RR-LEAN rounds 306-307, exact form:
  hit mass <= Z * capMax + k * verifierCharge40 + routeMass(honest reads) + collision(Q),
where Z counts only reads at the adversary's ASK positions. RR-LEAN's prover prodNK replays honest-call reads, and
those must NOT be charged at capMax. nodeC_hit_mass (RoundKS16) charges all advReads at capMax, so it must be
generalised, e.g. by a predicate classifying reads, with the non-ask reads charged to a route mass (round 224's
NodeInert / mu_ev pattern).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 83 and 84 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (34 of 34); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 83: node-parameterised extraction-failure transport;
- round 84, union_le_separate (AspisRRKS84Union.lean:24): the extraction-failure and event masses are SEPARATED, the
  failure mass is transported through replay, and the event stays on the original run. This is the round 20
  correction's form.
A collision-bound specialisation timed out during elaboration and was left out. Correct handling, per AGENTS.md: do NOT
retry it with a raised limit. Restate it through the generic camp_collision_mass (RoundKS17) with the nodeC node
function as an argument, with no unfolding of a concrete campaign.
Next:
- the nodeC extraction-failure bound itself, the clean extraction argument at nodeC;
- the separate collision bounds via RoundKS17;
- then item 3 with the ASK/honest read split.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 85 and 86 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (37 of 37); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 85: the separate campaign collision masses bounded, via the generic route as the rounds 83-84 review asked,
  with no raised limit;
- round 86: arbitrary recovered words rebuild canonical enriched transcript rows, applied to the nodeC terminal arm:
  an accepted canonical run gives the checks, or one of the two collision events.
Next:
- the clean no-hit extraction step on the enriched rows, which gives the extraction-failure bound;
- combined with the separate collision masses, that is the single-pass theorem at nodeC;
- then item 3: campaign_D4 in the ask/honest split form. RR-LEAN is paused waiting for exactly this.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 87 and 88 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (41 of 41); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- the clean nodeC extraction branch (round 87);
- its extraction-failure mass is at most 2^-126 (round 88), with a pointwise bound carrying SEPARATE indicators for the
  two collision events and the transcript hit.
2^-126 is 2^-26 units of 2^-100 per pass, a negligible constant per submission.
Next:
- cover the enriched transcript hit by the charged prefix, i.e. the hit is a decoder-first read already charged at
  verifierCharge40 or at the adversary's reads;
- average and transport, giving the single-pass theorem at nodeC;
- then item 3, campaign_D4 in the ask/honest split form. RR-LEAN is paused waiting for it.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 89 and 90 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised; checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: enriched_hit_has_read (AspisRRKS90HitRead.lean:16). An enriched transcript hit has a bad row whose first
address occurs in the charged prefix.
Next:
- connect that address's decoder and its following-chain result to the same bad event, so the hit is a charged
  decoder-first read;
- average and transport the separate failure and collision masses, giving the single-pass theorem at nodeC;
- then item 3.
Also committed: BUILD-SOUNDNESS-LANES.md, the ordered LEAN_PATH per environment actually used by this lane's
receipts, for the owner's fresh-clone rule (zk-1a's request).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 91 and 92 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (49 of 49); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: node-parameterised recovered words are stable across a consistent trace suffix, and agree between an
arbitrary terminal decision and the charged base.
Next: the decoder connection, i.e. show that the fixed decoder's reconstructed prefix and message use the
nodeC-recovered words. Then the bad-event implication, the separate-mass failure transport and the single-pass
theorem; then item 3.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 93 and 94 (Codex Terra workers, two-pass): a counterexample settles the decoder question (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (51 of 51); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: AspisRRKS94NodeTables.lean:10, a COUNTEREXAMPLE with no hypotheses. A singleton nodeC log gives an EMPTY
legacy node table, while nodeC recovery finds the recorded node. So the fixed decoder's word reconstruction, built on
the legacy table (BinMerkleRecordedLog.nodes with the old grammar), cannot be equal to the nodeC-recovered words.
LEAD ROUTE: this is the decoder-side counterpart of rounds 59-62. Parameterise the DECODER's node table by the node
function exactly as round 62 parameterised the recovery tables, with the old-address instance equal to the legacy
decoder. Then decoder words at nodeC = nodeC-recovered words, by construction plus round 92's stability. After that:
the bad-event implication, the separate-mass transport, the single-pass theorem, and item 3.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 95 and 96 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (5 of 5 since the last landing); checker exit 0, "raised limits:
none"; no co-author trailers.
Delivered: the decoder's table representative and the commitment cut have the same node and leaf entries, and their
lookups agree or expose two distinct cut entries with the same digest. The decoder side is now parameterised, as the
rounds 93-94 route asked.
Next:
- map the lookup collision witnesses into the existing collision events (round 60's child event, round 85's masses);
- lift the agreement through path and leaf recovery and to later decoder frames;
- then the charged-hit implication and the separate-mass single-pass theorem.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 97 and 98 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (12 of 12); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: successful node and leaf lookup and recovery persist into any containing recorded log, or the combined
collision event occurs. Lifted to the parameterised decoder table at a later containing cut.
Remaining at the call site: the actual decoder-frame cut CONTAINS the relevant commitment cuts. A cut is a log prefix,
and the decoder frame comes later, so this is prefix monotonicity: frame_read40 / targets40 order (rounds 69-71). Then
selected-word alignment, the charged-hit implication and the single-pass theorem.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 99 and 100 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (15 of 15); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: accepted_prediction_recovery (AspisRRKS100Prediction.lean:20). For an accepted nodeC model run, a
recorded frame that predicts a commitment root recovers the selected opening in its decoder table, unless an existing
collision event occurs.
Remaining: the actual decoder frame's root-prediction property. The decoder frame comes after the commitment frames
in the transcript; targets40 (AspisOneTxRun.lean:227) gives each commitment frame's prediction, and round 71 derived
it at nodeC. So the decoder frame inherits the prediction through the frame containing it. Then selected-word
alignment, the charged-hit implication and the single-pass theorem.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 101 and 102 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (17 of 17); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRKS102Frame.lean:19. Recovery at a recorded frame, or a targeted hit, a combined collision, or an
EARLY UNPREDICTED frame. The hypotheses are acceptance and the first-read budget.
Remaining: exclude the early-unpredicted case for the ACTUAL decoder frame. The transcript fixes the row order:
commitment frames at OraclePortReachedRootsC6.frameRow k, all rows below 40, with the decoder frames at later rows. So
the actual decoder frame comes after its predicting commitment frame by row index. Prove that order fact from
frame_eq40 / chain_reads40 (AspisOneTxRun.lean). Then selected-word alignment, the charged-hit implication and the
single-pass theorem.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 103 and 104 (partial, Codex Terra workers, two-pass); a correction to the lead's hint (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (19 of 19); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRKS104Rows.lean:19, round 103's recovery applied to actual transcript frames at rows below 33. It
keeps a prior-read alternative.
CORRECTION. The worker is right that row order alone does not give first-occurrence order: a frame's bytes may be read
earlier, by the adversary. The rounds 101-102 hint was too strong. The prior-read case has to be CLASSIFIED: either it
is in the targeted-hit or combined-collision event set already charged (round 70: a fresh answer equal to an
already-recorded target), or it is a real case that needs its own charge. Prove which. Also extend the frame-read
lemma from rows below 33 to rows below 40 (chain_reads40 covers rows below 40).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 105 and 106 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (22 of 22); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRKS106Actual.lean:19, the recovery-or-prior-read alternatives extended to the actual first frame of
every R33 row below 40.
Still open: classifying the prior-read case (charged event or real case), and identifying actual frames with the
decoder-view frames. The prior-read classification is the deciding question for this lane. The next brief names it
as the ONE deliverable.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 107 and 108 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (24 of 24); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: an actual R33 row's first frame equals its 40-row decoder-view frame, for rows below 40.
The prior-read case is still unclassified after two rounds. Next round: the classification ONLY. Either a compiled
accepted-run example where the frame's bytes are read first by the adversary, which is then a real case needing a
charge, or a proof that such a read makes the frame's committed root a targeted hit. If neither compiles, record
exactly which step fails.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 109 and 110 (Codex Terra workers, two-pass): classification still open; RR-KS PAUSED for lead analysis (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (26 of 26); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: an honest-run oracle fact with no hypotheses. The legacy and nodeC zero-child node addresses get different
answers, so no all-children oracle-equality transport can establish the nodeC fixture.
The prior-read classification (rounds 103-110) is still open after four rounds of direct requests.
LANE DECISION (lead): RR-KS is PAUSED. The lead will analyse the prior-read case before more worker rounds. The
question: in an accepted nodeC run, can a commitment frame's bytes be first read by the adversary before the verifier
reads that frame, and if so, is the committed root then a targeted hit? The lead writes the answer as a precise
lemma statement, or as an example, and resumes the lane with it.
State at the pause:
- nodeC cut recovery complete;
- word and law transport;
- separated masses;
- clean failure at most 2^-126;
- decoder tables parameterised;
- recovery at actual rows below 40 with the prior-read alternative.
RR-LEAN stays paused behind this lane.
Status: target not yet established. Redirect resistance of observed proofs: not established.
