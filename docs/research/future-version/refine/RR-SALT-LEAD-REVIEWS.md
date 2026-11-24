# RR-SALT lane: lead reviews (soundness lead, session zk-a9)

Parallel lane of redirect resistance opened 23 November 2026 on the owner's approval of parallel workers. Branch
aspis/rr-salt-20261123, created from aspis/rr-lean-20261116 at 9d648cbc926.

## Lead review of round 1 (Sonnet worker): fresh-salt inventory for N calls; the real per-attempt derivation (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
(1) RR obligation 14, model: fresh_salt_inventoryN proves FreshSaltInventory for the N-call run (every n, campaign and
decoder, given injective seeds); RR_end_N_of_fresh_inventory drops the inventory premise. No new charged term. CLOSED
at model level.
(2) The pinned production wallet (OWNER-DECISIONS item 24, 5ab5e512c1f) quoted in the record: seed draw
state_only_entropy.rs 390-398, salt hash 801-807, attempt loop prover.rs 959-966, publication RealR1_publication.rs
37-46. Matches round 196's reading, with three facts round 196 did not have: the seed is drawn with the field-mask
entropy and conditioned non-zero (uniform on 2^256 - 1 values); at most 8 attempts per call; three salt families
(tags 0x71, 0xf1, 0x72) derived from one seed.
(3) RR obligation 15, transport: NOT proved. realInput_inj / le32_inj (the real 138-byte input is injective in its six
fields) and attempts_seed_collision / choose_eight (seed collision C(8n,2)/2^256 over at most 8 attempts per call)
compiled. Counterexample compiled (deriveN_same_seed, addressN_not_injective_shared): the model's address ignores the
call index, so mapping each attempt/family to its own model call repeats seeds outside the model's injectivity
premise; the naive embedding fails. This is a modelling gap, not an attack.
Expected effect (record, not proved): the seed-guess terms multiply by up to 8 (attempts), the label-address terms by
up to 3 (families), the non-zero seed adds a factor 1 + O(A/2^256), and the seed collision becomes C(8n,2)/2^256. All
remain of order Q*n/2^250 or smaller; no bit figure is derived here. Next: a fixture with attempt and family
coordinates in the address, and the oracle-relabelling transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 2 (partial, Sonnet worker): the real-shaped salt fixture (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
Proved (AspisRRSalt2Fixture): the fixture with coordinates (call, attempt < 8, family 0x71/0xf1/0x72, index) whose
address is the real 138-byte input (saltFrame_eq_realInput); realAddr_injective (given distinct attempt seeds) and
realAddr_family_injective (the three families of one seed have distinct addresses); nz_attempt_seeds_not_injective:
seed-collision mass <= 4n(8n - 1)/(2^256 - 1) with seeds uniform on non-zero values. touch_real_imp_seed_guess: every
real address ends in its attempt's seed, so touching any family's address guesses the seed (nz_seed_guess: at most
1/(2^256 - 1) per query; multiplier at most 8 per call, no family factor).
Conditional, to be discharged: adaptive_seed_guess assumes the adversary's view does not depend on the guessed seed;
for the real run this is the seed-independence argument of rounds 193-195 (viewN, seed_fresh_given_view), which must
be re-proved for the real run, not assumed.
Not yet: the real run (three families, the non-zero rejection, up to 8 attempts) as a model program; the remaining
events (Outside, NodeHit, salt collision, LFe, ALe, FreshKS) for it; the oracle relabelling; the shared-seed
dependence across families versus the model's independent seeds.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 3 (partial, Sonnet worker): the real run genR; seed independence proved (23 November 2026)

Accepted as a partial round, with one modelling correction required. Checker exit 0; 4 of 4 clean in X20; "raised
limits: none"; no co-author trailers.
Proved: genR, the real run as a model program (genN's campaign and game; up to 8 attempts per call; the three salt
families read at the real 138-byte addresses; stop at the first accepted attempt), with the sampler's closed form,
provider/law/budget/classification, per-call tape coordinates, sampler reads between n*786,433 and n*6,291,457, and
accIdx_coherent (the code's recomputed accepted attempt is where the sampler stopped). view_prefix and view_inv_real:
the view before call m0 is invariant under all of call m0's seeds, which DISCHARGES adaptive_seed_guess's premise.
real_touch_arm: for a fixed oracle, an adversary-origin entry before call m0 hits a real address of call m0 with mass
at most 8K/(2^256 - 1), K a count budget; no family factor.
CORRECTION REQUIRED: in genR a call whose eight attempts are all rejected continues with attempt 7. The pinned prover
(crates/aspis-r1-cost-probe/src/prover.rs at 5ab5e512c1f, retry_attempt: "if k>=ATTEMPT_CAP { return
Err(Error::AttemptsExhausted); }") returns an error and publishes no proof. The model must publish nothing for an
exhausted call (the attempts' oracle reads still happen). This changes which salts are ever consumed; round 4 fixes it
before anything else, and states whether any round 3 theorem changes.
Scope noted: only family 0 has a consumer in the model's published code; real_touch_arm is for a fixed complete oracle
(the lazy-oracle interchange not redone); only the adversary-origin arm is covered.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 4 (partial, Sonnet worker): exhausted calls publish nothing; the families' consumers; the naive relabelling refuted (23 November 2026)

Accepted as a partial round. Seven modules clean in X20; checker exit 0; "raised limits: none"; no co-author trailers.
(1) genR2 (AspisRRSalt4Code): an exhausted call publishes none (exhausted_iff) while its attempts' oracle reads stay,
matching the pinned prover's AttemptsExhausted; the provider/law/budget/classification premises, callCodeR2_congr,
genR2_ask_first, sampler_count_R2, the view results and real_touch_arm2 re-proved; sampler, coherence and seed results
unchanged.
(2) All three families are published, 22 positions each: C1 and C2 salts derived at prover.rs 321 and 411-422 and
appended at leaf u (594-595); the folded family (0x72) derived at 456 and appended at leaf u/4 (598). Modelled at
address level (AspisRRSalt4Consumers); the value-level trees of families 1 and 2 and the tree queries of rejected
attempts are not modelled yet.
(3) lazy_touch_arm2: the touch arm on the lazy oracle, 8K/(2^256 - 1), no family factor. census_gap: the relabelling
of genR2 to genN is FALSE as worded (genN has n*262,145 sampler entries, genR2 at least n*786,433). Accepted; the
route is to state the main chain's results on genR2 itself.
Next: classify every component of RR_end_N_comp (RR-LEAN round 214) as generic in the campaign and its census (then
instantiate it for genR2 with the real counts) or genN-specific (then list it); do the instantiations.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 5 (partial, Sonnet worker): what of the main chain transfers to the real run (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers. Pin of record now
881b95545d0 (OWNER-DECISIONS item 26 addendum); the four quoted files are byte-identical to 5ab5e512c1f (git diff
--stat empty), so all quotes stand.
Table (RR-SALT-ROUND5-TABLE.tsv): of the 480 in-scope theorems RR_end_N_comp rests on, 192 are generic in the program
and census, 64 generic in the program but carrying census numerals, 224 specific to genN (the terminal-arm material of
rounds 196-211, the RR-KS 1 FreshKS and RR-SALT 1 inventory pieces). Generic: the END partition shell, the lazy-oracle
family bound, the collision targets, round 214's compression bookkeeping.
Counterexample compiled (samplerReads_not_constant'): Round170.RR_end_collision_partition requires the sampler count
to EQUAL one number Q_S for every oracle; for genR2 it ranges from 786,433 to 6,291,457 depending on how many attempts
are rejected. The corrected premise is "<= Q_S"; about 55 modules (rounds 75-170) carry the equality.
Lead's assessment: porting 224 genN-specific theorems one by one is not a sensible plan. The shared dependency is the
block decomposition of the run. Round 6 does the two generic upgrades first: the partition with "<= Q_S", and a
block decomposition for genR2 (as round 193's canonBlocks for genN); then the lead decides whether the terminal-arm
chain is re-proved for genR2 or made generic in a campaign interface that both runs satisfy.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 6 (partial, Sonnet worker): the inequality partition; genR2 blocks; the CampaignShape interface (23 November 2026)

Accepted as a partial round. Seven modules clean in X20; checker exit 0; "raised limits: none"; no co-author trailers.
(1) RR_end_collision_partition_le: round 170's partition with the census premise "samplerReads H T <= Q_S"; equality
was used only pointwise as an upper bound, so none of the 55 equality-carrying modules needs porting.
(2) genR2's block decomposition (canonG, GoodG, canonG_facts, genR2_blocks, call_shapeR2, entry_classification, viewB
with viewB_congr / viewB_update).
(3) CampaignShape (locality, public output, sampler-length bound, the structural END premises, per-call addresses);
shapeN (genN, inventory included) and shapeR2 satisfy it; shape_end_le is the END theorem for ANY shape. Of the 224
genN-specific theorems, 58 become generic with the compiled shape, 157 with salt, call-record and sampler-log fields
added, 183 with the address layout (counted by statement and direct use, not re-proved).
Open: ShapeInventory(shapeR2): every honest save identified with a leaf whose salt is the table answer at the accepted
attempt's address. Lead's direction: extend CampaignShape with the salt, call-record, sampler-log and address-layout
fields so the main chain can be stated once over it (157-183 of 224 generic), rather than re-proving genN material
on genR2.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 7 (partial, Sonnet worker): the real run's inventory; two chain links over the shape (23 November 2026)

Accepted as a partial round. Checker exit 0; "raised limits: none"; no co-author trailers.
shapeR2_inventory (canonG_call_hist, saved_exactR2): every honest save of the real run is a leaf whose salt is the
table answer at the accepted attempt's address; exhausted calls and rejected attempts save nothing. CampaignShape2
(address layout, seed, salt rule, call record, sampler log; no probability in any field); shapeN2 and shapeR2'
satisfy it. shape2_seed_collision: C(nSeed, 2)/|Car|, i.e. C(n,2)/2^256 for the model and 4n(8n - 1)/(2^256 - 1) for
the real run (no family factor: the families share the attempt's seed). shape2_touch: nAtt*K/|Car| for a fixed oracle,
i.e. 8K/(2^256 - 1) for the real run.
Not restated: TouchLab (needs the family-1 and family-2 trees and their hidden-label addresses, not yet modelled).
Next: the remaining families' trees in the shape, a generic saved_exact, then the END average for the real run.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 8 (partial, Sonnet worker): the families' trees; counting halves of TouchLab and NodeHit over the shape (23 November 2026)

Accepted as a partial round. Five modules clean in X20; checker exit 0; "raised limits: none"; no co-author trailers.
The pinned prover's leaf grammar (0x10 || tag || payload || salt) and node grammar (0x12 || l || r) modelled as the
perfect height-18 tree with the C1, C2 and folded payloads (lines quoted at 881b95545d0); family 0 with zero payload
equals Round163Core.indexedLog; realTree and genR2_tree_family0. CampaignShape3 (nFam, deriveF, pay), shapeN3 and shapeR3
(8 attempts, 3 families). shape2_saved_exact / shape2_inventory generic. Counting halves: TouchLab (suffix_guess,
hid_guess3: multiplier 6,291,456 for the real run, 262,144 for the model) and NodeHit (node_guess3: 6,291,432 vs
262,143); LFe's guess half inside TouchLab's.
Remaining before the real-run END: the staged oracle over a shape (Kst3, touch_to_ref), the lazy chain and chain_law
over a shape, a genR3 querying all three trees, ALe and the birthday terms, RR_end_N_of_fresh, terminal / outside /
FreshKS with the real census.
Note: on 23 November the owner decided to domain-separate Merkle node hashing in the prover and verifier (new tag,
new pin). The node grammar 0x12 || l || r will change; keep the tag a parameter of the tree model from now on.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 9 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Checker exit 0, "raised limits: none", no co-author trailers.
Delivered: the tree grammar with the node tag as a parameter (nodeAddrT, famLogT, CampaignShape3T; at 0x12 equal to
round 8's functions; the honest program still builds with 0x12); the staged oracle Kst3 and touch_to_ref over any
shape with ShapeOK (no Hilbert choice); the probability half of TouchLab: genN_touch_mass3 at most
Q/2^256 + 262,144 Q/2^256, genR2_touch_mass3 at most 8Q/(2^256 - 1) + 6,291,456 Q/2^256 (Q the view-length budget
before call m).
Size against the contract: about Q * 2^-233 per call, so n Q 2^-233 in all. Q here counts the whole view, honest reads
included, at about 2^-233 each, far below 2^-100 per unit of attacker work for every realistic n. Not a
capMax-style charge.
Statement read in full: the event bounded is Injective sigma AND Injective vf AND TouchLab3. The non-injective
complements are therefore NOT in this term and must appear in the charging table. Seed collisions are already there as
C(n,2)/2^256. The vf (staged value field) collision term must be added explicitly.
Scope: genR2_touch_mass3 assumes WOK, a payload table that does not depend on the oracle. The real prover's
challenge-dependent words fail WOK, so this theorem does not yet apply to the real run (the record says so). The lazy
chain that removes WOK is the next obligation.
Not delivered: the probability half of NodeHit (only the counting term genR2_node_guess, 6,291,432 |qs|/2^256), genR3
and the lazy chain.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 10 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Checker exit 0, "raised limits: none", no co-author trailers.
Item 1 delivered. touch_mass3_free (AspisRRSalt10Collide.lean:49) bounds TouchLab3 with no injectivity conjunct in the
event, for every ShapeOK shape, by:
- round 9's touch term,
- C(nSeed,2)/|Car| (seed collisions),
- C(NF,2)/2^256 (vf collisions, vf_not_inj).
The complement of round 9's event is now charged. genN_touch_free and genR2_touch_free give the instances;
genR2_touch_free still carries WOK. Size: at n = 1000 and Q = 2^40, every entry is far below 1 unit of 2^-100
(record table). No term charges honest reads at capMax.
Item 2: a compiled counterexample, nodeHit_const_mass. Under a constant background oracle, NodeHit3T has mass 1, so no
bound for a fixed background oracle exists. This confirms round 9's note: the probability half must average over the
oracle's answers at node addresses, through the lazy chain. Accepted as the corrected form.
Not delivered:
- genR3 (every attempt and all three families at value level);
- its stage decomposition (the analogue of genN_chain);
- chain_law instantiated for it;
- PartialTree with a parametric tag;
- the removal of WOK.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 11 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Three X20 compiles exit 0 (about 4.8 GiB peak, swap 0); checker exit 0, "raised limits:
none"; no co-author trailers; axioms propext, Classical.choice, Quot.sound.
Delivered:
- The tree laws and the lazy-chain equality with the node tag as a parameter (AspisRRSalt11TreeT; at 0x12 they are
  the earlier ones).
- genR3: up to 8 attempts, each with the three family trees and the challenge read. The payload words, challenge
  address and reply are arbitrary functions of the call's own chain. This removes WOK for genR3, as round 9's review
  required.
- lazy_callCodeR3 and R3_call_split: the per-call stage chain.
- R3_call_node_after (AspisRRSalt11Node.lean:415). For every history, tape, cache log and tag, the mass that some tree
  stage of one call is non-fresh is at most nodeTotal(|vl0| + Qp) plus the residual OthK.
Statement read in full. OthK is defined concretely: the first non-fresh stage whose cause is not a node address
already in the cache. It is the remainder that is NOT bounded yet, so R3_call_node_after is a reduction, not a bound
on NodeHit.
Size: nodeTotal(q) = ((24(q+1) + 524,288 * 276) * 262,143)/2^256. Honest prefix reads cost about 2^-233 each, so at
n = 1000 and Q = 2^40 the total is about 7.6e-26 units of 2^-100.
Not delivered:
- the campaign-level chain for genR3 (the number of stages depends on the stopping attempt, so round 201's
  fixed-length chain does not transfer);
- the bound on OthK: its leaf-cache part (TouchLab restated over genR3) and its in-tree alias part;
- genR2_touch_free over genR3 without WOK.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 12 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Four X20 compiles exit 0 (about 4.8 GiB, swap 0); checker exit 0, "raised limits: none"; no
co-author trailers; axioms within propext, Classical.choice, Quot.sound.
Delivered:
- The in-tree alias is closed at the cell level. alias_stage_mass bounds it by PalT/2^256, about 2^-219, under
  StructOK (leaf addresses injective and disjoint from node addresses).
- StructOK is not a premise of the call bound. Its failure is carried as an event and charged, as
  R3_call_nodehit_salt does.
- OthK_le splits OthK into a leaf-in-cache chain and a structure chain. R3_call_nodehit / _after bound one call's
  NodeHit by nodeTotal + LeafC + StructC + 24 PalT/2^256, with no OthK residual.
- R3_call_nodehit_salt (node tag not 0x10) restates LeafC and StructC as events of the call's salts:
  - a stage salt equals the 32-byte suffix of a key already in the cache;
  - a stage's salts are not pairwise distinct.
- Corrected form accepted: leafC_one shows the residual is at least 1 for a fixed history and a cache holding a leaf
  address of the call's first tree. The mass must therefore be averaged over the seeds and the derivation answers. The
  record says that "non-fresh with certainty" is not compiled.
Not bounded yet: the mass of the two salt events over the experiment. That needs the staged-oracle bridge for genR3:
the sampler's salt law against the lazy cache. Until it is done, one call's NodeHit has no closed bound. The
tabulated terms are node and alias only.
Not delivered: the campaign chain for genR3 and the sum over n calls; genR2_touch_free over genR3.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 13 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Six X20 compiles exit 0 (about 4.8 GiB, swap 0); checker exit 0, "raised limits: none"; no
co-author trailers; axioms within propext, Classical.choice, Quot.sound.
Statement read in full: R3_call_nodehit_mean (AspisRRSalt13Call.lean:154). For a fixed background history h0 and cache
log vl with |vl| <= q, the mean over one call's derivation answers omega of the call's NodeHit is at most
nodeTotal q + Bk q 24 + 24 C(2^18,2)/2^256 + 24 PalT/2^256. Its structural hypotheses are DerivInj (charged to the
existing seed-collision event via derivInj_of_seeds) and a node tag other than 0x10 (true for 0x12 and for the item-29
format). The stopping attempt is handled by padding to 24 stages. The brief's "(cache size)(stage salts)/|carrier|"
became Bk because the cache grows inside a call. Corrected form accepted.
Size: Bk q 24 is about 24 q 2^-238 plus about 2^-215. Every term is far below 1 unit of 2^-100 per call, and nothing
is charged at capMax.
Not delivered, the bridge to the real experiment:
(a) invariance of the chain under the values of the cache log, which holds the call's own sampler reads (argued in
    the record, not compiled);
(b) independence of the view before the call from the call's derivation answers, for genR3 (analogue of
    touch_to_ref / seed_independent_view);
(c) the campaign chain and the sum over n calls, as a theorem.
Until (a) and (b) are compiled, R3_call_nodehit_mean is a statement about a fixed background, not about genR3.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 14 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Four X20 compiles exit 0 (about 4.8 GiB, swap 0); checker exit 0, "raised limits: none";
no co-author trailers; axioms propext, Classical.choice, Quot.sound.
Item 1 delivered:
- ChainL_suf and ChainL_vals: the leaf-cache chain depends on the cache log only through the set of 32-byte key
  suffixes;
- ChainL_sub: the monotone form, needed because the call's own sampler keys depend on the stopping attempt.
Item 2, part. R3_call_nodehit_mean_sub (AspisRRSalt14Call.lean:44), statement read in full: round 13's bound holds for
any omega-dependent cache log vlf omega whose key suffixes lie in ONE omega-independent list kfull, with |vlf omega|
<= q and |kfull| <= q.
Supplying kfull is the obligation the next round must meet. It must be the key list of the view before call m, plus
the call's possible sampler addresses, and it must not depend on omega. That is exactly the view-independence step for
genR3, which is not done. Until then the bound is not about the genR3 experiment.
Not delivered: the view independence for genR3, the campaign sum, and the combined TouchLab + NodeHit theorem.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 15 (partial, Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted as a partial round. Ten X20 compiles exit 0 (swap 0); checker exit 0, "raised limits: none"; no co-author
trailers; axioms propext, Classical.choice, Quot.sound.
Delivered:
- genR3_log_split, cacheLog_sufSub and viewR3_ov: the cache before call m's tree stages is the view plus the sampler
  log, with key suffixes in kfullR3, which is independent of omega. Overriding the oracle at call m's derivation
  addresses leaves the view unchanged on the event NoTouch, which is charged separately and is not a restriction on
  the adversary.
- R3_experiment_call_nodehit: one call's NodeHit on genR3 for a fixed H elsewhere.
- campaign_nodehit_mean (AspisRRSalt15Camp.lean:190), statement read: for one fixed tape and oracle H, the mean over
  all calls' derivation answers of the NodeHit sum restricted to NoTouch is at most sum_m nhCall(Qv m + 6,291,457).
  The premises hg (global injectivity of the derivation addresses, from distinct seeds: derivAll_inj_of_seeds) and
  budget are satisfiable (Sat.lean).
- Corrections accepted: the cache size is Qv + 6,291,457 (the sampler segment), not Qv + 8. Round 14's touch column
  used the view budget.
Size: totals between 1.96e-33 and 2.29e-25 units of 2^-100 at the four points; honest reads are charged only at their
own cache entry.
Still open:
(a) the mean over the lazy oracle outside the derivation addresses (the statements hold for every fixed H);
(b) TouchLab for genR3 itself: the table's touch terms are round 10's WOK-carrying genR2 terms, only the
    adversary-origin seed-touch arm is instantiated, and the earlier-calls arm and the canonG = canonS bridge are not
    proved;
(c) the per-call view growth of 18,874,353 is an arithmetic count, not a length theorem;
(d) totalBound adds terms from two experiments and is not one theorem.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 16 (Sonnet worker) (soundness lead, session zk-a9, 23 November 2026)

Accepted. Eight X20 compiles exit 0 (swap 0, about 4.8 GiB); checker exit 0, "raised limits: none"; no co-author
trailers; axioms within propext, Classical.choice, Quot.sound.
Delivered:
- viewR3_length_budget and cacheLogR3_length_budget: the view before call m has at most Q + 18,874,353 m entries,
  derived from callCodeR3 rather than counted by hand.
- touch_bg_mean: the mass that the view before call m contains a derivation address of call m is at most
  8 Qv/(2^256 - 1). Every view entry, adversary or honest, is charged at its own seed-guess probability, never at
  capMax. No WOK.
- combined_touch_nodehit (AspisRRSalt16Comb.lean:151), statement read in full: for every fixed oracle H outside the
  derivation addresses, the mean over seeds and pre-sampled derivation answers of TouchLab + NodeHit + seed collision
  over all n calls of genR3 is at most C(8n,2)/(2^256 - 1) + sum 8 Qv/(2^256 - 1) + sum nhCall(Qv m + 6,291,457). Its
  premises are the node tag not 0x10 and view-length budgets only. sat_combined shows they are satisfiable.
Size: at most 1.53e-25 units of 2^-100 at n = 1000, Q = 2^40.
Open: identifying the uniform mean over the whole oracle with the fixed-H mixture (combined_mixture covers finite
families; the product-measure step is not compiled). Then comes the attachment of this genR3 term to RR-LEAN's
endpoint in place of the genN fixture's terms (obligation 15), and the re-attachment to the item-29 node format after
the new pin.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 17 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Three X20 compiles exit 0; checker exit 0, "raised limits: none"; no co-author trailers;
axioms within propext, Classical.choice, Quot.sound.
Delivered:
- finite_oracle_product: the product decomposition over a finite address set;
- combined_finite_background: round 16's bound averaged over any finite family of background oracles;
- genR3_event_presampling: exact pre-sampling of the derivation addresses on genR3's lazy END experiment, for
  distinct seeds;
- genR3_terminal_inclusion: the pointwise terminal-preimage inclusion on the genR3 trace, with the corresponding genN
  endpoint terms identified.
Open:
- the equality between the installed-table score and round 16's TotR3, so no whole-oracle TotR3 bound yet;
- the quantitative terminal arm and RR_end_R3;
- the endpoint size table (only round 16's seed, touch and NodeHit figures exist).
Next: the score-level transport from the installed lazy table to ovAll, then the genR3 endpoint ingredients.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 18 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

NOT YET CREDITED. The round commits three modules (AspisRRSalt18Average, Charge and Score) but no
RR-SALT-ROUND18-RECEIPTS.json. The landing check lists all three under "committed lean with a clean exit-0 compile
entry: 0 of 3" and "no X20-environment compile". Its exit is 0 because the lane's receipt lines are informational, but
under AGENTS.md (formal workflow, rule 6) a result with no compile receipt is not evidence.
The record reports:
- the completed installed table equals ovAll for distinct seeds;
- its pointwise charge equals TotR3, the seed-collision branch included;
- the bound for any finite family of background oracles.
These are accepted as stated candidates only.
Next round, first: commit the receipts of the round 18 compiles from the host receipt files in the standard short
form. Recompile only a module whose receipt is missing on the host. Not landed until then.
Open after that: the lazy-score transport to the whole-oracle average, the terminal arm, RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 19 (Codex Terra worker), and round 18 now credited (soundness lead, session zk-a9, 24 November 2026)

Round 18 is now CREDITED. Its three host receipts are committed (49b320ee260) with no recompilation, and the checker
recognises 3 of 3 clean X20 compile entries. Round 18's statements are accepted as its record states them:
- the completed installed table equals ovAll for distinct seeds;
- its pointwise charge equals TotR3, the seed-collision branch included;
- the bound for any finite family of background oracles.
Round 19 compiled no new theorem. It identified the gap precisely: the pre-sampling law
(genR3_event_presampling) applies to scores that are functions of the END observation, but round 18's charge includes
a separate lazy stage computation, and nothing yet shows it is such a function. Checker exit 0, "raised limits: none",
no co-author trailers.
Next: prove that the round 18 charge is a function of the END observation (or restate it as one), then the whole-oracle
average, the terminal arm, RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 20 (Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted. Four X20 compiles, receipts recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author
trailers; axioms within propext, Classical.choice, Quot.sound.
Delivered:
- charge_agrees_on_end_log and observedCharge_run: round 18's charge is a function of the END observation, which
  closes round 19's gap.
- whole_oracle_average (AspisRRSalt20Whole.lean:24), statement read in full: the mean over seeds of the lazy-oracle
  mean of the observed charge of genR3, the WHOLE oracle lazily sampled, is at most C(8n,2)/(2^256 - 1) +
  sum 8 Qv/(2^256 - 1) + sum nhCall(Qv m + 6,291,457). Its premises are the node tag not 0x10 and view-length budgets
  only. Seed collisions are handled inside, so injectivity is not a premise.
This is the first TouchLab + NodeHit + seed bound for the real-run shape genR3 over the uniform oracle. It is still a
model theorem: at most about 1.5e-25 units of 2^-100 at n = 1000, Q = 2^40.
- terminal_mass_window, partial: the genR3 terminal-arm mass is at most the hidden-label window event on the same END
  observation.
Open:
- the numerical terminal bound (adaptive hidden-label transport and the genR3 census);
- RR_end_R3;
- the size table.
The node tag stays a parameter. The item-29 emission (extraction 6e52deafce8) is being attached by RR-KS round 10.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 21 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: call_code_attempt_census (AspisRRSalt21Census.lean:15). One genR3 call's honest code reads are at most
three tree traversals plus one challenge read per actual attempt. It has no propositional hypotheses.
Not delivered: the numerical terminal bound and RR_end_R3. The missing pieces are the adaptive stopped-cache transport
and the hidden-label inventory for genR3, i.e. the genR3 analogues of round 133's stopped_compression_kernel and
window_budget, and of round 160's FreshSaltInventory and salt_log_law.
Next: those two, named explicitly.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 22 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRSalt22Presampling.lean:20): exact END-event pre-sampling with lookup of the installed coordinates,
combined with the attempt-sensitive census. It assumes injective attempt seeds, the event charged as C(8n,2)/(2^256 - 1)
in whole_oracle_average, so the charge exists. The record must say which term it is.
Not delivered:
- the attachment of saved leaves and hidden labels to the installed coordinates (the inventory proper);
- the stopped-cache transport;
- the numerical terminal bound;
- RR_end_R3.
Next: the same three, the inventory first.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 23 (partial, Codex Terra worker): a provenance finding (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none"; no
co-author trailers.
FINDING (compiled): genR3's value-level call chain returns an EMPTY private event list, and an invocation with an empty
event list cannot satisfy LeafRead.
Consequence, recorded by the lead as a VACUITY WARNING. genR3 carries no leaf or hidden-label provenance, unlike genN,
whose saved leaves are HonestSave events (round 193's saved_exactN, Round173.callLeaf). Any terminal-arm statement on
genR3 that goes through LeafRead or saved leaves would therefore be trivially small, because the model never records
the events the terminal argument charges, not because an attacker is unlikely to succeed. No such statement may be
cited as a bound on the real run. Round 20's terminal_mass_window needs re-reading in this light: if its window event
is defined through those events, it holds vacuously for genR3.
Required next: give genR3's tree stages the same save events as genN, i.e. honest saves of leaves with their salts,
as Round67.HonestSave, with a joint real-shaped satisfier on every branch (all 8 attempts, the stopping attempt,
pre-touched addresses). Then redo terminal_mass_window and the inventory on that model.
Not delivered: the stopped-cache transport, the terminal bound and RR_end_R3.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 24 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: a theorem that both missing-label arms, the terminal arm included, are ABSENT whenever every invocation in
the observation has an empty private event list. Together with round 23's call-level result, this confirms the
vacuity warning in substance: genR3's terminal-arm event never occurs, because the model records no saves, so any
genR3 terminal bound is vacuous. The campaign-wide link, all invocations of a genR3 run, did not compile (elaboration
heartbeats). The lead does not need it to act. Every genR3 terminal statement (round 20's terminal_mass_window,
round 22's pre-sampling as applied to the terminal arm) is treated as vacuous until genR3S exists.
Next: genR3S, the save events, directly. Do not spend another round on the vacuity proof.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 25 (partial, Codex Terra worker): genR3S (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Three X20 compiles, receipts recognised (3 of 3); checker exit 0, "raised limits: none";
no co-author trailers.
Delivered:
- genR3S, genR3 with stage leaf commits;
- its erased query program, oracle log and public output are proved equal to genR3's, so the events are
  observation-only;
- the stage-level identification of each committed leaf's address.
Not delivered:
- saved_exactR3, which hit a kernel deep-recursion error; the next round factors the inventory proof away from the
  concrete tree, as the worker proposes;
- replay consistency, and the equality of recovered labels to oracle answers;
- the terminal-arm satisfier and bound.
The vacuity warning stands for genR3, and for genR3S until the satisfier exists.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 26 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none";
no co-author trailers.
Delivered: the abstract stage-list inventory, applied to round 25's stage save constructor. It is the factored form the
lead asked for.
Not delivered:
- the bridge from a genR3S execution to the stage list, so saved_exactR3 is still open;
- replay consistency and recovered-label equality (one attempt hit deep recursion and is not claimed);
- the terminal satisfier.
The vacuity warning stands.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 27 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: collect_events (AspisRRSalt27Chain.lean:25). An abstract oracle-stage execution returns exactly the saves
of its evaluated stages, with no hypotheses and axioms {propext}.
Not delivered: the bridge to genR3S's chainS. A direct concrete proof hit Lean's memory limit; under AGENTS.md
resource rule 5, it is not rerun unchanged.
LEAD ROUTE: do not prove chainS equal to the abstract execution by unfolding. Instead DEFINE the call's stage chain
as the abstract execution over its stage list (genR3S' := the abstract execution, instantiated), and prove the round
25 observation equivalence (same erased program, log and output as genR3) at that level, one stage lemma plus
induction on the list. saved_exactR3 then follows from collect_events directly.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 28 (partial, Codex Terra worker; lead route) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Six X20 compiles, receipts recognised (6 of 6); checker exit 0, "raised limits: none"; no
co-author trailers.
The lead route worked. genR3S' is defined through the abstract stage execution, and its erased program, oracle log and
public output are proved equal to genR3's. Event accumulation is exact, and the saved-leaf addresses of each call chain
are identified.
Partial item 2: the pointwise terminal-preimage inclusion into the hidden-label query event on genR3S'. It is an
inclusion, not a probability bound.
Not delivered:
- the lift of the call-chain inventory through the campaign visits, i.e. saved_exactR3;
- replay and label consistency;
- the joint satisfier, the terminal bound and RR_end_R3.
The vacuity warning stands until the satisfier exists.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 29 (Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted. Three X20 compiles, receipts recognised (3 of 3); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- saved_exactR3 on genR3S': every campaign save belongs to an evaluated stage of a call in the campaign, with its
  leaf, family and address identified. It is factored through a generic campaign ownership lemma. This is the genR3
  analogue of round 193's saved_exactN, which the vacuity fix needed.
- Each evaluated stage's captured tree log agrees with the oracle.
Open:
- address coverage, recovered-label equality and full replay consistency;
- the joint real-shaped satisfier of the terminal-arm event on genR3S'. Until it exists, the vacuity warning stands
  for terminal statements;
- the terminal bound, RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 30 (Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted. Four X20 compiles, receipts recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered on genR3S':
- symbolic tree-leaf coverage, and coverage for every evaluated stage;
- every campaign-saved label equals the oracle answer at its address;
- the complete instrumented observation, private events included, replays from its log.
The inventory items of the vacuity fix are done.
Open: the joint real-shaped terminal-arm satisfier, so the vacuity warning stands; the terminal bound, RR_end_R3 and
the size table.
Next: ONLY the satisfier. Exhibit one tape, oracle and adversary of genR3S' for which the terminal-arm event's premises
hold (a submitted forgery whose start is a saved honest leaf), on each branch: all 8 attempts, the stopping attempt,
pre-touched addresses. If it is impossible, compile why.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 31 (Codex Terra worker): the satisfier is impossible on genR3S' (soundness lead, session zk-a9, 24 November 2026)

Accepted. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author trailers.
FINDING (compiled, AspisRRSalt31NoMarker.lean:33): every campaign invocation of genR3S' lacks the treeBuilt marker that
the terminal event requires. So both missing-label arms are EMPTY for every tape, oracle, campaign and decoder, on all
branches. genR3S' records leaf saves but not the tree-built marker, so the vacuity persists. No terminal bound on
genR3S' may be stated or cited.
Next: genR3M, genR3S' with the treeBuilt marker emitted wherever genN emits it, at the end of each honest tree build.
Prove observation equivalence and replay as before, then the joint satisfier on every branch.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 32 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Two X20 compiles, receipts recognised (2 of 2); checker exit 0, "raised limits: none";
no co-author trailers.
FINDING (AspisRRSalt32NodeGap.lean): the stage saves of genR3S' contain no internal-node events, and appending a
treeBuilt marker does not create any. A faithful root reference needs the node events and their indices. Rounds 23,
31 and 32 have each found one more missing event class in the hand-built instrumentation (saves, the marker, nodes).
LEAD ROUTE: stop adding events one class at a time. Build each tree stage of genR3 on genN's own instrumented tree
build (Round77.buildProgram and its Instrumented events), which already emits saves, node events and the treeBuilt
marker in query order. Instantiate it at the stage's family tag and salt, and prove observation equivalence with
genR3's value-level stage (same erased program and log).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 33 (partial, Codex Terra worker): correction of the lead's route (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (3 of 3); checker exit 0, "raised limits: none"; no co-author trailers.
Correction of my round 32 route, accepted:
- Round77.buildProgram is the later chain program, not the tree builder. I misnamed it.
- genN's indexed tree is fixed at node tag 0x12 and completion marker C1. A compiled counterexample shows that for any
  other node tag its one-level program has a different oracle log, so direct substitution is wrong.
The corrected route: generalise genN's indexed tree and its events (saves, nodes, marker) to a stage family, a node tag
and a marker parameter, prove that at (0x12, C1) it is genN's tree, and build genR3I on the generalised tree.
Not delivered: genR3I, the satisfier and the terminal bound.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 34 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (5 of 5); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered:
- the parameterised indexed tree specialises to the existing tree at tag 0x12 with family and marker C1;
- traversal at arbitrary leaf addresses equals the tagged perfect-tree program.
FINDING: the existing structured event types are genN-specific. The node event erases to the fixed node address, so it
cannot represent a node query with another tag, and the indexed leaf fixes its payload and family tag. The terminal
consumer reads these types, so generalising the tree alone is not enough. The event representation and its transport
to the terminal consumer must be generalised too.
Next: generalised leaf and node events (tag and family parameters, with an erasure to the tagged address), their
transport to the existing terminal consumer at the defaults, then genR3I with stage-by-stage replay equivalence.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 35 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (7 of 7); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- generalised tree events keeping arbitrary leaf data, family, node tag and marker, whose default projection keeps the
  existing event's read list;
- a recursive lemma: read-list and output equality with the stage program at any height.
The one explicit premise, the structural projection in default_reads, is structural; it is not about the adversary.
Not delivered: child-index validity, the marker-bearing indexed run, the transport of the full consumer predicate,
genR3I and campaign replay. The vacuity warning stands.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 36 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. One X20 compile, receipt recognised; checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered (AspisRRSalt36Tree.lean): the generalised event-list length, child-index bounds, subtree-root positions and
marker placement. The marker-bearing list keeps the stage's reads and output.
Not delivered: full child-reference validity, the default consumer transport, genR3I, campaign replay and the
satisfier. The vacuity warning stands.
Pin note: item 29 was carried out on 24 November (devnet run 7b passed). The source of record is 3f7ef8d44b9, and the
RR-SALT quoted files are unchanged from 881b95545d0.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 37 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (2 of 2); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: child_roots (AspisRRSalt37Children.lean:14). Both child positions in every generated subtree resolve to
their root events.
Not delivered: lifting these lookups to the full consumer validity predicate, the default consumer transport, genR3I,
campaign replay and the satisfier. The vacuity warning stands.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 38 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (3 of 3); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: consumer leaf validity requires matching instance, root and position metadata. A compiled example shows a
generalised height-zero tree whose leaf at position 1 cannot be valid at position 0. As the worker says, this does not
show that genR3's real leaves fail. The generic route needs the structural metadata and received-answer conditions
proved for those leaves.
Lead note: this lane has now spent rounds 31 to 38 on instrumentation plumbing. The next round must state, in its
record, the remaining list of obligations up to the terminal satisfier, each in one line, so that progress can be
measured against it.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 39 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered (AspisRRSalt39StageLeaf.lean): leaves built with the actual genR3 stage address, metadata and complete-oracle
label, with single-stage read and output replay at any tree height.
The record lists the ten remaining obligations up to RR_end_R3:
1. received answers for the actual stage leaves;
2. the indexed consumer build, with child validity;
3. the marker, consumer validity and coverage;
4. genR3I;
5. replay equivalence;
6. inventory and attachments;
7. the joint satisfier;
8. terminal_mass_window;
9. RR_end_R3;
10. the size table.
Progress is now measured against this list, one or two items per round. The vacuity warning stands until item 7.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 40 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (2 of 2); checker exit 0, "raised limits: none"; no co-author trailers.
Progress on the ten-item list:
- item 1, part: stage_received_of_agreement. A stage leaf receives its recorded label, including at repeated
  addresses, when the starting cache and the structured reads agree with the complete oracle. The agreement for the
  indexed campaign is open.
- item 2, part: stageBuild, a candidate indexed consumer build, with its root event index and value proved. Lookups and
  recursive child validity are open.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of round 41 (partial, Codex Terra worker) (soundness lead, session zk-a9, 24 November 2026)

Accepted as a partial round. Compiles recognised (4 of 4); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered:
- every generated stage-tree read records the complete-oracle answer, repeated addresses included (item 1, part);
- validity of the height-zero candidate in a single-leaf fixture with empty history (item 2, part).
Open: campaign cache agreement and received answers; recursive lookups and child validity.
Process change: to save lead review usage, the next brief runs TWO consecutive worker passes on the ten-item list,
with one lead review after both. Each pass commits its own record (rounds 42 and 43).
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 42 and 43 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (7 of 7); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered, item 1 parts:
- round 42: replaying an actual stage's reads preserves an agreeing cache and appends exactly those reads, repeats and
  cache hits included;
- round 43: campaign visit caches agree with the complete oracle, for arbitrary sampler and call code, genR3S'
  included; and received-label equality at a visit, given that the run's structured reads agree with the oracle.
Open: the connection between the generalised stage reads and the indexed consumer run, which is where item 1 still
stops; items 2 (recursive) to 10.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 44 and 45 (partial, Codex Terra workers, two-pass), with a redirection (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (11 of 11); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 44: projected stage reads;
- round 45: every generated tree event projects to the existing consumer AT NODE TAG 0x12, keeping its reads, plus a
  compiled counterexample: a non-default tag fails projectability at height one.
REDIRECTION (lead). Since item 29 was carried out on 24 November (pin of record 3f7ef8d44b9), the real node input is
0x12 || l || 0xFF || r. The tag byte is still 0x12, but the ADDRESS FORMAT changed. The RR-SALT tree grammar
(nodeAddrT, round 9) and the existing consumer both use the OLD address tag || l || r, so a model "at tag 0x12" is
not the pinned format. Generalising the consumer to arbitrary tags is the wrong axis. The right parameter is the node
ADDRESS FUNCTION, as RR-KS round 14 did for the KS campaign (node address parameterised, instantiated at nodeC). From
round 46:
(i) parameterise the tree grammar and the consumer's node events by the node-address function, proving the old
    address gives the existing objects;
(ii) instantiate at nodeC = 0x12 || l || 0xFF || r;
(iii) continue the ten-item list on that instance.
Obligation 15 (the real-run END) must target the pinned format.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 46 and 47 (partial, Codex Terra workers, two-pass; redirected) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (14 of 14); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered on the redirected route:
- round 46: address-parameterised stage reads;
- round 47: the indexed tree candidate takes a node-address function, specialises to the existing candidate at the old
  address, and has its event-index and root equations proved. The root equation assumes recorded leaf labels equal
  their oracle answers, which round 43 supplies for visits.
Open: the consumer's cached execution and validity predicates still use the old node-event erasure, so they must be
parameterised the same way. Then nodeC, and the ten-item list on it.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 48 and 49 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (19 of 19); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 48: structured consumer replay parameterised by the node address;
- round 49: on nodeC, cached stage replay, the stage marker's position, marker-bearing stage replay, and height-zero
  validity of the indexed candidate.
Ten-item list status: items 1, 2, 3 and 5 are partial; items 4 and 6 to 10 are open. Next: recursive indexed validity at
nodeC, then the downstream consumer and terminal predicates at nodeC, then the concrete campaign.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 50 and 51 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (24 of 24); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered on nodeC:
- round 50: stage lookups and consistency;
- round 51: the root-event receipt, and indexed validity through height ONE, given that the starting cache agrees with
  the oracle.
Lead instruction: do not proceed height by height. Prove indexed validity by INDUCTION ON HEIGHT, at all heights, with
the height-one case as the step pattern. Then the downstream consumer predicates on nodeC.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 52 and 53 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (5 of 5); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered on nodeC:
- round 52: the subtree root lookup;
- round 53: stage_valid, the indexed stage candidate is valid at EVERY height by induction; and stage_marker_valid, the
  valid root comes before the completion marker.
Both are conditional on the starting cache agreeing with the complete oracle, which round 43 gives for campaign visits.
Ten-item list: items 2 and 3 are substantially advanced (the stage level is done). Next: consumer coverage and the
downstream terminal predicates on nodeC, then item 4, the concrete indexed campaign genR3I at nodeC.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 54 and 55 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (8 of 8); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered:
- round 54: indexed receipts;
- round 55: the whole-tree consumer parameterised by the node-address function, specialising to the existing predicate
  at the old address, and a nodeC stage marker witness, given cache agreement and that the advertised root is the
  computed stage root.
Next: reverse event-to-build coverage and the complete nodeC consumer (item 3), then item 4, genR3I at nodeC.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 56 and 57 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (13 of 13); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered on nodeC:
- round 56: universal stage-marker coverage;
- round 57: leaf coverage (stage_commit_in_build: an observed commit event lies in the completed stage build).
Open in item 3: reverse internal-node coverage and assembly of the complete consumer. Items 4 and 6 to 10 are open.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 58 and 59 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (17 of 17); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: internal-node coverage (round 58) and the complete nodeC whole-tree consumer for one completed stage
(round 59). Hypotheses: the starting cache agrees, and the advertised root is the computed one. Neither restricts what
the adversary submits or queries.
Item 3 is complete at stage level. Next is item 4: genR3I at nodeC, then discharging the two stage hypotheses at
campaign visits (cache agreement from round 43; root equality from the campaign's own install). Then the terminal
predicates.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 60 and 61 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (7 of 7 in the branch comparison after the merge); checker exit 0,
"raised limits: none"; no co-author trailers.
Delivered:
- round 60: at nodeC, the tree program's result equals the stage grammar's computed root, and a stage built at a
  campaign visit satisfies the stage consumer with that root. This discharges the root-equality hypothesis of round 59
  for constructed stages.
- round 61: the campaign parameterised by node address, equal to the existing campaign at the old address, with cache
  agreement at its visits.
Both of round 59's hypotheses are now discharged at visits of the uninstrumented campaign.
Next, item 4: genR3I at nodeC must INSTALL the indexed stage events and the marker as it runs, and replay the
uninstrumented campaign's execution (same submissions, same answers). Then the terminal predicates and item 7.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 62 and 63 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (10 of 10); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 62: an online indexed nodeC stage;
- round 63: online_observation, with no propositional hypotheses. The indexed ONLINE tree makes the same oracle-read
  sequence and returns the same root as the uninstrumented tree, and its leaf templates need not predict oracle
  answers. This is the right shape for an instrumented campaign: events are written as the run goes, not predicted.
Next: attach the computed root to the online events after execution, and build genR3I from online stages, with
campaign replay (same submissions and answers) following from online_observation stage by stage.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 64 and 65 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (13 of 13); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered, with no propositional hypotheses:
- the computed tree root attached after execution (round 64);
- instrumented_replay: a call chain accumulates indexed stage events while keeping its ordered oracle reads and
  original call result;
- installedCall_replay: installing those events keeps the reads and the public call record, and the plain height-18
  chain is the address-parameterised campaign chain (round 65).
Everything genR3I needs is now in place. Next, ONE deliverable: define genR3I as the address-parameterised campaign with
each call replaced by its installed call, and prove the campaign-wide replay by induction over submissions, from
installedCall_replay. Then the nodeC consumer and terminal predicates at genR3I's visits.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 66 and 67 (partial, Codex Terra workers, two-pass): genR3I and its replay (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (19 of 19); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered, with no propositional hypotheses:
- round 66: the installed campaign (genR3I), defined, with cache agreement at its visits;
- round 67: campaign_replay (AspisRRSalt67End.lean:29). For every complete oracle and node-address function, nodeC
  included, the installed and uninstrumented campaigns have the same ordered oracle reads and the same public
  outcome. The proof is an adaptive induction over submissions.
Items 4 and 5 are done at the level of public replay.
REVIEW POINT. The campaign's TERMINAL verifier is still dV_aspisR33, the old-node verifier, while the tree builds are
parameterised. A replay at nodeC with an old-format terminal check is not the deployed configuration: the deployed
verifier hashes nodes as nodeC (RR-KS rounds 10 and 33).
Next:
- parameterise the terminal verifier by the node address, using RR-KS round 14's parameterised decision (read it
  from the rr-ks branch with git show);
- re-run campaign_replay over it;
- identify the installed events at nodeC visits with round 53's valid stage construction;
- then the terminal predicates and item 7, the joint satisfier.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 68 and 69 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (25 of 25); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 68: the installed campaign with a node-address-parameterised TERMINAL. The old-address instance equals the
  earlier campaign, and the nodeC decision equals RR-KS's separated decision. Public campaign replay is re-established
  for every node-address function. This resolves the rounds 66-67 review point.
- round 69: at every height, a nodeC online stage produces exactly the constructed valid stage's indexed events,
  marker, reads and computed root. No propositional hypotheses.
Open:
- lifting that stage equality through instrumented and installedCall to campaign visits;
- the nodeC terminal-event transport: the missing-label event still replays the old verifier;
- items 6 to 10.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 70 and 71 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (29 of 29); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 70: call event identification;
- round 71: every nodeC campaign visit records the evaluated installed call and exactly its flattened completed stage
  lists, markers included.
Visit-level event identification is complete. With rounds 53 and 69, the events at each visit are those of a valid
stage.
Next:
- attach stage validity and received answers to the concatenated run, i.e. whole-run coverage;
- transport the missing-label terminal event to the nodeC verifier and bound its mass;
- then item 7, the joint satisfier, which lifts the vacuity warning.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 72 and 73 (partial, Codex Terra workers, two-pass): a counterexample in the installed construction (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (32 of 32); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- round 72: stage event witnesses;
- round 73: concatenated reads agree with the complete oracle, and received answers with oracle fallback agree
  throughout each campaign visit.
FINDING (round 73, compiled). A two-stage, height-0 counterexample to whole-run validity of the installed events:
the second stage's marker keeps a ZERO-BASED pointer into its own stage, while the consumer expects an ABSOLUTE event
index. This is a defect in the instrumented construction (rounds 62-66), not in the protocol. The worker correctly
does not claim it for a height-18 campaign visit. It must still be fixed, not argued away: the construction has to be
right for every shape.
Accepted correction: an OFFSET-AWARE installed-event construction. Each stage's indices and its marker pointer are
shifted by the number of events before it.
Required:
- re-prove instrumented and installedCall replay (public reads and outcome unchanged; offsets touch only private
  events);
- re-prove the round 71 visit identification up to the shift;
- prove absolute-index validity over the concatenated run.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 74 and 75 (partial, Codex Terra workers, two-pass): content accepted, landing HELD for raised limits (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (7 of 7); checker exit 0; no co-author trailers.
Content accepted:
- round 74: the offset-aware installed campaign and its replay. This is the fix for the round 73 counterexample.
- round 75: at every visit of the offset-aware nodeC campaign, received answers, cached ones included, agree with the
  complete oracle. The only hypothesis selects an actual campaign visit.
LANDING HELD. "raised limits: [('set_option maxRecDepth 4096', 2)]": FILE-WIDE raises with no stated reason, at
AspisRRSalt75Received.lean:4 and AspisRRSalt75Visit.lean:4. The rule is declaration-scoped raises only, each with a
reason, the same rule that held RR-KS rounds 53-56.
Step 0 of the next round, with an explicit exception allowing edits to exactly those two files: replace each with
"set_option maxRecDepth N in" on the one declaration that needs it, with a reason comment (or remove it). Recompile
both and record receipts.
Next after step 0: absolute-index validity and marker coverage on the actual concatenated visits; then the nodeC
terminal transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 76 and 77 (partial, Codex Terra workers, two-pass): hold LIFTED (soundness lead, session zk-a9, 24 November 2026)

Compiles recognised (11 of 11); checker exit 0; no co-author trailers.
"raised limits: [('set_option maxRecDepth 4096 in', 5)]": five DECLARATION-SCOPED recursion-depth raises, each with
a reason comment, all for elaborating nested campaign, stage and indexed-tree expressions:
- AspisRRSalt75Received.lean:16 and AspisRRSalt75Visit.lean:16 (rescoped in round 76);
- AspisRRSalt76Validity.lean:18 and AspisRRSalt76Placement.lean:38;
- AspisRRSalt77Marker.lean:17.
None reduces a concrete hash, tree or recurrence; maxRecDepth bounds elaboration depth, not kernel work. Accepted; the
rounds 74-75 landing hold is LIFTED.
Delivered:
- round 76: actual-visit stage placement and validity;
- round 77: a selected completed stage in an actual nodeC visit has a valid absolute-index tree and its completion
  marker at its absolute position, and every stage-list entry has the completed-stage form.
Next: reverse coverage of arbitrary markers in concatenated visits, the whole-visit consumer, and the nodeC terminal
transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 78 and 79 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (14 of 14); checker exit 0; no co-author trailers. Raised limits:
[('set_option maxRecDepth 4096 in', 7)], the five accepted in rounds 76-77 plus two new ones. All are
declaration-scoped, with reasons (elaboration depth of nested visit, stage and indexed-tree expressions). Accepted on
the same grounds.
Delivered:
- round 78: reverse visit coverage;
- round 79, stage_list_rooted (AspisRRSalt79Root.lean:17): every constructed nodeC stage-list entry records its
  computed root in its leaf metadata. The only hypothesis selects a stage.
Next: assemble the whole-visit consumer from rounds 71-79; then the nodeC missing-label terminal transport and its
mass; then item 7, the joint satisfier, which lifts the vacuity warning.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 80 and 81 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (16 of 16); checker exit 0; no co-author trailers. Raised limits:
[('set_option maxRecDepth 4096 in', 10)]. The three new ones are declaration-scoped with reasons, the same as before.
Accepted.
Trend note: ten raises so far, all for elaborating the same nested campaign and indexed-tree expression. Before
adding more, wrap that expression in a named definition: a def for the campaign visit and stage list, with
characteristic lemmas. Later statements then mention the name and not the unfolded term. That removes the cause rather
than raising the limit each round.
Delivered:
- round 80: rooted visit witnesses;
- round 81 (AspisRRSalt81Marker.lean): every constructed stage at an actual nodeC visit has a valid tree, and its
  completion marker comes after its root event.
Next: identify the stage containing an arbitrary marker at its actual event index, then same-instance cross-stage leaf
coverage; this finishes the whole-visit consumer.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 82 and 83 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (19 of 19); checker exit 0; no co-author trailers. Raised limits stay
at the ten accepted declaration-scoped entries: the naming of round 82 worked, and rounds 82-83 added no new raise.
Delivered:
- round 82: the nested campaign-visit and stage-list expression named, with characteristic lemmas;
- round 83 (AspisRRSalt83Index.lean, AspisRRSalt83Marker.lean): the stage occurrence holding an event at a given index
  is identified; for an ARBITRARY marker at its actual visit index, the stage containing it is found, and the marker
  comes after its root event. The hypotheses only select observed data.
Minor: round 83's commit subject is only the status line. Commit subjects must state the content.
Next: same-instance cross-stage leaf coverage; then ASSEMBLE the whole-visit consumer; then the nodeC terminal
transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 84 and 85 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (22 of 22); checker exit 0; raised limits unchanged at the ten
accepted declaration-scoped entries; no co-author trailers.
Delivered:
- round 84: stage identifier and interval facts;
- round 85 (AspisRRSalt85Occurrence.lean): the deterministic nodeC traversal indexes the stage list, and stage
  occurrences with the same identifier or completion-marker identifier have the same position, i.e. they are unique.
  The hypotheses only select occurrences.
Next: connect an arbitrary commit event to its stage identifier; uniqueness then gives cross-stage leaf coverage.
Then assemble the whole-visit consumer.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 86 and 87 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (26 of 26); checker exit 0; raised limits unchanged at the ten
accepted entries; no co-author trailers.
Delivered:
- round 86: the stage and identifier of a commit at an actual visit index;
- round 87, visit_commit_marker_same_stage (AspisRRSalt87SameStage.lean:26): a commit and the marker with the same
  identifier lie in the same generated stage. The hypotheses only select observed events.
Next: the two stage decompositions (by commit and by marker) have the same absolute offset. Round 85's uniqueness
should give this directly: same stage occurrence implies same position. Then leaf coverage, and assembly of the
whole-visit consumer.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 88 and 89 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (31 of 31); checker exit 0; raised limits unchanged at the ten
accepted entries; no co-author trailers.
Delivered:
- round 88: stage occurrence offsets agree, and forward leaf coverage;
- round 89: reverse leaf coverage. Every leaf in a marker-selected stage's indexed build has a visit receipt. The
  hypotheses are observed visit, event and occurrence selections only.
With rounds 71-89, every ingredient of the whole-visit consumer is in place: event identification, validity,
absolute indices, markers, roots, occurrence uniqueness, and leaf coverage in both directions.
Next, ONE deliverable: the whole-visit consumer, assembled as one theorem. Then the nodeC terminal-event transport.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 90 and 91 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (33 of 33); checker exit 0; raised limits unchanged at the ten
accepted entries; no co-author trailers.
Delivered:
- round 90: the visit's marker consumer clause, assembled;
- round 91, shifted_node_in_build (AspisRRSalt91Node.lean:16): a node event in a shifted completed stage has an
  absolute-index receipt in that stage's indexed build.
Remaining for the whole-visit consumer:
- the node-event clause: identify the stage of an ARBITRARY visit-level node event, as rounds 83 and 86 did for
  markers and commits, with the same occurrence-uniqueness argument;
- the saved-leaf clause;
- then assembly.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 92 and 93 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (39 of 39); checker exit 0; raised limits unchanged at the ten
accepted entries; no co-author trailers.
Delivered:
- round 92: visit-level node consumer coverage, i.e. the node-event clause;
- round 93: saved_marker, every saved leaf at an actual nodeC visit has a matching completion marker; and
  saved_selected_coverage, that leaf lies in a marker-selected stage with visit receipts for every leaf of that stage.
Remaining for the saved-leaf clause: every same-identifier commit belongs to that exact build. Round 87
(visit_commit_marker_same_stage) plus round 85 (occurrence uniqueness) should give it directly. Then ASSEMBLE the
whole-visit consumer.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 94 and 95 (Codex Terra workers, two-pass): the whole-visit consumer and the nodeC terminal arm (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (45 of 45); checker exit 0; raised limits unchanged at the ten accepted entries; no
co-author trailers.
Delivered:
- round 94: the nodeC whole-visit consumer, the assembly of rounds 71-93, plus the terminal event parameterised by the
  node address;
- round 95: the nodeC terminal hidden-label query inclusion. Terminal executions expose their authenticated paths and
  reads, and the terminal-preimage arm implies a same-instance hidden-label query on the verifier's actual replay.
Item 3 is complete at the visit level; the terminal semantic arm is included at nodeC.
Remaining, in order:
- attach the inventory and visibility to the pre-sampled END experiment (factored saved_exactR3, item 6);
- route the stored arm;
- the terminal mass bounds;
- item 7, the JOINT SATISFIER, which lifts the vacuity warning that has stood since round 39;
- then RR_end_R3 and the size table.
Item 7 is the priority. It shows the premises of the whole RR-SALT chain hold together on one real-shaped run.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 96 and 97 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (47 of 47); checker exit 0; raised limits unchanged at the ten
accepted entries; no co-author trailers.
Delivered:
- round 96: the installed nodeC END trace, pre-sampled;
- round 97 (AspisRRSalt97Saved.lean): each saved leaf in an installed nodeC visit comes from an actual completed stage,
  and every saved label in the full campaign equals the executing oracle's answer at its address.
Next, completing item 6: the bounded stage index, the derivation-address inventory and the visibility attachment. Then
the stored arm, and the PRIORITY, item 7, the joint satisfier.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 98 and 99 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (51 of 51); checker exit 0; raised limits unchanged at the ten
accepted entries; no co-author trailers.
Delivered:
- a saved leaf's index and its stage counter are bounded on the same actual visit stage;
- an address in the per-call derivation inventory is identified for each saved salt.
The second keeps the history table's default-zero fallback. The worker correctly says sampler presence is not yet
proved.
Next: sampler presence (the entry IS populated, so the fallback is never used on a saved salt) and log visibility;
then the call-index bound and the full inventory (closing item 6); then the stored arm and item 7.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 100 and 101 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (58 of 58); checker exit 0; no co-author trailers. Raised limits: 12
declaration-scoped maxRecDepth raises; the two new ones carry reasons (nested sampler, stage and campaign-log
expressions). Accepted. If more are needed, name the sampler expression as round 82 named the campaign expression.
Delivered:
- each saved salt has ONE bounded derivation coordinate, with a populated table entry (sampler presence, so the
  default-zero fallback is never used) and with its address and value in the full campaign log;
- lifted to the campaign-wide pre-sampling inventory.
REVIEW POINT. The pre-sampled theorem takes distinct : Function.Injective seeds. The record calls it "the existing
pre-sampling condition". For a probability statement, the seeds are SAMPLED, so injectivity is an event: a seed
collision. In the END bound it must be either charged (a birthday term over the attempt seeds) or shown to be implied
by the experiment's construction. It is not adversary-constraining, but it cannot be an unaccounted premise of the
final bound. Record which.
Next: the logical-coordinate match, i.e. tie the saved-salt index to the same stage's tree, instance identifier and
leaf position, to instantiate FreshSaltInventory and close item 6. Then the stored arm and item 7.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 102 and 103 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (65 of 65); checker exit 0; no co-author trailers. Raised limits: 14
declaration-scoped maxRecDepth raises. That is two more, against the rounds 100-101 instruction to name the sampler
expression first. Accepted for these rounds, but the NEXT round must name the nested sampler, stage and campaign-log
expression as a def with characteristic lemmas, the way round 82 did. New raises will not be accepted after that.
Delivered:
- a label in the semantic inventory appears as an answer in the full observation log;
- for a nodeC terminal hidden-label query: an actual verifier input containing the label, its matching log answer, and
  its exclusion from the same-instance shown set (item 8).
Recorded: the distinct-seed condition needs its birthday charge in the END bound.
Next: name the sampler expression; then stored-byte routing (the stored arm); then item 7, the joint satisfier.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 104 and 105 (partial, Codex Terra workers, two-pass), with a change of priority (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (3 of 3 since the last landing); checker exit 0, "raised limits:
none", so the no-new-raises rule was respected; no co-author trailers.
Delivered: a saved leaf's salt equals the pre-sampled value at the same bounded call, attempt family and leaf
coordinate in the installed nodeC run. Distinct seeds is still a hypothesis; the birthday charge is recorded.
PRIORITY CHANGE (lead). Item 6 has taken ten rounds. Item 7, the joint satisfier, has been "next" since round 94, and
the vacuity warning has stood since round 39. From round 106, item 7 COMES FIRST: one concrete, real-shaped run of
the instrumented nodeC campaign (small n, one honest call, one adversary submission), on which every premise of the
current chain is proved to hold at once:
- the visit and stage hypotheses;
- cache agreement;
- the distinct seeds, for a concrete seed choice.
Use concrete small parameters, without unfolding a large concrete hash computation. Prefer an abstract oracle with
the stated properties to evaluating a real hash. Item 6's remaining tree-coordinate match comes after.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 106 and 107 (partial, Codex Terra workers, two-pass): item 7 started (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (7 of 7 since the last landing); checker exit 0, "raised limits:
none"; no co-author trailers.
Delivered: AspisRRSalt107Joint.lean names a one-call nodeC game and proves it has a visit that persists through the
terminal experiment, for an arbitrary oracle and submission program. This is the first piece of the joint satisfier.
RESOURCE EVENT. The conversion equating the named terminal game with the installed campaign's visit list hit the
kernel memory limit and was not committed. Correct handling under AGENTS.md resource rules 2 and 5: do NOT rerun it
unchanged and do NOT raise a limit. The worker's plan is right: a small characteristic equality, proved by unfolding
ONE step of the campaign recursion, never the height-18 construction. Record the failed attempt and its replacement.
Next: that characteristic equality; then combine the visit with the distinct-seed (concrete seeds), stage, cache and
consumer facts on the one-call game, which is the joint satisfier.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 108 and 109 (Codex Terra workers, two-pass): item 7 delivered for the visit-level premises (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (13 of 13); checker exit 0, "raised limits: none"; no co-author trailers.
Round 108 (AspisRRSalt108Joint.lean, AspisRRSalt108Bridge.lean): the ONE-CALL JOINT SATISFIER. The installed nodeC
experiment with one honest call and one ARBITRARY submission has an actual visit with:
- a nonempty stage list;
- cache agreement;
- the whole-visit tree consumer;
- the concrete eight distinct attempt seeds.
It is proved by expanding only the outer campaign constructor (campaign_adv), so the kernel-memory problem of round
107 is avoided as the rounds 106-107 review prescribed.
VACUITY WARNING, updated. For the premises the chain carries TODAY (visit, stage, cache, consumer and distinct seeds),
the warning of round 39 is LIFTED: they hold together on a real-shaped run, for every submission program. It stays in
force for the premises still to be added: the stored-arm routing, the FreshSaltInventory attachment, and the terminal
mass bounds. Each of those must be checked on this same one-call game as it is added.
Round 109, saved_stage_presampled (AspisRRSalt109Stage.lean:20): a saved leaf's pre-sampled salt joined to its actual
stage, call, tree family and leaf position (item 6, with the distinct-seed birthday charge still owed in the bound).
Next: stored-byte routing (the stored arm), checked on the one-call game; then the terminal mass bounds; then
RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 110 and 111 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (16 of 16); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: one_call_terminal_candidate (AspisRRSalt111Window.lean:18). On the one-call nodeC game, a terminal witness
gives the label-window producer's byte candidates, keeping the actual verifier read, the matching historical answer
and same-instance non-visibility.
Next: stored-window routing. The earlier counterexample about whole stored proofs does not decide individual windows,
so state it per window on the one-call game. Then the adaptive terminal mass bound, which includes the distinct-seed
birthday charge; then RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 112 and 113 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (18 of 18); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRSalt113Window.lean:16, an exact per-label criterion for occurring in an issued input. The one-call
stored witness splits into ROUTED and UNROUTED cases.
Next: decide the unrouted case, by proof or by a compiled counterexample, without restricting submissions or queries.
If it is real, it is an event with its own mass in the terminal bound, not a premise. Then the terminal mass bounds,
the birthday charge, and the attachment to the END producer.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 114 and 115 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (19 of 19); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRSalt115Terminal.lean:25. Each nodeC missing-label arm implies an actual terminal hidden-label query,
OR an explicit unrouted stored-window event. This is the right shape: the unrouted case is now an EVENT in the
disjunction, not a premise.
Next: the unrouted event's mass. Either show it is impossible on the one-call game, or bound its probability (it
requires a stored window that the verifier never issued to be consistent with a hidden label). Then the
hidden-label-query mass, the birthday charge, RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 116 and 117 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (21 of 21); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRSalt117Window.lean:17. For a FIXED byte string and B independent uniform labels, the chance that a
label occurs in a 32-byte window is at most (length - 31) * B / 2^256.
Size: for a stored proof of about 10^5 bytes and B up to 2^30, that is about 2^-209, i.e. 2^-109 units of 2^-100.
Negligible, and it is collision-type, so total counts may enter it.
Remaining: the ADAPTIVE transport. The stored string may depend on earlier answers, so condition on the history up to
the label's sampling, with labels fresh relative to it (the lazy-sampling / first-read pattern used in RR-LEAN rounds
216-224). Then the hidden-label-query bound, the birthday charge, RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 118 and 119 (Codex Terra workers, two-pass): a counterexample, and the route it points to (soundness lead, session zk-a9, 24 November 2026)

Accepted. Compiles recognised (23 of 23); checker exit 0, "raised limits: none"; no co-author trailers.
Delivered: AspisRRSalt119Causality.lean:14, a COUNTEREXAMPLE. A window chosen AFTER seeing a uniform label matches it
with probability 1. So freshness relative to the HISTORY plus a length bound does not give the adaptive bound: a label
the adversary has SEEN can be copied.
LEAD ROUTE. The right conditioning is on the ADVERSARY'S VIEW, not on the history.
- A hidden label that the adversary has not seen when it fixes the stored window is uniform given that view (lazy
  sampling).
- The fixed-window bound of round 117 then applies to the window as a function of the view.
- Exposure: if a label was shown, the window may copy it. Rounds 103 and 111 proved SAME-INSTANCE non-visibility of
  the terminal label. What is needed is non-visibility to the adversary BEFORE the window is fixed, i.e. the label
  appears in no output delivered to the adversary.
So:
- (1) define the adversary view at the time the window is chosen;
- (2) prove the missing hidden label is absent from that view, from the non-visibility results; if it is not, compile
  that, because it would be an exposure finding;
- (3) apply round 117 conditionally on the view.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 120 and 121 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (25 of 25); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: submission-view invariance. If two oracles agree on every key queried during the first evaluation, the
submission program has the same transcript and output under both. This is the tool for the view conditioning of the
rounds 118-119 route: re-sampling an UNQUERIED hidden label changes nothing the adversary sees.
Next:
- (2) the hidden label's key is not among the submission program's queried keys on the one-call game, or an exposure
  finding;
- (3) with the invariance lemma, the label is uniform given the view, and round 117's bound applies.
Then the hidden-label-query mass, the birthday charge, RR_end_R3 and the size table.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 122 and 123 (partial, Codex Terra workers, two-pass) (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (27 of 27); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered: AspisRRSalt123Terminal.lean:20. An actual one-call terminal candidate either was QUERIED by the submission,
which received it, or re-sampling that one address preserves the submission's view and output, and so the label is
uniform given the view.
LEAD ROUTE for the queried branch. This is the salt's purpose: the terminal label's oracle address is a derivation
address that includes an honest, pre-sampled SALT the adversary has not seen (the same-instance non-visibility of
rounds 103 and 111). A submission that queries that address has guessed the salt. Its mass is at most
(adversary reads) * (number of honest salts) / 2^(salt bits). That is the salt-guessing term this lane exists to
charge, on the Z (ask-read) count, not on total reads.
Next:
- (a) the queried branch implies a query at an address containing an unseen honest salt;
- (b) its mass, with the salt bit-length taken from the pinned format;
- (c) the unqueried branch's mass by round 117, conditionally;
- then the birthday charge and RR_end_R3.
Status: target not yet established. Redirect resistance of observed proofs: not established.

## Lead review of rounds 124 and 125 (partial, Codex Terra workers, two-pass); RR-SALT PAUSED at a lead question (soundness lead, session zk-a9, 24 November 2026)

Accepted as partial rounds. Compiles recognised (30 of 30); checker exit 0, "raised limits: none"; no co-author
trailers.
Delivered:
- AspisRRSalt125Coordinate.lean:18: the terminal witness's saved leaf attached to its bounded pre-sampled coordinate
  and its completed stage; the installed visit-list equality also compiles;
- AspisRRSalt125Witness.lean:17: the actual visit and saved leaf extracted, keeping same-instance label
  non-visibility.
Open: whether the salt is ABSENT from the submission's view. Same-instance non-visibility (rounds 103, 111) concerns
the shown set of the same proof instance. The submission's view also contains every earlier honest output and every
earlier answer.
LANE DECISION (lead): RR-SALT is PAUSED here. Which honest outputs can carry a salt (or a value determined by it) to
the adversary is a protocol question: what the spend path publishes. The lead must answer it from the pinned format
before more worker rounds. If some output can expose the salt, that is a finding, not a proof gap.
State at the pause:
- one-call joint satisfier (round 108);
- whole-visit consumer; nodeC terminal inclusion;
- saved-salt inventory; fixed-window bound; submission-view invariance;
- queried / invariant split.
Status: target not yet established. Redirect resistance of observed proofs: not established.
