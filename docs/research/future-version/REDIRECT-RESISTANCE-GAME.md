# Redirect resistance: the game, the property and the proof plan (draft for review; nothing proved)

Status: planning record. Redirect resistance of observed proofs: not established. Target not yet established.
Owner decision (16 November 2026, OWNER-DECISIONS-20261116.md section 1): redirect resistance is a separate named
property in the contract. The 100-bit target is unchanged. zk-11 plans the game and the proof; zk-72 is consulted on
the simulator. No lane starts until zk-73 and zk-72 have reviewed this text.

## 1. What the existing game does not cover

The one-transaction game (ONE-TRANSACTION-GAME.md 1.2) gives the adversary a digest oracle and nothing else. Its top
theorems are knowledge soundness without simulation. An observer of an honest withdrawal proof (from the mempool, a
failed transaction, or an earlier attempt) is outside that game. The attack to exclude: take an honest user's
accepted proof for statement x, whose public part fixes pool, deployment domain, destination and amount (R-BIND), and
produce an accepted proof for some x* ≠ x, for example the same spend paying another destination, without knowing a
witness for x*.

## 2. The game RR (statement; not compiled)

Oracles, on ONE shared lazily sampled table T (the digest oracle of the soundness game; answers are never overwritten):
- Hash(a): the table's answer at a, sampled uniformly at a fresh a.
- Prove(x, w): if R(x, w) fails, return ⊥. Otherwise run the honest Aspis prover for (x, w) with digest calls
  answered from T, and return everything a network observer sees: the proof bytes, plus any visible retry or abort.
  The adversary chooses (x, w) adaptively. Supplying the witness only strengthens the adversary: knowing w for x_j
  lets it legitimately prove any x* that w satisfies, and then extraction succeeds, so that is not a win. This is the
  standard "weak simulation-extractability" oracle.
Output: (x*, π*).
Win event WinRR: the model verifier accepts (x*, π*) under T, x* ∉ {x_1, …, x_{Q_P}} (the Prove queries), and the
extractor Ext, applied to the adversary's digest log together with the Prove oracle's digest entries, fails to
output w* with R(x*, w*).
Ext is the extractor of the soundness theorem (the same Ext, run on the combined log); no new extractor is defined.

Property (RR-weak): Pr[WinRR] ≤ εRR(Q_H, Q_P), with the 100-bit target applied to εRR under the security contract's
metric.

### Scope decisions stated with the property
- Weak (new statement), not strong (new proof of an already-proved statement). A redirect is always a new statement,
  because destination, amount, pool and deployment domain are public statement fields since R-BIND. A different proof
  of the same x pays the same destination and amount, and the nullifier stops double spending, so strong
  simulation-extractability is not claimed and not needed for redirect resistance. That scope is recorded here, not
  hidden.
- Prove queries are counted separately as Q_P, never folded into an "attempt" unit. In the bound, every digest call
  an honest proof makes counts against the same table, so the soundness term is evaluated at Q_H + Q_P·c_P, where c_P
  is the honest prover's maximum digest calls per proof (to be measured from the source and proved, not estimated).
- Statements x_j are adaptive and may repeat; several Prove calls on one x are allowed.
- Multi-target: one forgery output. Campaign accounting follows the soundness contract's D4 decision (owner, 17
  November 2026, OWNER-DECISIONS-20261117 item 4): t/ε(t) ≥ 2^100, with t = hash invocations + submissions.

## 3. Bound shape (target form; every term must be derived, none assumed)

εRR ≤ εKS(Q_H + Q_P·(c_P + c_S)) + Σ_{j≤Q_P} εSim_j + εProg(Q_H, Q_P)

- εKS(Q): the landed Rust-level knowledge-soundness bound, bound40P at Q, with its hypotheses (hsem, the library
  contracts, the SHA-256 random-oracle row).
- εSim_j: zk-72's per-call simulation distance for call j, stated on an ARBITRARY reachable prior table, not a fresh
  oracle (see section 5, item S1).
- εProg: the programmed-point terms: conflicts when a programmed address was already set, plus the probability that
  the forged proof's accepted transcript depends on a programmed point in a way the extractor cannot read (section 4,
  lemma L2).
Whether the sum stays below the 100-bit target at the contract's Q is a calculation to do after the terms exist. No
headroom is claimed now.

## 4. Proof plan

H0: the real game. H1…H_{Q_P}: replace Prove call j by zk-72's simulator S(x_j), one call at a time, on the shared
table (hybrid, per-call distance εSim_j). S programs only fresh commitment-label and salted-leaf addresses and
programs no challenge point (SIMULATOR.md, "No challenge is programmed at a fixed point"). After the last hybrid, A
together with S is one witness-free algorithm on one table in which some addresses carry programmed answers.

- L1 (challenge freshness for x*). Every Fiat-Shamir challenge address in x*'s transcript has the absorbed corrected
  public statement as a prefix (R-BIND), so it differs from every address S touched while proving x_j ≠ x*. The
  challenges of x* are therefore uniform table answers, as in the soundness game. To prove: from the transcript
  layout (P0-DIG's readers) and the R-BIND public absorption.
- L2 (programmed commitments do not help). The forger may reuse a commitment root or an opened leaf that S
  programmed. S records the leaf values it binds, and a programmed answer is set once and never changed. So the
  soundness extractor, run on the combined log including S's records, reads committed values exactly as for an
  honest commitment, except on a charged conflict or collision event. To prove: the extractor's read-back lemma
  (DigFact_queryIdentity and R-COLL's AspisCollisionConsistency) holds when the log contains programmed entries
  recorded by S.
- L3 (reduction). With L1 and L2, a WinRR forger yields a soundness-game adversary with Q_H + Q_P·(c_P + c_S)
  queries whose accepted output defeats Ext. Apply rust_failure_bound_oca_six (once hsem is closed).
- L4 (composition). Sum the hybrids. All failure events are charged; none is excluded by assumption.
Existing literature proves results of this kind for BCS/Micali-style hash-based arguments with hiding (salted)
commitments. This plan does NOT rely on any such external theorem. Whether Aspis meets the hypotheses those papers
need is not checked here. If a lane uses one, it must state the exact hypotheses and check each against the source.

## 5. What the game needs from the simulator beyond a per-call statement (for zk-72)

S1. Per-call simulation on an ARBITRARY reachable prior table T (adversarially influenced entries, earlier simulated
    calls), with the conflict event charged as a function of |T|. A theorem stated only on a fresh oracle does not
    compose.
S2. The exact list of addresses S programs in one call, with their shape (commitment labels, salted leaves, seed or
    expansion derivations), and the law of each programmed answer.
S3. That S makes no challenge-point assignment other than a uniform fresh sample (already stated; needed as a lemma).
S4. S's digest-call count c_S per call, and the visible retry/abort behaviour of the honest prover that S must
    reproduce. Retries are part of the observable output of Prove.
S5. The per-call statement quantified over all valid (x, w), with S given only x.
(a) multi-call composition and (b) simulation-extractability are soundness-side obligations. They are owned here and
are not privacy figures; privacy records stay per proof (owner rule).

## 6. Order of work (no lane before review)

1. Review of this statement by zk-73 and zk-72.
2. A model-level Lean statement of RR-weak and the hybrid skeleton, with S as a parameter satisfying S1-S5.
3. L1 from the transcript layout (focused).
4. L2 from the landed extractor read-back lemmas, generalised to logs with recorded programmed entries.
5. L3, after hsem lands (the Rust-level bound then depends only on the library contracts and trust rows).
6. Instantiate S with zk-72's simulator when its open obligations close (PublicChartConstruction, PublicNormalForm,
   PublicScheduleLaw, and the remaining limbs).
Until all of that is done: "redirect resistance of observed proofs: not established".

## 7. The privacy lead's reading of S1-S5 (zk-72, 16 November 2026; model level, local branches, nothing established)

- S1 fits. The commitment lane's simulator works over an existing table it never overwrites, with the conflict charged per prior entry: about |T|·(opened leaves)/2^256, plus salt-hit and collision terms. Owed by zk-72: one explicit single-call bound in |T|, including entries S defined in earlier calls.
- S2. The only points S defines are the OPENED salted-leaf points, with grammar 10 || tag || payload || salt32. The answer at each is the uniform leaf label S committed to earlier. Unopened leaves define no oracle point. Nodes, roots, absorptions and challenge derivations are ordinary lazy reads. S does not run the seed or expansion derivation: masks are ideal uniform, and the seed/sampler terms are charged on the Real side of the hybrid (seed term about 2^-188.7). This simplifies L2: the only programmed entries are opened-leaf labels, already set when read.
- S3 holds by construction, and the lemma is owed. S never chooses a challenge and back-fills the oracle.
- S4. Up to eight attempts per proof; attempt k uses the caller's public key k as nonce. Rejection sources: nonce-reservation refusal, the public challenge checks, mask-sample exhaustion, and pole events. c_S and the Real count are owed.
- S5 is the statement's quantifier.

### Consequence for the bound (recorded now; this changes the expected headroom)
Two refusal sources are charged, not simulated exactly, and RR inherits both PER PROVE CALL:
1. Pole events, which are witness-dependent: about 2^-111 per proof in the current ledger, the largest term. In εRR
   this is Q_P·2^-111. That alone stays below 2^-100 only for Q_P ≤ 2^11 = 2048 observed proofs. Over a lifetime
   campaign of honest withdrawals this is not enough, so the 100-bit target for RR is NOT reachable on the current
   simulator ledger unless (a) the pole charge shrinks, (b) poles are simulated exactly, or (c) the per-call
   distance is shown not to compound across calls. This must be resolved, not hidden. It is not decided here.
2. A residual class of witness-dependent refusals is OPEN, bounded only by 1. Until it closes, εSim_j ≤ 1 and RR has
   no non-trivial bound.
Also still open on the privacy side: round-message coverage (a third prover check) and 16 limbs of the last step.

## 8. Revision after the one-tx lead's review (zk-73, 16 November 2026)

### 8.1 RR-weak alone does not exclude the redirect (accepted; the draft was wrong to present it as sufficient)
The relation only absorbs pool, domain and destination (ONE-TRANSACTION-GAME 1.2a). An honest user's witness w for x
therefore also satisfies x*, the same spend paying a different destination. An attacker who turns the honest proof
into an accepted proof for x* can be "explained" by the extractor recovering w. That is not WinRR, but it is the theft
the owner's decision is about. RR-weak only says whoever proves a new statement knows a witness. It does not say the
attacker cannot come to know an honest user's witness.

The target property is therefore RR-honest:
- Oracle Prove_h(i): samples (x_i, w_i) the honest way (the client's note generation and spend, with the adversary
  choosing the public, attacker-influenceable fields, such as destination and amount, per the client source) and
  returns only the published proof bytes, never w_i.
- Win_h: the model verifier accepts (x*, π*), x* ∉ {x_i}, and x* shares a spend (the nullifier) with some honest x_i.
- Bound: εRR-honest ≤ εRR-weak + εWH. εWH is the probability of computing a valid witness for some honest x_i from the
  x_i and SIMULATED proofs. Since S carries no information about w_i, εWH is a one-wayness/preimage bound in the ROM
  on the note secrets x_i commits to. It is derived from the actual commitment and nullifier derivations, the
  secrets' entropy and Q_H, not assumed.
- Prove(x, w) (adversary-chosen witness) is kept as the stronger SE oracle for RR-weak. RR-honest is the property the
  owner decision names. Proof step added: SE + ZK + witness hardness gives RR-honest.

### 8.2 Prove's observable output (corrected)
The client broadcasts only the accepted attempt's proof. Rejected internal attempts are never broadcast. Prove and
Prove_h return exactly the broadcast bytes, or ⊥ if the client gives up. They do not return intermediate attempts. An
observer may also see further proofs for the same x after a failed on-chain submission and a re-prove; that is modelled
as further oracle calls. The retry count is visible only through timing, a side channel measured under privacy route
B, not proved, and outside this game. Owed by zk-72: confirm the exact broadcast set and whether the transcript
carries an attempt index (S4 says attempt k uses public key k as nonce).
c_P counts the digest calls of rejected attempts too. zk-72 reports a cap of eight attempts per proof (S4). Owed: that
cap proved from the client source, so c_P = 8 × (per-attempt calls) is a proved maximum.

### 8.3 Placement
At landing, the statement (game RR, Prove, Prove_h, both win events, RR-weak, RR-honest and the bound shape) is folded
into ONE-TRANSACTION-GAME.md as a new section, the single authoritative contract. This file keeps the proof plan
(hybrids, L1-L3, the SE+ZK+WH step, S1-S5) and cross-references it.

### 8.4 The per-call charges apply to RR-honest too
Section 7's consequence carries over: the pole charge is paid per honest proof, so 100 bits needs Q_P ≤ 2^11 on the
current ledger. The residual witness-dependent refusal class (open, ≤1) blocks any non-trivial bound.

## 9. The pole term: what it is, and a candidate non-compounding route (planning; nothing proved)

The privacy lead's analysis (zk-72, 16 November 2026; their analysis, to be written and checked in their
residual-refusal job). An attempt is refused (ActivePole → Rejected) when a public challenge lands in a set P(w) of at
most 4 × 214 = 856 values of K, determined by the witness. The published challenge is therefore uniform on K \ P(w),
where a witness-free simulator samples it uniformly on K. The statistical distance is |P|/|K| ≈ 856/2^124 ≈ 2^-114.3
per proof. The ledger's 2^-111.26, which multiplies by eight attempt positions, overcounts; zk-72 will correct it.
This is a property of the challenge field size and of unmasked values in denominators, not of how refusals are
reported. With the additive hybrid it limits 100-bit RR to Q_P ≲ 2^14.

Candidate route on the soundness side (to be proved, not claimed): a ratio (max-divergence) argument instead of an
additive one. Conditioned on any prior history, the real law of the published challenge has density at most
|K| / (|K| − |P|) ≤ 1 + 2^-113 relative to the simulator's uniform law. If every real-world step is dominated
pointwise by (1+δ_j) times the ideal step, then for ANY event E (here Win_h),
  Pr_real[E] ≤ ∏_j (1+δ_j) · Pr_ideal[E] ≤ exp(Σ_j δ_j) · Pr_ideal[E].
With Σ δ_j ≤ 8 · Q_P · 2^-113, the factor is at most 2 (one bit) for Q_P ≤ 2^109. So the pole leakage would cost a
constant factor instead of an additive Q_P · 2^-114, and the adversary's success in the ideal game still has to be
below 2^-101.
What this needs, all to be proved:
(i) pointwise domination of the whole real Prove_h output by the ideal one for the pole component, including the
    table entries rejected attempts leave behind. Those sit at addresses with fresh salts the adversary has not
    seen; that unpredictability is charged additively, not assumed;
(ii) the remaining simulation differences stay additive, so the bound has the form
    Pr_real ≤ e^{Σδ} · (Pr_ideal + additive terms);
(iii) the domination holds conditionally at each adaptive step, not only marginally.
zk-72's option (a), masking the denominators, changes the relation and therefore the on-chain programs. It is an
owner decision and is not proposed here.

## 10. The Prove oracle, fixed (supersedes 8.2 where they differ; facts relayed by zk-73 from zk-72, 16 November 2026)

- One Prove/Prove_h call is one invocation of the library prover entry. It returns the accepted attempt's statement
  and proof bytes, or ⊥.
  - PROVED against the emitted publication entry: a rejected attempt reaches no publication step and error paths
    return no proof bytes. This is complete for the first check. For the second, its placement before publication is
    proved and its internals are in progress.
- Named gap G-BROADCAST: "broadcast bytes = returned bytes" is a source reading of the planner/devnet_spend glue,
  which is outside the translated closure. It is not a theorem.
- Re-proofs after an on-chain failure are further calls, with fresh reservations and masks. This is a modelling
  choice of the game, stated as such.
- The retry count is not modelled as hidden. The earlier wording "visible only through timing" is withdrawn as
  unestablished. The emitted LogicalProof carries no nonce field. Whether a public function of the attempt key appears
  in the broadcast bytes is pending (zk-72, slice-2 job). Until then the game assumes nothing beyond what success
  implies: the accepted attempt passed the public checks and avoided P(w).
- Retry cap: at most 8 reservations per call, then AttemptsExhausted; PROVED against the emitted loop. So
  c_P = 8 × (maximum digest calls of one attempt), a maximum to be proved.
- Failure is OBSERVABLE: Prove returns ⊥. This is the conservative choice, because a user whose proving fails
  broadcasts nothing and an observer may notice the absence. Since exhaustion and P(w) are witness-dependent, the ⊥
  event's law must be covered by the per-call simulator or charged. This ties RR to closing the open residual refusal
  class.
- Simulator alignment: zk-72's privacy observation (logical outcome, error kinds, attempt metadata) is wider than
  {proof bytes, ⊥}. Prove's output is a projection of it, so the per-call simulator covers it.

## 11. Agreed with the one-tx lead (sections 1-8, plus these additions), 16 November 2026

### 11.1 The target line of RR-honest, as stated in the property
RR-honest: Pr[Win_h] ≤ εRR-honest(Q_H, Q_P), with the 100-bit target applied to εRR-honest. NOT YET REACHABLE: on the
current simulator ledger the bound is non-trivial only for Q_P ≤ 2^11 observed proofs (additive pole charge, per the
current ledger), and the residual witness-dependent refusal class is unbounded (≤1), so the 100-bit target is not yet
reachable. The candidate ratio route (section 9) is planned, not proved. Nobody may read this property as met.

### 11.2 Fields of Prove_h(i), exactly (to be checked against the client source by the first lane)
The honest user fixes all of x_i. The adversary is given, per call, the public fields a third party can actually
influence or learn before the proof exists. The draft's working list, which the first lane must confirm or correct
against the client source (note generation, spend planning) with file:line citations:
- adversary-chosen: none of the witness, the note secrets or the nullifier key;
- destination, amount: DEFAULT is fixed by the honest user, drawn from a distribution the game leaves arbitrary but
  independent of the note secrets. Making them adversary-chosen needs a stated reason, and εWH must then be derived as
  a maximum over those choices;
- pool, deployment domain: fixed by the deployment.
εWH is derived over the honest distribution of note secrets that results.

### 11.3 The pole component in density form (zk-72, 16 November 2026; to be written by their residual-refusal job)
Per call: attempts k = 0..7. Each is rejected either by a public predicate, identical in Real and S, or by a
witness-dependent pole event. The pole set has at most 856 points of K, determined by the witness and the two
challenges involved (lambda then chi), and the event is checked before later challenges exist. Conditioned on the prior
table and the call's history, the pole rejection has probability ≤ δ = 856·c/N ≈ 2^-114.3 per entered attempt. The
published attempt's law is S's restricted to the complement and renormalised, with density ≤ 1/(1−δ). Since Prove
returns the proof or ⊥ and NOT the attempt count, the factor is (1−δ)^-1 per CALL, not per attempt. The per-call
statement reads Pr_real[E] ≤ (1−δ)^-1 · (Pr_ideal[E] + additive), with the pole as the only multiplicative term.
Rejected attempts' table entries sit at fresh-salt addresses and are charged additively (cross-attempt alias
3·C(a·262144, 2)/2^256 and salt-hit terms). Pole-rejected histories are the excluded event. To check in the lane: that
the ⊥ outcome (8 rejections) also satisfies the density bound.
Also open on the simulator side: the joint coverage of 16 last-step limbs (claims[0..2][26], extras[26]), with no
leakage event established; a public rank check may settle it.

### 11.4 Conditions on the ratio route (the one-tx lead, 16 November 2026)
1. POINTWISE (max-divergence) and conditional on each Prove call's history on the shared table, for every adversary-chosen
   field. The chain rule then gives a total ratio ≤ (1+2^-113)^Q_P ≤ e^(Q_P·2^-113), which is ≤ 2 for Q_P up to
   about 2^112. A statistical-distance bound does not compose multiplicatively.
2. The factor is shown, not absorbed: εRR ≤ (1−δ)^(−Q_P) · (ideal-side bound + additive). For 100 bits overall,
   the ideal-side bound has to be ≤ 2^-101 when the factor is 2.
3. A candidate until proved.
The ledger figure in 11.1 (Q_P ≤ 2^11) is the current ledger's. With zk-72's corrected additive per-proof charge of
2^-114.3 (pending their written derivation), the additive route reaches Q_P ≲ 2^14.

## 12. Corrections to section 4 after RR-LEAN round 3 (16 November 2026; the earlier text is superseded where it differs)

- L1 as stated in section 4 ("every challenge address has the absorbed public statement as a prefix") is FALSE.
  The public bytes are hashed into a 33-byte duplex state and are not carried verbatim in later addresses. A
  constant table aliases the first-challenge addresses of any two statements (AspisRRFreshnessCounterexample,
  compiled). Corrected L1: freshness of x*'s challenge addresses relative to every address S read or programmed for
  x_j ≠ x*, on the complement of a CHARGED duplex state-collision/alias event, under the read-scope hypothesis S6.
- S6 (new simulator hypothesis): S reads only (i) public-prefix addresses, which are deterministic in public input
  and identical to Real's; (ii) addresses built from labels and roots S drew in this call; nothing else. Coincidence
  with another call's addresses is a charged collision. S3 restricts programming; S6 restricts reads.
- The coin-rejecting simulator (section 11 discussion, RR-LEAN round 2 review) is necessary but NOT sufficient. If a
  rejected attempt's record keeps its challenge, the pointwise ratio fails (retained_challenge_counterexample).
  Sufficient (erased_reject_density): the rejected attempt's challenge-bearing entries are unreachable by any later
  query except on a charged salt-guess/alias event, so they can be erased. The public transcript prefix is excluded
  from erasure; it is predictable but not challenge-bearing, PROVIDED the pole challenges (lambda, chi) are derived
  after a salted root is absorbed (named premise PoleAfterCommit, pending the privacy lead's source citation). Real's
  seed/mask-expansion reads sit at private-seed addresses and are charged with the seed term.
- Open named premises on the simulator side: PoleSetBound (|P(w)| ≤ 856 for every witness, on the EMITTED
  predicate), PoleAfterCommit, S1-S6.

## 13. Citation status of privacy-side evidence (17 November 2026)

Every privacy-lane branch cited by this plan, ONE-TRANSACTION-GAME.md section 12 or HW-SPEC is a LOCAL COMMIT, NOT ON
ORIGIN. The privacy lead is asking the owner for permission to push. No release claim may cite any of them until it is
on origin and replayed from the pushed commit.
- codex/pv-slice2e-20261116 e70b8c78a209: slice 2 on the pin's emission (nonce, retry loop, visible return). Local.
- codex/pv-refusal-20261116: step 1 c8445529c84 (inventory, pole stage); step 2 partial 103590f4910. Local, moving.
- codex/pv-refusalB-20261116: honest-compiler families. Local, in progress.
- codex/pv-sim-conf-20261116 cd7ed5fbd0d: conformance note (S2+ work running). Local, moving.
- codex/pv-c56-20261115 9aa1b6465e2: commitment-tree proofs, against the EARLIER pin's emission (3df10bfced17); the
  re-key replay against ea976ef67b6 is pending. Cite as "pin 3df10 emission, re-key pending". Local.
- codex/pv-c5a2-20261116 acc4109dfdb: traversal association, partial. Local.
- codex/pv-sim-20261116 and lanes 1g (89f4416422f), 4 (7670f064a2a), 5 (2edc1da252c), 23g (40cbd1426c7): simulator
  and prover-check slices. Local.

### 13.1 Update (17 November 2026): commitment-tree re-key done
codex/pv-c56-20261115 is re-keyed and replayed against the CURRENT pin's emission (ea976ef67b6): "C56 REKEY OK" at
af721f32bf3, still LOCAL, NOT ON ORIGIN. Of 327 emitted declarations in the transitive closure of its 91 modules, all
327 are textually identical apart from the normalised source-directory prefix. The one non-identical caller,
prover.prove_from_semantics, gained a second prover-check call outside the consumed fragment. All 91 modules exit 0,
and all 329 axiom lists match the earlier ledger, with no proof text changed. Hypotheses: HostHashvReadsModelOracle,
PlatformWord64. Externals: aspis_prover.host_hashv, TryReserveError, Vec.try_reserve_exact. The section-13 entry's
caveat "pin 3df10 emission, re-key pending" is superseded by "current pin, local commit af721f32bf3, pending push".
