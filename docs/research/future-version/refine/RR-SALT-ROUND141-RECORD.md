# RR-SALT round 141

Proved a small acceptance-interface transport lemma, classified the fresh-seed redraw, and extended the rejection inventory. The complete G1 scope, corrected ordered execution, domain separation and actual swap invariance are open. Pairing, A1, Y2, X2, D0, A2, A3, X4, the terminal bound and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model helper and source inspection advance RR obligation 15 toward obligation 13; neither is a source refinement or a composed security theorem.

## Seed redraw and terminal failure

At source pin `c88da9f6fbd` the spend chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `RealR1_publication.rs:139-145,116-125,104-108,51-61` → `prover.rs:916-926,949-966` → `PublicationSecrets::attempt_secrets` (`RealR1_publication.rs:37-45`) → `crates/aspis-prover/src/state_only_entropy.rs:383-406`. The generator draws 64 fresh bytes for the two private blocks, returning only when both are nonzero. A failing draw is discarded and redrawn; it does not expose the returned seed. Under independent uniform draws, conditional on success the returned seed is uniform over the nonzero 32-byte values. This is the lead's refined classification of the round 140 finding, not a new noninterference theorem.

`ENTROPY_RETRY_LIMIT` is 16 (`state_only_entropy.rs:71`). For a nonzero public nonce and independent uniform draws, the chance of exhausting the 16 draws is at most `(2 / 2^256)^16` per entered attempt, by a union bound per draw and independence across draws. The source also returns `RepeatedZeroBlock` immediately for a zero public nonce (`:387-388`), and an OS failure is a separate error; neither is covered by this bound. The publication provider maps these errors to `Error::Entropy` (`RealR1_publication.rs:42-45`), and `retry_attempt` propagates provider failure at `prover.rs:960`, rather than retrying it.

The RR `genR3` END experiment has no named terminal entropy-failure arm: `AspisRRSalt3Run.lean:138-143` always returns `fixedPublic` after `loopR`, and `AspisRRSalt11Code.lean:167-190` handles attempt exhaustion, not provider entropy failure. The privacy lane's `environment31` is not thereby an arm of this experiment. The entropy exhaustion event must be added as a named negligible term or represented by a proved transport to an explicit terminal arm; neither is done here.

The pinned seed-name search found the source reader just classified and derivation readers, along with constructors, moves, and test references. On the spend chain above, `prover.rs:246-258,282-293,321,411-420,1057-1059` reaches `derive_pool_v1_leaf_salt_with_digest` at `state_only_entropy.rs:791-808`, which hashes the seed at line 807. The pool mask-material reservation moves the seed at `state_only_entropy.rs:602-648`; it reserves the nonce at line 618. The other derivation readers at lines 700, 724 and 747 are profile/spend variants, and the construction zero checks at lines 299, 317 and 335 and the alternate generator at lines 347-368 are not evidence of further readers on this publication chain. The search and call-site inspection do not establish source-to-model correspondence.

## H1: rejection exits

All rows use the spend chain above through `prover.rs:963` → `prove_masked_attempt_timed_with_digest` (`:246-258`) → `prove_masked_with_attempt` (`:282-334`). These are source classifications, not a proof of complete data independence. The production publication entry supplies `CoreCheck` (`RealR1_publication.rs:58-61`); generic `AttemptCheck` may behave differently. The direct exit search and the relevant callees were inspected; indirect error propagation still requires a complete call-graph audit.

| Exit and path after the attempt | Read and classification |
|---|---|
| `:293,299 → mask_error :388-392` | (a) Mask sample exhaustion; field-mask entropy and private expander outputs, before the salt/tree transcript. `state_only_entropy.rs:602-632,636-641` builds material and its source seed. |
| `:325 → semantic_error :395-402` | (b) `ActivePole` includes scanner output computed from transcript challenges and `compiled.trace` (`host_semantic.rs:1615-1624,503-524`); `EqualCirclePoints` compares two transcript-derived points (`host_semantic.rs:395-402`). Trace data is also an input; this is not a public-challenges-only classification. The early mask rank and guard check uses challenge points (`prover.rs:1405-1411`). |
| `:465 → query_error :405-408` | (b) Transcript query-generation failure, from the transcript and its input bytes. |
| `:465 → trace_guard :1641-1645` | (b) Challenge-derived weights and query indices; `guard_covered` decides coverage. |
| `:465 → trace_guard :1644 → guard_query_columns :1677-1687 → guard_query_column :1689-1690` | (b) Query-derived index fails `InitialIndex::new`; this additional direct rejection is not listed separately in round 139. |
| `:466 → guard4::check → semantic_error :400` | (b) Weights, challenge scalars and query indices; the failing guard is mapped via `ActivePole`. |
| `:468-471 → public_check :719-728` | (b) `check.accepted(challenges)` at `:728` uses the challenge bundle. The forced verdict at `:725` is test-only and reads the C1 root via the hook; it is OTHER for production classification. |
| `:294-295 → mask_error :390` | OTHER: test-only forced mask exhaustion keyed by nonce. |

`Error::Rejected` triggers another attempt only at `prover.rs:963-966`; other errors abort. This inventory does not establish that every nested callee cannot return `Rejected` through `?`.

## H2: G1 scope

The 23-entry table in round 139 remains partial. The direct search now finds 203 RR-SALT Lean files containing at least one of `sampleR`, `loopR`, `loopLog`, `accIdx`, `nAttempts`, `callCodeR3`, `genR3`, or `R3Data`; this is a lexical candidate count, not a declaration-level dependency count. Each candidate needs inspection for corrected-run statement, proof, reusable generic helper, or unchanged result. An exhaustive classification and counts are not delivered.

## H3: focused model helper

`AspisRRSalt141Acceptance.lean:13` defines `attemptVerdict`, with an early outcome and a later check that can use both private and public/scanner observations. `none` is terminal, `some false` rejects, and `some true` runs the later check. This is an abstract interface, not an implementation of ordered oracle reads, an entropy law, or the full prover. It does not constrain adversary submissions or queries.

Full statements, with all hypotheses:

```lean
theorem early_terminal {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p : Private) (q : Public)
    (h : early p = none) : attemptVerdict early check p q = .terminal

theorem early_rejected {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p : Private) (q : Public)
    (h : early p = some false) : attemptVerdict early check p q = .rejected

theorem verdict_transport {Private Public : Type} (early : Private → Option Bool)
    (check : Private → Public → Bool) (p p' : Private) (q q' : Public)
    (he : early p = early p') (hc : check p q = check p' q') :
    attemptVerdict early check p q = attemptVerdict early check p' q'
```

The first two statements are at lines 20 and 25; the transport is at line 32. Their hypotheses explicitly describe the early outcome or equality of the two early and later outcomes. They are model equalities and do not prove those equalities for coupled executions. The axioms outputs are `propext` for each of the first two, and `propext, Quot.sound` for transport. The compile receipt records the X20 path and resource evidence. Round 130's existing challenge separation is reused as a prior model result only; it has not been connected to this interface or the corrected run.

Next: complete G1, build the per-attempt ordered execution preserving private expander reads, transcript/scanner inputs and terminal error, then prove its actual domain separation and swap transport. Only then pair stages and address H4. No salt-guess mass, birthday charge or END bound is asserted in this round.

Landing check exits 0.

Status: target not yet established.
