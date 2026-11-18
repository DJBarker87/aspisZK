# Round 122 — SeedGuess definition and honest-cache obstruction

Status: target not yet established.

Merged origin/future-version first: fetch and merge exit 0; merge
668f6b323cb59afe92a2ba964b5f9221761298ef, incoming
c296a18a50f0483e5fac9c64040055283c9f8542. Read the full parent AGENTS.md,
including security sections 1–8, Round55's thirteen obligations, Round121's
record, and the lead review/attempt-budget addendum at
RR-LEAN-ROUND21.md:7730–7748. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. New files only except the requested
Round122 append to RR-LEAN-20261116.md.

The ONE requested deliverable is not established. Item (1) is defined.
Item (3), read as an implication from CoinLawE3 and lazy sampling alone, has
an unconditioned counterexample: avoiding non-honest reads does not exclude
an earlier honest cache entry. The binding false-implication STOP applies to
that inference. This is NOT a counterexample to the pinned client's nonce
reservation discipline or to an experiment already proved to have globally
distinct new honest salt inputs. No such source refinement is claimed here.
Item (2)'s adaptive campaign bound is neither proved nor refuted by this
counterexample. It remains open; the counterexample satisfies that bound
with zero bad-event mass. No event was enlarged, no additional freshness
premise was installed, and no alternative ideal game was silently substituted.

## Exact claims and counterexample

AspisRR122SeedGuessDiagnostic.lean:18 defines SeedGuess as an existential
non-honest input read (adversary OR sampler) that equals an honest salt input.
The list includes all reads, irrespective of chronology, and the target list
includes all attempts, even later-aborted ones. Equality is input equality,
not output equality. `no_nonhonest_no_guess` (:23) proves that an entirely
honest read list cannot satisfy it.

Let N>=2. Two DIFFERENT attempts draw s,t independently uniformly in Fin N.
Their public salt-frame prefix is shared. Addresses are the seeds themselves,
an injective encoding of a fixed prefix followed by its seed. This does not
use a noninjective address map. Each attempt makes one honest salt read at
its seed-address. Initially the shared lazy oracle table is empty. There are
no adversary or sampler reads. `honestPair` (:33) is the actual memoized
Program, not an assumed law or a supplied conclusion. `realMass` (:36)
executes that program inside the two uniform means.

`pair_mass` (:46), directly from the lazy interpreter, states:

    lazyMean (honestPair s t) empty (indicator equalAnswers)
      = if s=t then 1 else 1/N.

If s=t, the second attempt reads the earlier honest cached answer. Otherwise
it reads a new uniform oracle cell. `real_mass` (:55) and `ideal_mass` (:71)
give the full unconditioned probabilities for equality of the two answers:

    real = 1/N + (1-1/N)/N = 2/N - 1/N^2,
    ideal independent salts = 1/N.

`hop_fails` (:76) proves ideal < real for N>=2.
`actual_width_hop_fails` (:85) instantiates N=2^Round121.seedWidth=2^256.
This is symbolic finite-sum reasoning, not enumeration of a 256-bit carrier.
`e3_at_both_cuts` (:91) has exactly Round121.CoinLawE3 at both cuts. The
second uniform mean is independent even of the first seed, so it also
satisfies independence from a smaller visible first-attempt history.
`honest_cache_not_fresh` (:98) proves the earlier honest table entry is not
none. `seedGuess_mass_zero` (:104) proves the bad event has probability zero.
Hence equality of run laws until SeedGuess would imply equality of these
unconditioned answer tests, contradicted by the strict inequality. This
obstruction does not involve conditioning on any salt history.

The round102 theorem `presample_cell` requires t i = none;
`presample_distinct` additionally requires Function.Injective address.
Neither requirement follows merely from no NON-HONEST read at i.
Reapplying either theorem with that missing requirement would be invalid.

Every full theorem statement, definition, binder and location is reproduced
in RR-LEAN-ROUND122-STATEMENTS.md. All are finite MODEL/local oracle-helper
results. None is a source-to-model refinement or a composed security theorem.

Hypotheses: `[NeZero N]` is the nonempty uniform finite carrier; `2<=N` is
only the strict inequality range, discharged at width256. s,t and x are
arbitrary finite values in the local lemmas. The list lemma quantifies over
arbitrary input/target lists. No nonce uniqueness, independent salt law,
coupling conclusion, mass bound, or source equivalence hypothesis is added.
CoinLawE3 satisfiers are concrete uniform kernels, not a conformance claim.

## Source audit and scope of the obstruction

Read-only `git show aee17fea8c4:crates/aspis-prover/src/state_only_entropy.rs`:

- lines349–357 /391–397 copy a 32-byte salt seed from raw entropy fills;
  w=256 is retained from Round121.
- lines359–368 /398–406 reject zero seed/field blocks and may abort. Uniform
  raw-fill kernels are not automatically returned accepted-seed kernels.
- lines602–619 reserve the public nonce before the pair-forest mask build;
  lines644–648 place the nonce, reserved context and salt seed in the returned
  reserved secrets. A shared, correctly transported reservation discipline
  could exclude the shared-prefix case in the intended campaign. E3 and the
  lazy sampling lemma alone do not prove that discipline.
- lines791–808 validate context, recompute the attempt binding, and hash the
  domain, binding, public nonce, tag, LE32 index and seed. Equal prefixes and
  equal seeds give equal input bytes. Different tags/indices/nonces must be
  used to establish distinctness, rather than inferred from non-honest
  avoidance. Repeated derivations of one logical coordinate must keep their
  cache semantics in both games; they are not new independent salts.

The diagnostic is a counterexample in the domain of the proposed generic
E3/lazy-oracle implication, NOT an execution refinement of this source. It
does not assert a source-valid same-nonce double reservation. Establishing
that every NEW honest coordinate has no prior honest definition is the
missing deterministic attachment needed before the stated hop can follow.
A minimal next deliverable is that source/operational distinct-coordinate
attachment, then an adaptive first-guess coupling using the exact read-origin
ledger and raw-fill rejection/abort semantics. Alternatively an extra
honest-input collision event requires an explicit change of statement; none
has been adopted here.

Budget remains A = H*R with R a parameter counting all seed draws relevant
to the hop, including aborted attempts. The lead addendum sets at most 8
prover attempts per request and 2 requests per session, i.e. 16*S_h prover
attempts; this record does not fold sessions into k. The source's
ENTROPY_RETRY_LIMIT=16 at line71 bounds a DIFFERENT, inner raw-fill rejection
loop. Do not silently identify raw-fill counts with prover-attempt counts.
No instantiation of the requested adaptive bound or of the wallet cap is
claimed by this diagnostic.

## Validation and receipts

All compile attempts target only AspisRR122SeedGuessDiagnostic.lean and use:

    FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh AspisRR122SeedGuessDiagnostic REV

The wrapper's exact Lean invocation is
`lean -j1 -M7000 -DElab.async=false -o ...olean.new ...lean`.
HOLD checked before every launch and again by the wrapper. One lane scope
at a time; MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0. Exact commands,
source hashes/revisions, expanded X20 LEAN_PATH, admission reservations,
stdout/stderr, limits, cgroup data and time output are retained in
RR-LEAN-ROUND122-RECEIPTS.json, from W/receipts/rr-r122-diagnostic-{1,2,3}/.
W=/home/dombarker/project-offloads/future-version-20261111.

| Attempt | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | ---: | ---: | ---: | ---: |
| rr-r122-diagnostic-1 | 3cf9e6d94fb | 1 | 0:03.14 | 4444144 | 0 |
| rr-r122-diagnostic-2 | 799dd069244 | 1 | 0:03.02 | 4443956 | 0 |
| rr-r122-diagnostic-3 | d5f7100fe99 | 0 | 0:03.70 | 4447852 | 0 |

Final source SHA256:
`d35d6ba60b54dddebcfe693d238e6c533176f4123be57c7c2735b4e3e56d1731`.
Final axioms: no_nonhonest_no_guess [propext, Quot.sound];
honest_cache_not_fresh [propext]; all seven other printed theorems
[propext, Classical.choice, Quot.sound]. No external emission axiom occurs.
Attempts1/2 failed on a local DecidableEq specialization when reusing the
round101 theorem; attempt3 instead proves the sums directly symbolically.
No raised limits, memory failure, large concrete normalization or unchanged
rerun. Failed-attempt diagnostics are preserved, not successful evidence.

X20 overlay p0/rr/objs-x20 first, followed by rebuild-x20 final path by
reference. No retired overlay, no object-tree copies, no Rust/emission edit.
Reused unchanged imported-module evidence; no complete regression, manifest,
Aeneas, Rust, SBF, runtime or reproducible-build suite was rerun. The final
Lean source has not changed since the successful compile. Landing review is
recorded separately in RR-LEAN-ROUND122-LANDING.json.

Out of scope: obligations11–13; joins(2)/(3); the endpoint; Rust conformance.
Obligation4 remains DONE at the accepted Round90 conditional authored-model
scope. Obligations10/12 do not receive the requested hop from this round.
Status: target not yet established.
