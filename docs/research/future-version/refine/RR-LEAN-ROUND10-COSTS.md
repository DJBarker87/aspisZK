# Source costs and label spaces

Scope: source reading and exact integer arithmetic; complete source-count refinement remains open. Original pin `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`. SHA256 inputs are in RR-LEAN-ROUND10-NUMERICS.json.

`L` contains three classes only:

| Class | Source leaf call | Hash at pinned client entry | Label space |
|---|---|---|---|
| C1 salted leaf | host_commitment.rs:390-396, private_leaf_hash_with_digest | SHA-256 | 2^256 |
| C2 salted leaf | same, other tag | SHA-256 | 2^256 |
| folded salted leaf | prover.rs:556-574 | SHA-256 | 2^256 |

All paths are under `crates/aspis-r1-cost-probe/src/`. RealR1_client.rs:62-69 selects prover::HostSha256; prover.rs:812-821 implements Digest32 with aspis_prover::host_hashv. The generic Digest32 entry alone does not specify SHA-256. Binary parents (multiproof.rs:45-50) use that same hash, are ordinary defined-input reads, and are excluded from the undefined-leaf inventory. All three trees have 2^18 leaves; L=786432*Q_P, or 6291456*Q_P for eight internal attempts.

Poseidon2 relation/state digests are not these ghost leaf labels. A canonical eight-M31-limb digest has space `(2^31-1)^8`, approximately 2^247.9999999946, and must use that denominator if later added as a target class. A SHA-256 leaf containing Poseidon2 values is still a SHA-256 output. Collision/preimage envelopes here model SHA-256 as a uniform oracle; they are not computational statements proved about SHA-256.

The privacy note `/Users/dominic/aspis-streamb-infra/SIM-CONFORMANCE.md:245-294` (reported provenance cd7ed5fbd0d, source-reading pin ea976ef67b6) gives reached counts, not full-call scalar maxima:

```
c_Real = f+b+d+l+j+s+A+C+V+z
c_S    = f+b+d+k+j+s+A+C+V+z
producer Real = 12*n+118+b
producer ghost skeleton = 9*n+118+b+k
n=262144; b=B_M+B_D; k<=66 for the published attempt only
certificate continuation adds 21; z is still unspecified public finish work
```

The note explicitly leaves the provider, full read association and PublicFinishLaw open. Its skeleton is not a constructed source S. Its five model files are not imported here. The readable note is hash-pinned in the numerical record; its git provenance is reported by the note/lead, not independently revalidated in this round.

Independent original-pin source checks: prover.rs:290-325 derives mask/D material, then C1/C2 salts; :402-418 derives n salts per tag; :447-449 constructs all folded salts/leaves/parents. state_only_hiding.rs:765-790 documents and executes the four mask samplers. Let Cmask be the number of requested C1 mask cells; this is a layout-dependent input count, not presumed 16*1024 without a layout theorem. The mask expander requests at most Cmask+10*1024+4*1024+4*1024 M31 samples. state_only_entropy.rs:875-896 requests another 4*1024 M31 samples for D. Each M31 sampler consumes at most 16 words; each refill gives eight words (hiding.rs:660-679; entropy.rs:1021-1037). Starting with empty blocks gives the safe maximum

```
b_P_max <= ceil(16*(Cmask+18432)/8)+ceil(16*4096/8)
        = 2*Cmask+45056.
```

This is a worst-case source-reading bound, including overwritten draws and sample-exhausted prefixes, not an expected refill count. It is not a Lean source-cost theorem. Source array/layout validity is still required to bound Cmask uniformly. Ghost seeded/provider work cannot silently be assigned the same maximum until its implementation is supplied.

Define c_P and c_S as SUPREMA of all charged source digest operations per whole proving/simulator call, over valid inputs and every reached success/rejection/error path. Count repeated reads, materializations, all eight attempts and final packing/checks. A source-count proof may conservatively use

```
c_P <= f_P_max + 8*(12*n+139+b_P_max+z_P_max)
c_S <= f_S_max + 8*( 9*n+139+b_S_max+z_S_max) + 66
c = c_P+c_S
B = Q_H+Q_P*c.
```

Here f covers one-time operations outside these per-attempt skeletons, including native reservation hashes if the game counts them. z must include actual public preparation/verification, provider oracle work, and any additional completion/materialization work not already in the skeleton. The +66 is conservative for the only published attempt, provided the named S2+ opening bound and no definitions on rejected attempts are instantiated. An implementation that materializes unopened leaves must count them separately, rather than use 66.

OPEN: finite source maxima f_P_max, z_P_max, Cmask, and the corresponding actual S/provider maxima b_S_max, f_S_max, z_S_max. Consequently there is no certified scalar value of c_P or c_S available from the cited note. This is the unresolved part of review item (3), not permission to substitute fixture costs or set z=0. The round-10 table retains c explicitly. Observed proving calls Q_P are free attacker observations and are never folded into adversary work Q_H. B is a combined-algorithm oracle budget solely for KS.
