Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
**The terminal-arm target is proved on the new secret-tape campaign, including its honest-tape average. General END blindness is NOT proved.**
This is a partial delivery: (1) is established; the terminal-arm bound and fixed/averaged END substitutions are established by a direct fixture argument. The requested derivation of that bound from campaign blindness is not established.

All results are MODEL results. No earlier theorem or premise is changed. Complete theorem statements and repository-relative locations are in [RR-LEAN-ROUND168-STATEMENTS.md](RR-LEAN-ROUND168-STATEMENTS.md). The source family is new; the only change to an existing record is the requested Round 168 append to RR-LEAN-20261116.md.

## Secret honest coins and the same campaign

AspisRR168Coins.lean defines SeedTape = Fin 2 -> State, coinCount = card SeedTape, and decodeCoins, an equivalence from Fin coinCount to SeedTape. The mean over honest coins is exactly the uniform product mean over the two private call seeds (coins_law). Each coordinate has the uniform State law (seed_uniform), and card State = 2^256 (seed_card). expand uses coordinates 0 and 1 for the campaign's two calls. It is not a construction for more calls.

sample and code are fixed functions whose private coin INPUT selects this tape. The public adversary is Fixed.adv f and has no tape argument. The complete 256-bit seeds are used, including zero. They are not constants embedded in that fixed code. The honest code's reply remains the existing proofInput publication parameterized by its tree root; no seed field is added. Private oracle logs and the private run remain internal execution data.

The derivation input is the existing privateTag 6 followed by the existing 32-byte call/leaf coordinate encoding, 32 seed bytes, a 32-byte fixed poolBinding, and padding to 138 bytes. **The pool-binding slot is included and equals State zero in this fixture.** This does not identify it with the client's dynamically derived binding, nor establish byte-for-byte source refinement. The coordinate retains call identity independently of the seed, so repeated seeds do not alias different call/leaf coordinates. derive_frame, derive_injective and address_injective prove this for every tape, without a distinct-seeds hypothesis.

The Fixed namespace is the explicit private-tape specialization used to prove the execution lemmas. The actual public-code family is Round168.code, with private coins passed through the existing honest tape interface. campaign_eq is an equality of the COMPLETE VisitTrace experiments, not only acceptance decisions. It retains sampler and honest queries, both private runs, cache writes, adversary input, terminal verifier and output.

The campaign retains two complete height-18 C1 calls, attempts 0 and 1, two openings in each, and all 524288 saved leaves. source_calls proves the saves, completion markers and opening counts on the same experiment. The new-statement submission is unchanged: Round158.acceptedInput D. positive_acceptance retains the lower bound

```text
delta = (1/256^32)^1574126 > 0
```

for both acceptance and reused acceptance, for EVERY honest tape. average_positive_acceptance proves strict positivity after the private coin draw. The accepting oracle is reused symbolically through the arbitrary-salt core_zero lemma; no large concrete tree is evaluated.

## Current premise list, audited against the named consumer

current_premises in AspisRR168Operational.lean states the entire CURRENT premise conjunction on T coins D. Its structural facts are proved for the fixed honest-code function:

- ChronologicalProviderFixed coinCount (cellCount 18 + 75) code: provider.
- ConditionalTableLawFixed (Round47.simulator runs) coinCount code: conditionalLaw. runs is the symbolic uniform mixture of the private-tape execution laws; mix_score and mix_law derive normalization and the joint law.
- SourceOpeningBudget code: sourceBudget.
- HonestRunsClassified code on every oracle: honest, using the same trace identity and the unchanged honest-source classification helpers.
- First-read budget Q = 1574126: budget.
- hashCalls <= 1: hashBudget.
- samplerReads = Q_S = 524290: samplerTotal.
- TerminalMissingTarget: first discharged with epsilon 1 in current_premises, then strengthened below.
- FreshSaltInventory T 524288 (address coins) Fixed.coord: fresh_inventory, including injectivity, every saved coordinate's actual oracle salt, and its logged derivation read.
- OutsideTarget: epsilon 1 is a satisfiability witness in current_premises. The final bounds retain the original named outside target with its arbitrary epsilon.

There is no new premise on submitted bytes, parsed leaves, issued query addresses or an adversary's continuation. The fixture chooses one adversary, as a satisfier must; none of these results is promoted to a statement that all adversaries use it. The consumer's generic accepted-reuse and collision arguments are reused unchanged.

## Salt transport, seed decoder, and corrected stopping

adaptive_law is round166's complete-observation equality on this NEW END experiment, for each tape. It pre-samples the oracle at the secret-dependent distinct derivation addresses and then at the salt-dependent leaf addresses. The noninjective salt branch remains present. salt_tape_law commutes the independent tape and salt means; it is not an assumption of a salt distribution.

actual_leaf_address identifies every actual salted leaf input under the complete staged oracle with its second-stage leafAddress. derivation_leaf_separate proves disjointness by lengths 138 and 514. Together these give the new campaign's exact two-stage transport and actual address attachment. Round160.salt_log_law and round166's noninjective_salt_bound are reused, with the new derivation inventory proved here.

seedCandidate reads the seed's 32-byte slot. derive_seed proves its exact value on every derivation input. derivation_is_seed_guess therefore covers ANY such input by one of the TWO private seed coordinates. reference_derivation_bound proves

```text
Pr[any derivation input in a seed-independent reference suffix] <= 2*Q/2^256.
```

The loss is per call, not per leaf. This theorem counts all issued inputs, including cached and verifier inputs. It proves a reference law; it is not yet the derivation-touch law on the actual END suffix after publication.

The stopping rule retained here is round167's first label-window OR decoded seed candidate, covering label-bearing parent writes as well as leaf writes. honest_boundary_blindness retains equality of every stopped observable under the explicit finite honest-write address condition. HonestWriteShape is a Prop solely about those raw honest writes and their private inputs. The public suffix is arbitrary and fixed at that boundary. No condition asks it to avoid any input.

**Membership of this concrete END campaign in that boundary representation is NOT proved.** In particular, fixed public p/base cannot be inferred from adaptive_law: the published roots and other retained cache entries still depend on the staged oracle. A change of variables or explicit honest-code factorization covering that publication is required. The saved-coordinate/address result is not itself a census of all eligible unshown labels after fixing the value-based KnownLabel union.

## Terminal arm and END, with the explicit epsilon

terminal_gate proves that the new campaign's terminal arm implies its existing probe answer is zero. terminal_mass pre-samples that ONE oracle cell and proves, on the exact consumer experiment,

```text
mass(T coins D, TerminalArm D) <= 1/2^256.
```

This is a new direct fixture bound. It does not use or assert publication blindness, and does not pay the collision estimate to prove the terminal bound.

terminalEps_formula gives

```text
eps168(B,C_H,k,Q)
  = 64*(C_H + k*C_V)*B/2^256
    + 2*Q/2^256
    + C(524288,2)/2^256,
C_V = 2276439.
```

terminal_target and average_terminal_target substitute eps168(524288,0,1,1574126), and terminal_eps_lt_one proves it below 1. The comparison follows from the direct gate bound. C_H = 0 is ONLY a scalar comparison parameter; no work-ledger attachment or zero-work claim is made. The three displayed summands occur once each. The noninjective-salt term inside this epsilon is distinct from the consumer's duplicate-leaf charge.

END and average_END instantiate the unchanged current consumer, respectively for each honest tape and after the honest coin draw. The fixed version is

```text
OutsideTarget (T coins D) D eps_outside ->
weakMass(erase(T coins D)) <= mass(FreshKS)
  + 525402*C(264,22)/C(262144,22)
  + eps168(524288,0,1,1574126)
  + 6*1574126^2/256^32
  + C(524288,2)/256^32
  + eps_outside.
```

average_END uses AverageOutsideTarget on exactly the same outer private-tape mean, rather than pointwise outside assumptions. Its FreshKS term is averaged likewise. All other premises, including the fresh-salt inventory, are discharged. OutsideTarget is the sole remaining Prop hypothesis of END; AverageOutsideTarget is the sole remaining Prop hypothesis of average_END. D, honest/extractor tapes and eps_outside are parameters. No general unrestricted-campaign terminal target or END blindness theorem is asserted.

## Hypotheses and exact stopping point

The concrete current_premises, source_calls, positive acceptance, terminal target and coin/salt law statements have no additional Prop hypotheses. Leaf-map helpers assume injectivity of the explicitly sampled salt vector only on the good branch; the bad branch is retained and has round166's separate birthday estimate. Generic frame/coordinate helpers assume the displayed call and position ranges. Generic tree helpers use TableAgrees for an evaluated history and the displayed saved/event witnesses. Generic mass helpers use their displayed deterministic event inclusions or read budgets. These are mathematical helper preconditions, not undischarged premises of the concrete END corollaries.

The reference seed bound assumes a fixed public program/cache and the displayed issued-input work bound. The boundary helper assumes that every additional honest write address lies in its declared danger set. These hypotheses constrain the reference representation and honest writes; they do not constrain an adversary's chosen bytes. They are not claimed to hold for the full END publication/cache, and no probability estimate or terminal target is hidden in a new field.

Exact stopping point: (1) the new fixed-code secret-tape satisfier and the complete current premise conjunction are proved; (2) the terminal target is proved directly and the corrected reference decoder/transport results are proved, but **blindness for THIS campaign remains open**; (3) fixed and averaged END substitutions are proved for this campaign, but the requested general honest-code-only END factorization is not supplied. The next deliverable is the publication/cache change-of-variables proof on the staged END law, including the KnownLabel eligible-label census and all label-bearing honest writes. The present result does not discharge that general obligation by renaming it.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure. Honest-source, wallet, dynamic pool-binding and simulator-to-real attachments remain open.

## Evidence

[RR-LEAN-ROUND168-RECEIPTS.json](RR-LEAN-ROUND168-RECEIPTS.json) records 26 distinct capped X20 attempts: 16 exact-source modules, one combined audit, and nine failed changed-source attempts. The combined audit rr-r168-audit-1 at revision 928b7d5d8149a6ff2b9a62795a0b3a619c1d1c29 exits 0 in 1.47 seconds, peak RSS 4466576 KiB, swap 0. Its 106 theorem axiom sets contain only propext, Classical.choice and Quot.sound. Maximum RSS over all attempts is 6197592 KiB; every swap measurement is zero. Every launch checks HOLD and uses one capped scope, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.

Failed attempts: derivation-1/2, coins-1, witness-1, transport-1/2 and terminal-1/2/3, each prefixed rr-r168-. Replacements fix bounded list projections, mixture sums, attribute syntax, explicit branch comparisons, opaque-expression unfolding, and scalar casts/normalization. The recursion-depth findings were replaced by symbolic maps and named scalar identities, with no raised limits. No memory, swap or timeout termination occurred. No unchanged compile was repeated; no package-wide replay was run.

Reused evidence: round133's window and compression kernels; round153's consumer visibility and event directions; round160's derived salt law and duplicate bound; round163's generic arbitrary-salt source/tree helpers; round165's current fixed and averaged terminal-only consumers; round166's adaptive law and exceptional-salt bound; round167's corrected stopped observable and reference kernels. This round does not reuse round163's fixed public derivation map as a secret-address argument.

The ordered path-list artifact [RR-LEAN-ROUND168-LEAN-PATH.txt](RR-LEAN-ROUND168-LEAN-PATH.txt) has sha256 d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0. The combined audit source sha256 is 0d4c74241513f82f7f1b997eda960397fb2c0b914997389871f8151d9a692c4e. Every receipt states its exact source revision/hash, resource measurements, path-list hash and relative ordered LEAN_PATH.

origin/future-version was merged first at 3a755d4741d5. Mac free space was checked before every commit, including the merge, and remained above 5 GiB. Sources were committed before compilation.

landing check exits 0

Status: target not yet established.
