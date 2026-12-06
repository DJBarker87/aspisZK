# Owner decisions, 17 November 2026

Status: target not yet established. Decision record by the one-transaction lead (zk-73). Nothing here is a proof.

The owner answered four questions directly in the lead's session. Verbatim: "1 a 2 b 3yes 4 do whatever zcash, starnet
etc do, ie what are the commonly defined standards". The questions were put in plain terms just before. A fifth
question, about worker capacity after the Codex usage limit, lapsed when the owner reported "codex is back".

Also recorded: a direction the owner gave the privacy lead (zk-72) on 17 November, which zk-72 relayed: "privacy
proof first, redirect resistance later". Following it, the soundness lead (zk-11) parked RR-LEAN after round 35
(future-version 96dc298f25f), with a recorded resume point.

## 1. Pool signing with a caller-supplied bump: option A

The Pool signs one path with an authority bump supplied by the caller, where it should derive or check the canonical
bump itself (pair_forest.rs 2696-2704 at the pin). Every recorded source leaves this path unreachable. The devnet
program has one deployment ever, and its bytes equal the recorded Pool ELF. Its upgrade authority is still held
(lead-pin-checks/pool-deploy-history-20261116, future-version 8340ed6fa3e).

Decision: option A.
- The path is hardened at the next on-chain change, so the Pool derives or checks the canonical bump itself. No
  on-chain change is made for this alone.
- Before mainnet, either the Pool program is made non-upgradeable, or the upgrade-key holder is named as a trust row.
  Mainnet is not approved, and this decision does not approve it.
- Until the change, PoolUpgradeAuthority stays a trust row. PoolHistoryCanonical is discharged for devnet to date.

## 2. Redirect resistance: option B, build the production wallet now

No production wallet exists at the pin. HW-SPEC.md specifies an honest wallet.

Decision: option B. The production wallet is built now.
- HW-SPEC.md becomes the wallet's requirements. When redirect resistance is resumed, it is proved against the
  production wallet's code, not against the specification alone.
- The wallet is client code on aspis-next. The on-chain programs do not change. It lands through a client-only pin
  move under ASPIS-PIN-RULES.
- The one-transaction lead runs the build as a lead lane. The privacy lead reviews key and note generation, nonce
  keys, the nonce ledger and the entropy provider (HW-SPEC K1-K8, E1', E2 and E3).
- This fits the direction "privacy proof first, redirect resistance later". The wallet build goes ahead now, while
  redirect-resistance proof work (RR-LEAN and the simulator) stays parked. Every soundness report still states
  "redirect resistance of observed proofs: not established".

## 3. The privacy lead's proof branches may be pushed

Decision: yes. zk-72 may push its privacy proof branches, including slice-2 (e70b8c78a209), to the public origin. The
public-repository rules are unchanged. HW-SPEC section 9 cites slice-2 only from the pushed commit, once it has been
replayed there.

## 4. Campaign accounting (D4): the commonly used definition of bits of security

The owner directed: use the commonly defined standard, as Zcash, Starknet and similar systems do.

**What the standard is.** StarkWare's published STARK security analysis states two forms. The strict form bounds the
soundness error e(t) for every running time t up to 2^λ. The form it adopts, which is also the common one, is "for
any t, it holds that t/e(t) ≥ 2^λ", with "time t ... measured as the number of hash invocations" (Starknet, "Safe and
Sound: a deep dive into STARK security", 2023). The Ethereum Foundation's zkEVM security target, "Shipping an L1
zkEVM #2: The Security Foundations" (18 December 2025), counts only provable security toward its bit targets. Bounds
that rest on unproven conjectures do not count. Its milestones are 100-bit provable security by May 2026 and 128-bit by
the end of 2026.

The lead found no published definition from Zcash. Zcash's proof-system security is stated through its underlying
assumptions, again per proof. Starknet's prover parameters add proof-of-work grinding bits on top of the
cryptographic bits.

None of these sources states a bound for a campaign of many separately submitted proofs. Every one is a per-proof
definition.

**What the contract adopts.** Bits of security are measured as t/ε(t) ≥ 2^100 for every attacker running time t.
- t counts the attacker's hash (random-oracle) invocations plus one step for each proof it submits, so t ≥ 1.
- Only provable bounds count. No conjectured proximity or decoding bounds are used.
- No proof-of-work or grinding credit is used. This is stricter than Starknet's stated parameters and matches the
  Ethereum Foundation's "provable" requirement. AGENTS.md section 1 already forbids grinding credits.
- The target stays 100 bits.

**How this applies.**
- Per proof, the standard is met by the proved per-query figure: rhs_per_query in AspisNumeric.lean gives rhs Q ≤
  (Q+1)/2^100 for Q ≤ 2^150, where Q is the attacker's hash queries and the +1 is the submitted proof. This holds
  under the Rust-level theorem's remaining named parameters (ASPIS-PIN-RECORD), and it is not yet an end-to-end
  release claim.
- For campaigns, the same unit applies. A campaign of k submissions with Q_tot hash queries in total has t = Q_tot +
  k. The 100-bit claim for campaigns is a success probability of at most (Q_tot + k)/2^100.
- That is not a new, expensive "attempt" unit (AGENTS.md section 2). It is the smallest unit the standard allows: one
  step per submission.
- The per-submission margin is proved. A submission with no hash queries costs at most rhs 0 < 0.151·2^-100, about
  2^-102.7 (rhs_zero_lt), and each attacker query costs at most capMax ≤ 2^-105 (capMax_le).

**Still owed.** The campaign theorem itself is owed: k separate verifications sharing one oracle, with success
probability at most (Q_tot + k)/2^100. The per-proof theorem and the per-verification charge are proved. Composing
them over a campaign is not.

## Sources

- https://www.starknet.io/blog/safe-and-sound-a-deep-dive-into-stark-security/
- https://blog.ethereum.org/2025/12/18/zkevm-security-foundations
- https://l2beat.com/zk-catalog/stwo (S-two parameters: 96 bits of cryptographic security plus 30 bits of
  proof-of-work grinding)

## 5. A proof lane for Pool state properties (relayed by the privacy lead, 17 November)

The owner was asked whether to open one Stream A "STATE" proof lane for double-spend prevention and vault
conservation, with deposit correctness after it. The answer, relayed by zk-72, was "yes". All three are tested today
but not proved. They are needed before any mainnet claim, and are not needed for the 100-bit soundness claim as it is
scoped now. The lead's estimates are 6-10 rounds for double-spend prevention, 3-6 for vault conservation and 3-5 for
deposit correctness.

The decision opens the lane only. Every new trust row it needs still goes to the owner for adoption in the usual way.
The first expected row is runtime persistence of account state between transactions. The owner's direction on Codex
usage applies: one deliverable per pass, with the effort level matched to the job.

## 6. New assumptions for the payout and nullifier lanes (given to the soundness lead, 17 November)

The owner answered the soundness lead (zk-11) directly. zk-11 relayed the answer verbatim: "i think given poseidon2 is
external that is fair as quoted. i agree with a and b, and consider c later". The questions had been put in plain
terms just before.

- NULLIFIER-BIND-1 is ADOPTED as a named cryptographic assumption: collision resistance of the pinned Poseidon2-M31
  sponge at the owner-key and note-commitment instances, at the quoted level. The parameters are Plonky3
  p3-mersenne-31 0.6.1, width 16, rate 8, capacity 8, alpha 5, R_F 8, R_P 14, with 8-limb outputs, so generic
  collision costs about 2^124. The owner treats Poseidon2 as external. This adds a hash assumption to the contract,
  alongside SHA-256's role in the soundness bound.
- SPL-LEGACY-EXEC21 is ADOPTED as a trust row: an SPL Token debit, including burn and close, needs the owner's or the
  delegate's signature. When there is no close authority, closing falls back to the owner.
- RUNTIME-CUSTODY21 is ADOPTED as a trust row: PDA signatures come only from the owning program.
- POOL-VAULT-CONFIG21 is DEFERRED ("consider c later"). It stays a named requirement, to be proved from the Pool
  source (the vault's authority is the PDA, with no delegate and no close authority). It is not a trust row.

Still pending with the owner:
- the eight client std rows of the 17 November pin (wording);
- the STATE lane's runtime row that account state persists between transactions (wording to come with STATE round 2).

## 7. Checkpoint fix, zero-value change, client std rows and the runtime row (answered in the lead's session, 17 November)

Verbatim: "yes to all". The open questions put just before, with the lead's recommendation yes on each, were:
- **On-chain change now (approved).** The Pool's checkpoint (AS8C) runs out of the 1,400,000 compute-unit limit once
  three or more lanes are occupied (lead-pin-checks/checkpoint-cu-20261117). The checkpoint will decode lanes with the
  Pool-owned-invariant codec, as the deposit's repeated stored-root check was removed in round 2g. The Pool signing path
  with the caller-supplied bump is hardened in the same change (item 1A of 17 November: "at the next on-chain change").
  Full Pool round gates follow, then a new Pool emission, the soundness lead's reach check against landed Lean, and a
  devnet upgrade of the Pool, whose upgrade authority is held. Mainnet is not approved.
- **Zero-value change notes (approved).** The witness compiler may produce a value-0 change output, so a note can be
  withdrawn in full and a value-1 note is no longer stranded. Value-0 RECIPIENT outputs stay refused. This is a
  client-only pin move; the privacy lead builds the candidate.
- **The eight client std rows of the 17 November pin (adopted)**, in the wording of
  evidence/pv-cand2-20261117/client-new-rows.md.
- **RuntimeFaithful31 (adopted)**, the single runtime row (P1-ACC round 31, contracts/RuntimeFaithful31.lean). After a
  committed successful root, every account equals the ordered fold of the combined logged calls and writes over its
  entry state, and nothing else changes. It replaces Occurrence25, children28/30 and WriteOccurrence29, and includes the
  STATE persistence row. The lead put it in plain terms in the same message, with the recommendation yes.
  The soundness lead had also put RuntimeFaithful31 to the owner in its own session, with options A (the precise form
  of the already-adopted runtime trust; recommended), B and C. No answer was given there; this "yes to all" is the
  answer of record. The owner later answered there as well, verbatim: "A". Classification: RuntimeFaithful31 is the
  precise form of the already-adopted runtime trust class (SPL-LEGACY-EXEC21 / RUNTIME-CUSTODY21), an instance of that
  class and not a new kind of trust.

## 8. Completeness staffed in three pieces (relayed by the privacy lead, 17 November around 16:40 UTC)

The owner asked "why are we not working on completeness". The privacy lead relayed the answer to its proposal,
verbatim: "yes". The proposal, as quoted by the privacy lead:

"Staff completeness as three pieces, none taking budget from the STATE lane's double-spend proof or the Pool link:
(1) honest prover's self-checks never fail; refusal-rate bound: zk-72, running now, third fact after the client
candidate lands, 3-4 jobs. (2) On-chain liveness: shape proof plus exhaustive measured table: zk-73, after the
double-spend theorem, alongside vault conservation, before deposit correctness, 4-7 rounds. (3) Verifier accepts every
honest proof (model level): zk-11, fifth lane on its freeing slot, first deliverable is the statement against zk-72's
prover model, 8-15 rounds."

Piece (2) is the lead's, with this approach:
- (a) a Lean proof from the emitted Pool source that each handler's work depends only on a finite state shape (lanes
  occupied, page fill, tree level);
- (b) every shape class measured on the Pool ELF in a local validator, on the new ELF once POOL-R3A lands (changed
  bytes, so not a rerun).
CU itself stays measured, because there is no proved BPF cost model; (a) is what makes the measurement exhaustive.
Known liveness breaks so far:
- the checkpoint at three or more occupied lanes (being fixed in POOL-R3A);
- the stranded value-1 note (being fixed by zero-value change);
- history pages need the keeper;
- the deposit at page rollover uses 96.5% of the limit.
Any new trust row, and any change to the contract's wording that completeness brings, still goes to the owner.
