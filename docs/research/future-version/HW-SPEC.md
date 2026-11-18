# HW-SPEC: honest-wallet specification for redirect resistance (DRAFT v0, 16 November 2026)

Status: draft, for review by the one-tx lead and the privacy lead. Nothing proved. It is referenced by
ONE-TRANSACTION-GAME.md section 12.6. RR_honest is proved against this specification until a production wallet
exists. Before any release claim covers redirect resistance, the production wallet's conformance to it is checked
against its source. Items marked OPEN need a decision or a figure before the spec is frozen.

## 1. Key and note generation

- K1. The nullifier key and every note salt are each generated independently from the operating-system CSPRNG
  (getrandom or equivalent), fresh per note. No seed, counter, derivation from other secrets, or reuse across notes.
- K2. Each field is a canonical digest of eight M31 limbs. Each limb is sampled UNIFORMLY on [0, p), p = 2^31 − 1, by
  rejection sampling from 31-bit OS draws. The 30-bit masking in the test tool create_live_operation_secrets.rs:14-23
  is NOT conforming: it gives 240 bits per field and a non-uniform limb law. Entropy per field: 8 · log2(p) ≈ 248.0
  bits.
- K3. No selection, filtering or retry conditioned on any value derived from the secrets (lane, commitment,
  nullifier). The test tool's same-lane selection is NOT conforming.
- K4. The owner key is derived as the protocol defines (derive_owner_key of the nullifier key). Owner keys are SHARED
  with counterparties (a payer needs the recipient's owner key to create their note), so εWH treats owner_key as
  ADVERSARY-KNOWN. Witness hardness of the nullifier key therefore rests on the one-wayness of derive_owner_key, which
  must be derived (in the random-oracle model, from the actual derivation) and not assumed. Value and asset are the
  payment's; they are not secrets for εWH.
- K5. Secrets never leave the wallet in the clear. Secret-derived values published are exactly: the public
  statement's commitments and nullifier, and the ENCRYPTED NOTE PAYLOAD of K6. No note-generation metadata (selection
  counts, lanes) is published.
- K6. Encrypted note payloads. Deposits and transfers broadcast encrypted_note_payload, which carries the recipient's
  note opening (owner key, value, asset, salt). Scheme at the pin: RFC 9180 HPKE base mode, DHKEM(X25519,
  HKDF-SHA256), HKDF-SHA256, ChaCha20-Poly1305, with info string
  "aspis:pool-v1:note-envelope:hpke-base:x25519-hkdf-sha256:chacha20poly1305:v1"
  (crates/aspis-pool-wallet-v1/src/lib.rs:5, 87-101, 211, 505-528), sealed to the recipient's X25519 public key. The
  payload does NOT carry the nullifier key, but it reveals the note salt and owner key to anyone who can decrypt.
  Assumed security: IND-CCA2 of HPKE base mode under the gap-Diffie-Hellman assumption on X25519 (classical security
  about 2^128) and the AEAD's security. εWH must either include that term (an adversary who decrypts the payload
  learns the note opening but not the nullifier key) or explicitly exclude recipient-side leakage. The note salt is
  NOT secret against the recipient, so witness hardness for a spend rests on the nullifier key alone; that is stated,
  not hidden.
- K7. On OS-RNG failure the wallet ABORTS. It never falls back to a weaker source and never retries with derived
  randomness.
- K8. Out of scope, named as such: secret storage at rest, device compromise, side channels on the device, and a
  malicious recipient's use of its own decrypted payload.

## 2. What is broadcast

- B1. Per spend, exactly one transaction carrying the terminal instruction whose data is the Pool request bytes
  followed by the terminal bump hints (split_pair_forest_terminal_bump_hints_v1 inverts it), with the account list
  the Pool's terminal handler requires, and the R1 publication payload in the proof account(s) as produced by the
  library publication entry.
- B2. Bump hints are the canonical find_program_address bumps.
- B3. The attempt count MAY be visible (modelled as observable, contract 12.6). Nothing else from the prover's
  return (the audit record, rejected attempts, masks, seeds, timing logs) is broadcast or logged off-device.
- OPEN-B: the exact account list and proof-account upload sequence, by reference to the Pool source at the pin, once
  the production submission path exists (G-BROADCAST).

## 3. Retry policy

- R1. One proof request is one call of the library prover entry: at most 8 attempts, each with fresh reservations,
  fresh masks and fresh salts (proved cap against the emitted loop).
- R2. If the entry fails (all attempts rejected, or another error), nothing is broadcast for that call. The wallet
  may report failure to the user. It does not publish which stage failed.

## 4. Re-proof behaviour

- P1. If a broadcast transaction fails on chain, the wallet may re-prove the SAME spend by a fresh entry call, with
  fresh randomness throughout. Each re-proof is a separate Prove_h call in the game and counts toward Q_P.
- P2. The wallet never re-broadcasts a proof with modified public fields. A change of destination or amount is a new
  spend request with a new proof.
- OPEN-P: a cap on re-proofs per spend, if one is wanted for the Q_P budget.
  RESOLVED 18 November 2026 (wallet lane, WALLET-6): the wallet enforces a fixed maximum of TWO prover entry calls per
  payment session, as the constant MAX_PROVER_CALLS_PER_PAYMENT_SESSION in the wallet crate (branch
  aspis/wallet-20261117, commit b6603e5b334, not yet landed elsewhere): both prepared-spend constructors and both
  session approval boundaries refuse a larger budget with a typed error, and a third prove call is refused. With R1 this
  gives at most 16 honest attempts per payment session. The owner was asked whether he wanted a different number and
  had no preference; 2 is the lead's default (one re-proof per approval) and can be changed in the wallet alone. Until
  that commit is the wallet of record, figures that use 16 attempts per session hold given this cap.

## 5. What the game assumes from this spec

The honest sampler of Prove_h is K1-K5. Prove_h returns the B1 bytes and the attempt count, or ⊥ (R2). εWH is
derived over the K1-K3 law, with ≈248 bits per field before the protocol's derivations, using the actual commitment
and nullifier derivations.

## 6. Prover-entry inputs (added after the privacy lead's review, 16 November 2026)

- E1. Nonce keys. The library publication entry takes keys: [[u8; 32]; 8] from its caller, and attempt k uses key k
  as the nonce separating that attempt's mask and salt derivation. For every entry call the wallet draws the eight keys
  FRESH from the OS CSPRNG. It never derives them from secrets or from the statement and never reuses a key across
  calls. The keys are not secrets. Whether any public function of a key appears in the broadcast bytes or the
  transcript prefix is OPEN (the privacy lead's slice-2 job). If one does, the attempt index becomes observable through
  the proof, which is already covered by B3.
- E2. Nonce ledger. The wallet keeps exactly one durable nonce-ledger directory per device, exclusive to the wallet,
  satisfying the owner-approved file-system clauses (directory not redirected, no record removed or truncated, sync
  durability, crash interpretation: the privacy statement's "Owner-approved additions to E2, 16 November 2026"). The
  wallet never restores the ledger from an older backup and never shares it between devices running concurrently.
- E1 and E2 are two independent protections against nonce reuse. The spec RELIES ON E2: the no-reuse result, proved
  against the emitted entry, is conditional on the ledger clauses. E1 (fresh random keys) is defence in depth, which
  excludes a duplicate except with probability about (8·Q_P)^2/2^257 even if E2 fails.
- E3. Entropy provider. The wallet passes the OS entropy provider (getrandom) to the entry and nothing else. It never
  passes a deterministic or test provider (the planner and fixtures use deterministic ones). Errors are allowed, but
  whether, when and which error occurs must be independent of secrets (the privacy environment clause E1), which K7
  satisfies.

## 7. Relation to the per-proof privacy statement

The privacy statement covers the prover entry's output (the proof bytes and the entry's logical outcome): for each
fixed (x, w) it is simulatable from x alone. It is statistical per fixed (x, w), so it composes with auxiliary
information correlated with w, including the encrypted note payload or the recipient's own note opening. It is NOT
cited for anything the payload reveals to the recipient (salt, owner key, value); that is the scope of K6 and K8.

## 8. Compiler-domain rules (added 17 November 2026, after the privacy lead's honest-compiler finding; source reading at ea976ef67b6)

The Lean spend relation Rspend (SpendRelation.lean:41-47) allows non-negative values and does not require the change
commitment's limb 7 to be nonzero (R0Z/BuilderModelSentinel.lean:5-16). The native compiler REFUSES both:
pair_forest_trace.rs:416-423 and 468-472 require strictly positive values, and PairLeaf::two_outputs
(pair_tree_profile.rs:221-223) returns OccupiedSentinelZero when change_commitment[7] = 0. Both refusals occur before
any mask, oracle read or publication. So the honest wallet's witnesses must lie in the compiler's accepted domain
(Rspend+ / ModelRel; BuilderModelRefines.lean:10-12):
- C1. No zero-value output, recipient or change note. Every value placed in a statement is strictly positive.
- C2. If a newly created recipient or change note's commitment has limb 7 equal to zero, the wallet re-randomises that
  note's salt and recomputes before use (about 2^-31 per note, so it happens at scale).
- C3 (amends K3). K3 forbids selection conditioned on secret-derived values. C2 is the one permitted exception,
  because its predicate is a function of the commitment, which is PUBLISHED. Every published commitment satisfies
  limb 7 ≠ 0 regardless of the witness, so C2 reveals nothing about a particular note beyond a public property of all
  commitments. εWH is derived over the salt law conditioned on that event, at a cost of about 2^-31 of the law's mass,
  stated, not dropped.
The redirect-resistance game's honest sampler (Prove_h) produces only witnesses in this domain. HonestCompilerIdentities
is quantified over Rspend+ / ModelRel, not over Rspend.

## 9. Nonce keys and the attempt index (added 17 November 2026; the privacy lead's slice-2 proofs against the emitted code at ea976ef67b6, branch codex/pv-slice2e-20261116, commit e70b8c78a209, pushed to origin 17 November; replayed from the pushed commit
in a fresh clone, 103 of 103 targets exit 0, all 366 theorem lists and axiom sets equal to the original record,
receipts at codex/pv-slice2-replay-20261117 d5ae4d9a265, evidence/pv-slice2-replay-20261117/. Qualifications: the
replay used the slice's recorded environment (the x3 library, not X20); it is a Lean-closure replay only, with no
translation or Rust rerun; the result is conditional and the slice's remaining obligations stand; the diagnostic file
GBoundaries contains sorryAx, and no finished result depends on it)

Proved against the emitted code. The nonce of attempt k is keys[k], the domain separator of that attempt's secret
derivations (provider, reservation, context/capability, mask seed, D seed, every salt family). It is not a proof field
and does not enter the semantic transcript. It reaches published data in exactly two ways:
(a) indirectly, through opened salt bytes derived from it together with private seeds, which do not reveal it;
(b) as the address of the proof account the publishing attempt uses: the per-attempt keys ARE proof-account keys, so
    the used key is public on chain.
The seven unused keys are not published by the entry. A nonce-reservation refusal ends the call as a Semantic error
(not a retry).
Consequence, amending E1 and B3:
- E1'. The eight keys per call are fresh from the OS CSPRNG, independent, never derived from a seed, counter or secret,
  and never reused. The USED key is public. The UNUSED keys and the ORDER of the eight must not be published,
  logged off-device or derivable. In particular the wallet must not pre-create the eight proof accounts on chain or
  otherwise expose the key list.
- B3'. Under E1', the published bytes reveal one account key per successful call and not its position, so the attempt
  index is not observable from the bytes. The game still models the attempt count as OBSERVABLE (12.6), so nothing
  in the proofs depends on E1'. A wallet violating E1' (predictable keys, or pre-created accounts) WOULD reveal the
  index; this is listed as a conformance item.

## 10. Corrections from the wallet build (17 November 2026; lane WALLET-1, branch aspis/wallet-20261117 2b872224dde)

The owner decided on 17 November that the production wallet is built now and that this specification is its
requirements (OWNER-DECISIONS-20261117 item 2). The first build lane found two places where this specification
contradicts the pinned on-chain interfaces. Both are errors in the specification, not in the code. They are corrected
here, and no on-chain change is proposed.

- K5' (corrects K5 for deposits). The pinned deposit instruction (AS8D) carries the new note's owner key (bytes 8..40)
  and salt (bytes 48..80) in the clear, because the Pool computes the deposited commitment on chain
  (pinned_deposit_publishes_opening_despite_k5 in crates/aspis-wallet decodes both). So a DEPOSITED note's opening
  (owner key, value, asset, salt) is public. This holds at the pin; the wallet does not choose it. Consequences:
  - εWH for spending a deposited note rests on the nullifier key alone, through the one-wayness of derive_owner_key
    (K4). The salt adds nothing for a deposited note. εWH is derived with the full deposit opening as public auxiliary
    information.
  - Notes created by transfers and change are unaffected. Their salts are published only inside the K6 encrypted
    payload.
  - K5 otherwise stands: nothing else secret-derived is published.
- E1'' (replaces the address clause of E1'). The pinned upload program writes only accounts at
  Pubkey::create_with_seed(base, seed, upload_program), with the base's signature, and a seed of 1 to 32 bytes of UTF-8.
  So a raw random key cannot be a proof-account address. Per entry call, the wallet:
  - generates a fresh ephemeral base keypair from the OS CSPRNG;
  - draws eight independent seeds, each 32 characters from a 64-symbol URL-safe alphabet (192 bits), from the OS
    CSPRNG;
  - passes keys[k] = create_with_seed(base, seed_k, upload_program) as the eight nonce keys.
  Only the used attempt's base, seed and address become public, through its upload and CLOSE instructions. The unused
  seeds, their order, and any ordinal or common tag must not be published, logged off-device or derivable. The eight
  accounts are never pre-created. After CLOSE, the base's lamports are returned to the payer. Collision of two keys
  across a campaign is bounded by about (8·Q_P)^2/2^193 plus the hash-collision term of create_with_seed (SHA-256).
  E2 (the durable ledger) remains the primary no-reuse protection. The privacy lead reviews this nonce law against the
  slice-2 result, whose proof treats keys as caller-supplied distinct values.
- Privacy lead's review of K5' and E1'' (17 November):
  - Slice-2 holds verbatim for derived-address keys. Its keys argument is universally quantified with NO premise of
    distinctness, uniformity or secrecy; distinctness of what is reserved is its CONCLUSION, enforced by the ledger. It
    says nothing about unpredictability or distribution of keys, or about what unused keys reveal; E1'' carries those
    as its own conditions:
    (a) the base and the eight seeds are drawn independently of the witness and of the prover's private entropy blocks;
    (b) the seeds are independent of each other, never derived from one master by a public rule;
    (c) the published tuple does not encode the attempt index (if it ever does, the per-proof privacy statement must
        include the index as a visible output);
    (d) unused seeds are wiped with the other attempt secrets.
  - Shared base: the privacy lead sees no leak (unused addresses are SHA-256 of a never-published 192-bit seed), as a
    reading, not a proved result.
  - K5' εWH, checked against source: the nullifier is H(nullifier_key, salt) (crates/aspis-statement/src/spend.rs
    125-127; pool_v1/pair_trace.rs 247-252) and the owner key is H(nullifier_key) (spend.rs 121-123). For a deposited
    note the salt is public, so nullifier_key is the only secret input to both; spending it still requires
    nullifier_key, and the public salt does not let an observer compute the note's nullifier.
- Open from the lane, carried as conformance items: the deposit, upload and submission path; the E2 operational clauses
  on a real device; and full public-transcript conformance, including failures and re-proofs.

## 11. W-INSTANCE-OWNERSHIP (added 17 November 2026, from RR-LEAN round 42; full text in refine/RR-LEAN-ROUND21.md, round 42)

Redirect resistance needs this, and the model alone does not give it. Keys and immutability allow unboundedly many
saving calls per instance (proved, round 42). The wallet MUST:
- O1. Publish or save only openings of trees freshly constructed by that entry invocation and attempt. A distinct tree
  generation is a distinct instance even if its root coincides with another.
- O2. Rebuild the commitment backend on every entered retry, with a newly reserved nonce and fresh masks and salts.
  Never carry a tree, mask, salt family or opening cache to a later attempt, entry call or re-proof (P1). Never resume
  cached material to get a different opening schedule.
- O3. Return no published bytes or openings from a refused attempt, and publish no internal openings.
- O4. Use only the production entropy provider (E3) and the durable E2 reservation ledger, across restarts and
  re-proofs.
- O5 (added 18 November 2026, from RR-LEAN round 94). The production wallet uses ONE shared durable nonce ledger (E2) for
  every proving call on the device, never an in-memory or per-call store and never separate ledger directories. Each
  honest call's instance id is the injective image of its reserved nonce, so two calls never share an instance
  (InstancePerCall). Source basis at the client pin: RealR1_client.rs 10-19, state_only_entropy.rs 1360-1399 (one
  reservation per nonce, failing closed even after rejection).
Under O1-O5 the reuse parameter is k = 1, and the coverage term is C(264,22)/C(2^18,22), about 2^-220.3. Conformance
is checked against the wallet source (lane WALLET), and the source-to-model event attachment is proved on the RR side.

## 12. Quiet panic hook around proving (added 17 November 2026, from the privacy lead's leak inventory)

- Q1. The prover's checker catches a panic (prover.rs 782-792 at dd3a383a63f), but the process panic hook still prints
  it. That output is unbounded and visible outside the process. Installing a hook is process-global, and doing it in
  the library would add std externals to the translated closure. So this is a wallet requirement: the wallet binary's
  entry installs a silent process panic hook before any prove call and keeps it in place for the whole call. Nothing a
  panic produces during proving is written to stdout, stderr, logs or crash reports, or leaves the device. This is
  the privacy lead's LEAK-RESULT.md, rows P:788 and V. It is a conformance item for the wallet lane.

## 13. Sampler kept off the transcript oracle (added 17 November 2026, from RR-LEAN round 74)

- S0. The honest sampler (K1-K3, C1-C3: note secrets, salts, keys, nonce seeds) never evaluates the SHA-256
  transcript-domain oracle that the verifier's Fiat-Shamir transcript uses. It uses only the OS CSPRNG and the
  protocol's own derivations (Poseidon2 owner key, commitment and nullifier, which are a different hash). Then the
  redirect-resistance bound's sampler term is Q_S = 0. Otherwise every sampler query of that oracle is charged as
  adversary-paid work (Q_H + Q_S + 1). This is a conformance item for the wallet lane, to be checked against the wallet
  and prover-entry source.
- T0 (added 17 November 2026, from RR-LEAN round 76). The honest prover's transcript is chained from its statement: every
  challenge read follows the producing chain row 0 -> 26 -> 31 from the bound statement prefix. This is the RR premise
  HonestCodeWellFormed4's TranscriptChained clause. Source attachment, at the client pin: r1_wire.rs 311-337,
  transcript.rs, and prover.rs 445-465. It is a conformance item next to S0, checked against the prover-entry source.
- R0 (added 17 November 2026, from RR-LEAN rounds 82-84). The honest prover's oracle reads are exactly the kinds in the
  RR source census at client source aee17fea8c4: Merkle leaves and nodes, transcript, reseed, attempt binding, mask
  seed and expansion, salt derivation, and nonce SHA-256. Each read uses its source-fixed input width and is attached to
  its own call. This is the RR premise HonestRunsClassified, a conformance item next to S0 and T0 against the
  prover-entry source.
- E3' (added 18 November 2026, from RR-LEAN round 120). The per-attempt salt seed that the prover entry draws through
  the entropy provider (E3) is uniform over its full width, which is stated in the RR premise CoinLawK2 as 256 bits.
  It is independent of every earlier draw, attempt, call and secret. This is the wallet side of CoinLawK2. Its source
  attachment (the provider call and the seed width at client source aee17fea8c4) is to be quoted by the RR lane.
  If the source width is not 256 bits, CoinLawK2 must be restated with the actual width; it is not assumed.
