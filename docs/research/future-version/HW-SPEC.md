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
- K4. The owner key is derived as the protocol defines (derive_owner_key of the nullifier key). Value and asset are
  the payment's; they are not secrets for εWH.
- K5. Secrets never leave the wallet. No secret-derived value except those in the public statement (commitment,
  nullifier) is published. In particular no note-generation metadata (selection counts, lanes) is published.
- OPEN-K: the wallet's handling of OS-RNG failure (abort; never fall back to a weaker source).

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

## 5. What the game assumes from this spec

The honest sampler of Prove_h is K1-K5. Prove_h returns the B1 bytes and the attempt count, or ⊥ (R2). εWH is
derived over the K1-K3 law, with ≈248 bits per field before the protocol's derivations, using the actual commitment
and nullifier derivations.
