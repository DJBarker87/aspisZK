Status: target not yet established. Items for a later protocol version. Nothing here is designed, scheduled or part of the pinned release; no pin is affected. Kept by the landing lead; each entry names the owner-decisions item that put it here, or says that it is undecided.

## 1. Batched insertion of output notes (owner-decisions item 46)

The user's proof stops proving the insertion of its output notes into the lane tree; it proves the spend only. The Pool accepts it at once (nullifier recorded, output commitments queued), and a separate batch step inserts the queued commitments and updates the roots under one proof per batch.

Gains: a user proof cannot go stale because of other appends, so no lane collisions, no forced retries and no repeated published proofs of one note for that reason; a smaller and faster user proof; the tree-update cost is paid per batch.

Costs: received notes are spendable only after their batch lands; someone must run the batch step (open to anyone, needs an incentive, a liveness dependency); a second proof type with its own soundness argument; a redesigned Pool (queue state, batch instruction) with new fund-safety proofs; a changed user-proof statement, so soundness, privacy and redirect resistance are instantiated again.

Status: not designed, not scheduled. To be looked at together with the measured staleness numbers from the wallet timing run and the checkpoint's compute scaling.

Facts established on 25 November 2026 that bear on it:
- At the pinned release the output lane of a spend is fixed by the spent note's nullifier (8 lanes) and the proof is made against that lane's live snapshot; any append to the lane before the spend lands makes the proof unsubmittable. A model, not a measurement: with appends spread evenly over the lanes, half of proofs are lost at about 5.5 Pool-wide appends per minute for each minute of exposure.
- The wallet checks the lane before uploading; a lane advance after that check and before settlement publishes the stale proof and its public request, and the retry publishes another proof of the same note (read from crates/aspis-wallet/src/submission.rs; not tested).
- The checkpoint instruction is linear in the number of lanes: it loads and validates every lane account and hashes the lane roots on chain; 189,429 compute units at 8 lanes on the retained state, and before the Pool change of 17 November it failed with three or more occupied lanes. More than about 32 lanes needs a different checkpoint in any case (an inference from one measured point).
- Reserving a lane slot would need a transaction before the user's approval and is ruled out by the single-approval flow.
- That an honest spend can always be completed, or completed within a bounded number of attempts, is not claimed.

## 2. Sixteen lanes (undecided)

A circuit and Pool change: one more level in the tree over lane roots, sixteen lane accounts in the checkpoint. Halves lane collisions. The checkpoint's cost at sixteen lanes is unmeasured.

## 3. Wallet-side steps against lane staleness (undecided; wallet only, no protocol change)

Restart the proof in the background when the output lane moves (each restart uses a new ledger path); when several notes are eligible, spend one whose output lane is quiet. Condition from the privacy lead: the choice may depend only on public lane state and on which notes are eligible, never on a note's amount or another secret attribute.

## 4. Scrubbing the finished proof on cancel (with the next client extraction)

A Drop for the wallet's ProofArtifact that zeroizes the proof bytes, appended at the end of spend.rs. Ruled by the privacy lead on 25 November for the early-proving flow: not a pin move of its own.

## 5. Crate rename (owner-decisions item 44, measured)

aspis-r1-cost-probe to aspis-r1 and the verifier program package to aspis-r1-verifier: waits for the next pin move that changes the verifier, because every measured variant changes the deployed verifier's bytes; it also renames the emitted declarations of the on-chain verifier.

## 6. Legacy prover archive, second stage (owner-decisions item 43)

The v5 family, the old release tooling (xtask) and the earlier verifier program: blocked on crate-private items and on Cargo.lock entries that the live programs use; waits for a verifier-changing pin move. The recovery commands stay buildable in either layout.

## 7. One pin move at the next extraction (owner-decisions item 47)

The early-proving wallet flow (codex/wallet-early-20261125) and the first stage of the legacy prover archive (codex/prover-archive-20261125) are adopted together at the next extraction, with the client and on-chain emissions measured against the pin. Entry 4 (scrubbing the finished proof on cancel) goes in at the same time.

## 8. Post-quantum note encryption (owner-decisions item 48)

Today `crates/aspis-wallet/src/envelope.rs` encrypts each delivered note (80-byte plaintext: owner key, value, asset, salt) with RFC 9180 HPKE, X25519-HKDF-SHA256 and ChaCha20-Poly1305, to the recipient's viewing public key (`derive_viewing_keypair_v1`; `scan_note_v1` on the receiving side). That is not post-quantum: a recorded chain could later be decrypted. The privacy theorem covers the proof transcript, not these ciphertexts; their confidentiality rests on X25519. (Facts checked by the privacy lead at the pin c88da9f6fbd.)

Proposal: hybrid X25519 + ML-KEM-768 for the recipient note; the change note to oneself under a symmetric key, no KEM. Wallet and envelope format change; the spend relation and the on-chain verifier are untouched.

Cost to measure before adopting, in bytes, not compute: an ML-KEM-768 ciphertext is 1,088 bytes against 32 now, per output; the recipient address must carry a 1,184-byte key; effect on the one-transaction layout, the ciphertext carrier limit (`POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES`) and uploads.

Related, not adopted: an auditor export of the existing viewing key (wallet only; first check what it can see: incoming notes yes; spends depend on how the nullifier is keyed, not checked). An in-circuit proof that the ciphertext is well formed is not planned (new statement, new pin, heavy in the circuit; a viewer already detects a wrong amount by checking the decrypted note against the on-chain commitment).

## 9. Merging notes (owner, 1 December 2026: future work)

Owner, 1 December 2026: "we do hidden carry trees but defer to future". Route D below is the chosen design; it is not scheduled. Routes A, B and C are recorded as examined and not chosen. Estimates for route D, each lane's own judgement and not measured: formal work 17 to 30 work-weeks across lanes (privacy 4 to 7, soundness 2 to 4, statement, prover, verifier, Pool, fund safety and completeness 11 to 19); engineering without proofs 3 to 4 weeks. The work adds to each lane, but the guarantee that funds are safe is a property of the whole system, so the merge mode is not released until every lane covers it. An unproved build would need its own devnet deployment, because the verifier embeds the Pool program id at compile time; the pinned deployment stays as the proofs describe it.

A payment spends exactly one note, so a balance held in several notes cannot be sent in one payment (devnet rehearsal: at most 0.199 of a balance of 0.47). Three routes were examined; none is adopted.

Route A, a merge step with a carry (checked read-only against the trace layout at e56c8f396a8; fits 1,024 rows with no new block or row). A new statement mode spends one tree note together with one "carry": a commitment that the previous step published and the Pool recorded, named publicly, so it needs no Merkle path and no nullifier. The carry is opened in the blocks a transfer uses for the recipient's note (27 to 29), with one new copy link tying its owner key to the spender's and a sign selector in the value lanes; the merged value is range-checked below 2^30 units. The carry output is appended as a single-output pair under a carry domain tag, and the spend relation must state that a carry-tagged leaf is never a spendable input (without the tag a carry would also be a spendable note: a double spend). The Pool consumes each carry exactly once. The empty carry of the first step is an explicit public mode. Merging k notes is k ordinary-sized transactions; one relayer fee per chain, on the last step (a carry-to-carry step with a fee would touch 21 accounts against a limit of 20). Proof size and compute are unchanged (about 0.9k compute units for the link, an estimated 10k to 20k for the Pool's carry records). What it reveals, to be written into the security contract if adopted: that the k notes belong to one wallet, k, and when the chain starts and ends; a merge step is visibly a merge. Hidden: the values, which notes, the final note. Cost: a new verifier and a Pool change; soundness, privacy and fund safety extended to the new modes; the hiding rank gate rerun for the changed link fingerprints; privacy lane estimate 2 to 4 work-weeks; no new cryptographic assumption.

Route B, two inputs in every payment, the second a zero dummy when there is one note. Merges are then invisible. Needs a 2,048-row trace (a second input does not fit in 1,024: all 64 blocks are used); projected compute 1.29 to 1.42 million units against the limit of 1.4 million, confidence 55 to 60 per cent before a probe; 36 to 66 work-weeks of proof work; and a new named assumption, that a dummy note's nullifier is indistinguishable from a real one.

Route C, no protocol change: withdraw the notes to a fresh account and deposit the total as one note. Works today; the withdrawn amounts and the total are public.

Route D, a hidden carry in a second, shallow tree (checked read-only). Carries live in their own small Merkle tree; a merge step spends one lane-tree note and one carry-tree note (membership path against a public carry root, plus a nullifier) and outputs a new carry into the carry tree instead of the lane tree. Dropping the lane append frees 21 Poseidon blocks (the output pair and 20 append levels), enough for a carry tree of depth up to 16 if the carry is inserted outside the proof, or up to 8 with the insertion inside the proof. One Poseidon2 hash costs about 23,500 compute units on chain, so inserting on chain in the verifying transaction fits only about two levels; a separate insertion transaction would make each carry unspendable until it runs. It hides which carry a step consumes, but a merge step is still visibly a merge, and the steps are hidden only among wallets that are merging at the same time.

Two inputs at 1,024 rows: taking the lane append out of every proof (item 1, batched insertion) frees 21 blocks against the 36 a second input needs, so it is 14 to 15 blocks short, and no single other saving closes the gap. A denser Poseidon2 layout (two permutations per 16-row block) would fit two inputs in 1,024 rows on its own, at about 46 of 64 blocks; it is a new constraint system, so every Poseidon2 proof would be redone, Read-only follow-up: the smallest dense layout at degree 27 puts a permutation in 7 rows (8 when it absorbs a later chunk), so a two-input payment takes 56 of 64 blocks (46 with batched insertion). Degree stays 27, the trace stays 29 columns and 1,024 rows, and the proof stays about 55.8 KB. Estimated verifier compute is 60k to 150k units more before optimisation, about 1.22 to 1.36 million with the same optimisations as the 2,048-row route. It removes almost all of the Poseidon2 padding cells that today's masking relies on, so the masking structure and its rank proof have to be rebuilt, together with the Poseidon2 constraints and their proofs and the copy schedule. Only payments that always spend two notes make a merge look like an ordinary payment.

Wallet-only baseline, no protocol change: an amount held in k notes can be paid as k ordinary payments to the same recipient. On chain these cannot be told apart from k unrelated payments except by timing. They are not atomic, and the recipient receives k notes.

Ruled out: two proofs in one transaction (about 2.4 million compute units); splitting one verification across transactions (owner's ruling).
