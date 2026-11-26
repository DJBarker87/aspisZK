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
