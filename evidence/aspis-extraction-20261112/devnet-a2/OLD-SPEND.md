# Old-pool migration control

Status: target not yet established.

**The requested old-spend rejection was not observed.** This is an unmet
expectation, not a passing negative gate. No old spend was broadcast.

A fresh local pool was initialized with the exact frozen Pool ELF `0553a8bd…`
and registered immutable verifier `8EEVxFAX…` with exact ELF `6f53dc5a…`. It used
a separately retained local mint and independently drawn wallet notes. Minimum
keeper provisioning was used for this control; the new-pool runner retains the
rollover exercise. A real pin-prover transfer was uploaded and simulated before
broadcast. That baseline succeeded at **1,230,987 CU**.

The Pool was then extended by 6,672 bytes and upgraded in place to exact ELF
`9bfa408a…`. The new verifier `ef97ff9e…` was separately deployed and finalized.
The old signed transfer message was retained, refreshed with a new blockhash,
and re-signed with its retained local signer, preserving its v0 lookup tables.
Its simulation still succeeded at **1,229,904 CU**. The expected-rejection
assertion fired and stopped DEVNETA2-local-04. No new-pool payment followed in
that attempt.

The validator was restarted to investigate whether an in-process program cache
explained the result. The first read-back attempt ran behind the finalized
verifier-deployment slot and stopped. DEVNETA2-local-06 waited for that slot
before reading both exact ELF hashes and the verifier's authority None. Its
fresh simulation of the old spend again succeeded. The raw read-back and
simulation records accompany this note.

This concerns one locally created old-ELF pool and one valid transfer. It is
not a transaction against, or a read of, any existing devnet pool. It does not
establish compatibility of all historical pools or arbitrary transactions.
It does refute treating this local control as evidence that the in-place
upgrade necessarily rejects the old verifier's result.

For source context, the pinned statement's
`pool_v1/pair_forest_terminal.rs` still asserts a 792-byte ASR8 result, and
`programs/aspis-pool/src/pair_forest_dispatch.rs` decodes that result after the
selected-program and length checks. This is source inspection, not a proof or
an explanation of every deployed historical case. No on-chain source, artifact,
registry gate or sampler was changed to alter this outcome.

The lead must reconcile the owner's expected old-pool breakage with this
record before representing that migration consequence as established.
