# WALLET-2 extraction readiness

Status: target not yet established.

No Charon, Aeneas, Lean extraction/replay, `#print axioms` audit or RR proof was
performed in this lane. Native tests and real verifier acceptance do not prove
redirect resistance. The source remains pre-release.

The smallest candidate pure functions are `notes::{canonical_draw,
positive_value,accepted_commitment}`, `upload::seed_symbol`,
`spend::{charge_call,project_publication}`, the deposit/terminal ABI/account
builders, `submission::{terminal_resources,validate_resources,signed_transaction}`
and the HPKE envelope context/framing helpers. The projection has an explicit
count/index guard; the request and compilation are immutable and artifacts are
consumed by submission. These are useful boundaries for local refinement
lemmas, not evidence that the current extractor accepts their SDK dependencies.

Before RR covers this implementation:

1. Freeze the source/toolchain/feature graph and extract the actual production
   entry and reachable helpers. Classify or replace SDK Pubkey/PDA, transaction
   serialization, HPKE, Ed25519, getrandom and filesystem externs. Check emitted
   source hashes against the compiled/replayed artifact and audit axioms.
2. Relate `PreparedSpend`'s immutable request and pinned compilation to
   Rspend+/ModelRel; prove the terminal data, canonical account roles, bump
   hints, delivery positions and uploaded proof are those bound to that request.
3. Prove the sampler's full uniform limb law and salt-only sentinel conditioning,
   then E1″'s independent seed law and collision bound. The primary no-reuse
   result still needs E2's durable ledger assumptions and a whole-device
   operational contract. Tests cannot prove OS independence or anti-rollback.
4. Model `RetainBase`, approval/funding, narrow RPC finality and uncertain outcomes.
   Refine the complete successful/failure/re-proof transcript, including LUT
   setup, parallel fixed-offset uploads, fees and refunds, to the game's
   observable outputs. Resolve page provisioning and payment-level approval
   policy before freezing this state machine.
5. Carry K5′'s public deposit opening as auxiliary information. Derive witness
   hardness through the actual owner-key derivation, add the HPKE/recipient
   scope, and discharge the privacy simulator/composition and compiler-binding
   obligations. This lane supplies no one-wayness or simulator theorem.

The stateful `submit` function is deliberately effectful, generic over `Rpc`;
it is not extraction-ready merely because its mocks pass. `DeviceLedger` depends
on OS path/inode/locking and durable records; the Python local runner is a test
adapter, not a verified production transport or secret store. Extraction work
must expose these trust boundaries rather than silently replace them by axioms.
