# RR-SALT round 142

Proved a compatibility equality for an input-extended version of the old attempt loop. The corrected ordered execution, its acceptance-input invariance and the full instance lemma remain open. G1's end-theorem dependency cone is not yet enumerated; the end theorem itself has not been defined. Pairing, A1, Y2, X2, D0, A2, A3, X4, the entropy terminal term in a proved bound, the terminal mass bounds and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model equality advances RR obligation 15 toward obligation 13. It is not a source refinement or a composed security theorem.

## Acceptance input and seed inventory

The corrected acceptance input is the attempt's private non-salt data (mask entropy and witness trace) and received public transcript answers. Scanner output uses transcript challenges and the compiled witness trace. The intended swap changes one salt-derivation answer and renames two leaf addresses; it leaves leaf hashes, roots and absorbed values unchanged. Mask entropy and witness trace are not oracle answers at salt or leaf addresses. These are the lead's execution requirements, not consequences proved by the theorem below. The test-only exits `prover.rs:294-295,725` are outside the production classification.

At pin `c88da9f6fbd`, the spend chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `RealR1_publication.rs:139-145,116-125,104-108,51-61` → `prover.rs:916-926,949-966` → `PublicationSecrets::attempt_secrets` (`RealR1_publication.rs:37-45`) → `crates/aspis-prover/src/state_only_entropy.rs:383-406`; the same chain through `prover.rs:963,246-258,282-293,321,411-420,1057-1059` reaches `derive_pool_v1_leaf_salt_with_digest` (`state_only_entropy.rs:791-808`), which reads the seed at `:807`. The seed-name search at the pin found construction and zero checks, moves, tests, and the other profile/spend derivation variants at `state_only_entropy.rs:700,724,747`; no additional reader on this publication chain was identified. This inventory is not a source-to-model proof.

As accepted in round 141, under independent uniform draws the zero-block rejection exhaustion is at most `(2 / 2^256)^16` per entered attempt. The intended end term is `8n * (2 / 2^256)^16`; it has not yet been attached to an end experiment or proved bound. A zero public nonce and an OS entropy error are separate from that bound.

## Compatibility step

`AspisRRSalt142Loop.lean:13` extends the old loop with separately supplied private and public observations, while retaining the old salt-answer argument and old read ordering. It does not construct transcript observations, model terminal errors, or remove the old salt-answer dependence. Thus it is not H3's corrected execution.

Full statement, at `AspisRRSalt142Loop.lean:23`:

```lean
theorem loop_instance {Private PublicInput : Type} (P : PubData) (acc : AccFn)
    (privateInput : Nat → Nat → Private) (publicInput : Nat → Nat → PublicInput)
    (m : Nat) (s : CallSeeds) : ∀ r k,
    loopWithInputs P (fun m k _ _ v => acc m k v) privateInput publicInput m s k r =
      loopR P acc m s k r
```

There are no proposition hypotheses; the supplied functions are arbitrary. This is a model program equality only. The focused build-host compile exited 0; its source hash, revision, timing, memory, environment and axioms are in the receipt. The axiom audit reports `propext` and `Quot.sound`.

The next deliverable is an ordered attempt execution which actually constructs the private and received-public acceptance input, including terminal outcomes, and its instance and swap invariance proofs. Only after defining the intended end theorem and its imports can its precise declaration-level acceptance cone be enumerated. No adversarial submission or query restriction is introduced here. The previous round's one-call satisfier remains limited to its stated premises; no new premise was attached to it.

Landing check exits 0.

Status: target not yet established.
