# RR-SALT round 143

No new theorem was proved. The ordered execution and its instance lemma remain open, as do swap invariance, stage and history pairing, A1, the entropy term and its attachment, Y2, X2, D0, A2, A3, X4, the node-layout equality, and the final acceptance cone. No statement was submitted to Lean in this round. Out of scope: the real program; any bit figure.

Obligation note: the outstanding ordered execution is required for the model transport from RR obligation 15 toward obligation 13. This round does not establish that transport or any source refinement.

## Execution interface inspected

`AspisRRSalt3Run.lean:99-107` chooses whether to continue from the sampler's derivation answers. `AspisRRSalt11Code.lean:158-176` defines the stage update and selects the number of attempts separately, and `:178-190` executes the stage chain after that selection. `AspisRRSalt142Loop.lean:13-21` extends the former loop with separately supplied observations, but retains the old answer argument and does not construct the challenge observations from the stage execution. Therefore the round 142 equality is not the requested instance of an execution that applies acceptance after its actual ordered reads. This is an interface gap, not a compiled counterexample.

The next step is to define one attempt as an ordered program that constructs its private non-salt input and public transcript answers, then places its verdict at the correct point in the stage loop. Its specialisation and evaluation must be related to the existing run with any difference in ordering made explicit. The acceptance inputs must then be transported through the round 137 tree swap before pairing stages and histories. No new restriction on adversary submissions or queries was introduced.

## Pinned seed inventory

At `c88da9f6fbd`, the spend chain is `crates/aspis-wallet/src/spend.rs:93,107` → `crates/aspis-r1-cost-probe/src/publication_binding.rs:12,22` → `RealR1_publication.rs:139-145,116-125,104-108,51-61` → `prover.rs:916-926,949-966` → `prover.rs:963,246-258,282-293,321,411-420,1057-1059` → `state_only_entropy.rs:791-808`. A search for `leaf_salt_seed` at the pin found the reader at `state_only_entropy.rs:807`, construction and checks, moves, tests, and other derivation variants at `:700,724,747`; no additional reader on the identified publication chain was identified. This is an inventory, not a source-to-model noninterference proof.

## Remaining order

J1 was not stated or compiled; J2 through J4 remain open and have not been attempted. G1 cannot yet be enumerated as the declaration-level cone of the corrected end theorem because that theorem has not been defined. The round 108 one-call satisfier is unchanged and has not been shown to satisfy new premises. The hidden-salt view and mass arguments, birthday charge, terminal bound and size table also remain open. No build-host compile ran, so there are no new compile receipts.

Landing check exits 0.

Status: target not yet established.
