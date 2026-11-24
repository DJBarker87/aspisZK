# Devnet run 7: the item-29 node format (prover and a newly deployed verifier) on devnet

Status: target not yet established. Lead record, 24 November 2026. A record of one devnet deploy and one devnet run;
nothing proved.

Source: codex/node-tag-20261123 at 3f7ef8d44b9 (the item-29 source change c88da9f6fbd: every binary Merkle node input
is 0x12 || left || 0xFF || right; plus the devnet and local examples updated to expect the new verifier build).

New verifier, deployed by the landing lead on devnet: program Fo6NnPKyNY1Kp6Sv1ix8p9icRD4frwqVXkxFiXUk9Qpv, no upgrade
authority (immutable), ELF sha256 97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678 (956,536 bytes),
equal to the on-chain dump. It is the deployable build of the recipe of record (evidence/node-tag-20261123/
DEPLOYBUILD.md on that branch), whose control rebuild reproduced the previously deployed verifier
(ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9) byte for byte. The Pool and registry programs are
the same as in runs 5 and 6.

Run: same scope as runs 5 and 6 (a fresh pool and registry entry for the new verifier, one deposit, keeper
provisioning, two checkpoints, one transfer payment and one withdrawal payment). Exit 0; 13 minutes 35 seconds; 305
transactions, all finalized; 36 in the two payment cycles (18 each); proving 42.0 s and 40.8 s.

A first attempt (run 7) stopped at the registry step with ExecutableHashMismatch, because the examples still passed the
old verifier's executable hash in the registry schedule instruction; the examples were corrected (3f7ef8d44b9) and the
run was repeated in a fresh directory. The paying key's SOL was returned to the deploy payer.
