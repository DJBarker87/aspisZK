# Devnet run 6: the item-26 pin move (wallet binding in the client library), on the pinned programs

Status: target not yet established. Lead record, 23 November 2026. A record of one devnet run; nothing proved.

What ran. The devnet example of the wallet crate at source commit 881b95545d0 (branch codex/wallet-bind-20261123: owner
decision item 26; the wallet's construction of the prover's public statement moved into the new client function
publication_binding::prove_payment_for_publication_os; no other change), release build (binary sha256
c47e3d8a613bbf08b729ba5fb52f5bfa6334d986d0316bd4dcc803f88b6fc31a, wallet Cargo.lock
2d23c49d1747860123e4de83941b4df5eebe85c644d6af1c5a02519d439ed895, unchanged from run 5), against the same pinned Pool and
immutable verifier as run 5 (program hashes in run6-public/program-hashes.json). Same scope as run 5: a fresh pool, one
deposit, keeper provisioning, two checkpoints, one transfer payment and one withdrawal payment. Exit 0; 15 minutes 7
seconds; 304 transactions recorded (run6-public/transactions.json), 36 of them in the two payment cycles (18 each, as in
run 5). Wallet proving time 109.1 s and 74.7 s for the two payments on a shared host.

This is the devnet rerun required by item 26 before the new pin is used. The paying key's SOL was returned to the deploy
payer after the run. Two earlier launch attempts of this run sent no transaction (a missing planning step, then the
plan's new verifier key in place of the deployed verifier's key, which the run's preflight refused before sending).
