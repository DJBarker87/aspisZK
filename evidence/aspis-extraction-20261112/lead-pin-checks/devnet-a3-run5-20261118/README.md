# Devnet run 5: the production wallet's version-1 upload plan, on the pinned programs

Status: target not yet established. Lead record, 18 November 2026. A record of one devnet run; nothing proved.

What ran. The example runner of the wallet crate (crates/aspis-wallet/examples/devnet_a2.rs) at wallet branch head
5ab5e512c1f, built in release mode (binary sha256 a43e2c25ee50b903254127fa190a56eaf450c43a181755dd277b01b155eb14c4,
Cargo.lock 2d23c49d1747860123e4de83941b4df5eebe85c644d6af1c5a02519d439ed895), against the pinned Pool
4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 and the immutable verifier 35BfAwsDu5E1dkB9qxsWhPuUXPDeCmgNofPUddLFjZNM
(program hashes in run5-public/program-hashes.json). Scope as in run 3: a fresh pool, one deposit, keeper provisioning,
two checkpoints, one transfer payment and one withdrawal payment. Exit 0; 14 minutes 21 seconds; 305 transactions, all
finalized (run5-public/transactions.json).

What the run shows, read from the chain by the lead, not from the runner's own record:
- Each payment's upload cycle is 18 transactions: one OPEN, 15 full proof writes, settle, close; 36 for the two
  payments. The previous wallet plan used 78 per payment cycle.
- All 36 are version-1 transactions; none failed; no address lookup table anywhere.
- In each payment the 15 writes are 4,029 bytes each and were signed against ONE blockhash; they landed within about 20
  slots of each other.
- The paying key signed only the two OPEN transactions, one per payment.
- Settlement compute units: 1,233,125 (transfer) and 1,247,839 (withdrawal), under the 1,400,000 limit.

Before this run. Run 4 (same day, same scope) stopped after the first payment's OPEN: the devnet example's batch routine
had not been updated with the rest of the upload plan and refused the first 4,029-byte write before sending it. The
example was corrected (wallet commit 5ab5e512c1f) and run 5 is the rerun. The SOL of both runs' paying keys was returned
to the deploy payer.
