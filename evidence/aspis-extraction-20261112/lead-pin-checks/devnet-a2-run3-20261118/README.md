# Devnet A2: the pinned programs settle one transfer and one withdrawal (18 November 2026)

Status: target not yet established. This is a fixture measurement on devnet by the landing lead. Nothing here is a
proof, and it says nothing about soundness, privacy or redirect resistance. It records that one honest deposit, one
honest private transfer and one honest withdrawal were accepted by the deployed programs, and that those programs are
byte-identical to the pin.

Authority: OWNER-DECISIONS-20261118 item 5 ("a2") and its correction; the owner's "yes" of 18 November to a third run
with a fresh paying key.

## What is deployed

Read from devnet at finalized commitment (onchain-check.json, observed slot in that file):

| Program | Address | Check | Result |
|---|---|---|---|
| Pool | 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 | sha256 of the first 346,992 bytes of the program data body; the remaining 3,568 bytes are zero | 9bfa408ab9f819cd75ce765921fda4adc25015d7850588665235207c8728c873, the pinned Pool ELF (pin aspis-next 25693841f3e) |
| Verifier | 35BfAwsDu5E1dkB9qxsWhPuUXPDeCmgNofPUddLFjZNM | sha256 of the whole program data body (956,048 bytes) | ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9, the pinned deployable verifier ELF |

The Pool keeps its upgrade authority (upgraded in place, last deployed at slot 523567720). The verifier has no upgrade
authority (last deployed at slot 523567831). The registry and upload programs were hashed by the runner's preflight
(run3-public/program-hashes.json) and equal the pin; they were not re-read here.

## Run 3

Runner binary sha256 prefix dc437c6d1f07d5cd (unchanged since the rehearsal, wallet branch aspis/wallet-20261117
89acc3003bb); adapter with the bounded re-simulation change (wallet commit c812eca913d, file sha256 prefix
140588f4c710566b). Build host, scope MemoryMax 8G, MemoryHigh 6G, MemorySwapMax 0. Started 13:05:52Z, exit status 0,
wall time 23:07, peak RSS 554,616 kB for the runner process, no swap (host-run3-log-and-sha256.txt).

426 transactions, all finalized, slots 523639416 to 523645137, fees 0.00346 SOL (run3-public/transactions.json):
a new test mint and token accounts, a registry entry (initialised, scheduled, activated, frozen), pool initialisation,
the verifier checkpoint account, one deposit, 256 keeper transactions, two checkpoints, two session fundings, 154
payment transactions (152 proof-upload transactions and the two spends), and the checkpoint-account refund.

The two spends, re-read from chain independently of the runner (onchain-check.json):

| Kind | Signature | Slot | Error | Compute units | Pool | Verifier by CPI |
|---|---|---|---|---|---|---|
| transfer | pp1BR3w2SWtZqw9Nm6WDDqe6zFv4s2oc766s2PHDGMH7nwRjJMCDCMwq85RqxCaWqi4uRNrJeVTKS1ZNxmEMDHA | 523643057 | none | 1,230,371 | invoked, success | invoked at depth 2, success |
| withdrawal | 4RUcgn26qta8P9JrRqSTcRfH1EWR7ac5MHT9SZGtE13hdwGz7PUvG1uxSYyEt8fYXf6tHuyvcYy37LtT9gq3Gtxq | 523644563 | none | 1,243,622 | invoked, success | invoked at depth 2, success |

The withdrawal moved 250 token units: vault 1256 to 1006, destination 0 to 250.

Other compute figures from the runner's records: deposit 929,579; checkpoints 187,953 and 187,939; keeper
transactions 929,529 to 1,352,285. The largest keeper transaction is 47,715 units under the 1,400,000 limit. That
margin is small and has not been characterised over pool states; it is noted here as an open liveness item, not
analysed.

## The new pool's vault and mint

Read-only, same method as devnet-vault-check-20261118 (raw account bytes are in onchain-check.json):

- master 87Cyuh4m6X2aZ9dqbJdLPucVTpUTQjGQraGrBXfwAA6g equals the address derived from the Pool id and the mint;
- vault D5KcKFVEFko5BRh5UhdjTHqP1m1xQjTiWRE15rUFV628: owned by the Token program, 165 bytes, mint
  HySBfYJum3jp3BF1D6aaaDGVkeg4Yqj32BHL3BCaYoV4, authority equal to the derived vault-authority address
  5SXXSmiUKbrYY6V9eeGod6WWbrTrWeixxhKWsgYjyeSW, no delegate, delegated amount 0, no close authority, not native,
  state initialised, amount 1006;
- mint: no freeze authority; supply 2000, 6 decimals; a mint authority is present (a test mint).

These are the current values after the run, not the account image at pool initialisation, so the initialisation
link owed by VAULT-CONFIG round 1 is still owed.

## Runs 1 and 2, and a correction

Run 1 (same day, 08:21Z) finalized 373 transactions and stopped at a proof-upload simulation that returned
BlockhashNotFound; no spend settled. Run 2 (10:22Z) finalized 9 set-up transactions and exited with status 101 after
57 seconds: creating the verifier checkpoint account failed in simulation with "already in use", because that
address is derived from the paying key, a seed and the verifier id, and run 1 had created it with the same paying
key. Nothing was sent after that. Between 10:23Z and 12:44Z the lead reported run 2 as still running; that was wrong.
The cause was a completion check that matched its own remote shell. Run 3 used a fresh paying key and no runner
change. Two partial test pools from runs 1 and 2 remain on devnet; their records are on the build host and are not
committed here.

## Limits

- One pool, one deposit, one transfer, one withdrawal, an honest prover and wallet; no negative cases were sent.
- plan.json and setup-identities.json list a verifier key 56YCFQ3Y... generated at planning time and never used. The
  verifier actually used is 35BfAwsD..., as program-hashes.json and the transaction logs show.
- The three older devnet pools were not exercised after the Pool upgrade; the statement that they keep working rests
  on the local rehearsal only (item 5 correction).
- Devnet only. Mainnet is not approved.
- No endpoint or key material is in this directory (searched before commit). All keys are retained on the build host.
