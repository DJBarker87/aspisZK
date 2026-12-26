# Native and SPL payment histories on V2-PIN-6

I applied both [pool theorems](closeout/Pool6.lean) to experiments in which a prescribed sequence of oracle replies leads to a payout. For each experiment I constructed the ordered ledger, the correspondence between payments and verifier calls and a sample of positive probability, conditional on the execution and replay data below. The pool checks expiry at the terminal instruction. Each payment takes one transaction for verification and settlement after proof staging.

## The SPL history

A withdrawal instruction mentions only part of the state of the pool. In particular, a previous transfer leaves a 48-byte nullifier marker at an address that need not occur in the withdrawal accounts. Reconstructing every other address as empty loses that marker. There is a second difficulty with using the [withdrawal capture](compose5/Accounts.lean) for initialisation. The vault held 970,000 base units at capture, whereas the history starts with an empty vault.

I used a [sequence of states over all addresses](jointwit/SplPath.lean) with the same custody reference throughout. The reference is the vault account immediately after initialisation. I required zero initial token balance and used the final state of each instruction as the initial state of the next.

| Event | Ledger entry | Submission |
|---|---|---|
| 0 | Deposit 1,000,000 base units in lane 0 | |
| 1 | Checkpoint with the deposit | |
| 2 | Transfer with output lane 3 | 0 |
| 3 | Checkpoint including the transfer output | |
| 4 | Withdrawal with output lane 3 and positive payout | 1 |

From successful executions and the adopted Solana library assumptions I proved that the transfer marker survives the second checkpoint and the withdrawal. Both markers are present at the end and their identifiers differ. I also proved that neither instruction had expired. Both calls occur in one consistent oracle log. In the [ordered ledger](jointwit/SplLedger.lean) I used the payment decoded from each actual verifier call, with the corresponding deposit and checkpoint data. The ledger charge is at most 8,192, leaving 2⁹⁶ − 8,192 for external work.

## The native history

I used the [three-event execution](jointwit/Settlement.lean) with one submission. The vault starts with 890,880 lamports. A deposit adds 1,000,000,000 lamports, followed by a checkpoint and a withdrawal paying 250,000,000 to the recipient and 37,000,000 in fees. The vault retains 713,890,880. The withdrawal uses submission 0 and meets the expiry check. The ledger charge is at most 4,096.

## The wallet and the pool

In [both experiments](jointwit/Native.lean) the client requests the recorded wallet withdrawal and makes the prescribed oracle queries. The submission slots contain the verifier calls from the physical history. The wallet request and the submitted payments can differ. The wallet runs its workers in order and publishes the complete sweep for a ready job.

I used the replay tape to obtain a sample in the support with exactly the prescribed replies. On every other trace the ledger is empty. In the native instance the probability of a redirect is at most 2⁻¹⁶⁰ because even reaching settlement requires the prescribed trace. This estimate depends on that choice of experiment. In each instance the statistical distance for the wallet transcript is below 2⁻¹³⁰. In a separate fresh run on the wallet request the probability of no verifier-accepted publication is below 4.208 × 10⁻⁹.

The [joint results](jointwit/Joint.lean), `V2.JointWitness.joint_native` and `joint_spl`, apply `V2.Closeout.native_pool6` and `spl_pool6` respectively. Each conclusion includes the corresponding funds, redirect, browser, retry, transcript and expiry statements. The ledger charges count model work. The [signed wallet measurements](NOTICES.md) use Solana compute units.

## Premises and reproduction

A concrete witness still requires the native payout and initialisation data or the five linked SPL executions, including the account copies, accepted and forwarded verifier accounts, uniqueness conditions and a replay tape covering the logged requests. I assumed the [library and allocation conditions](TRUST-V2.md), the native liveness conditions, the accounting of the wire algorithm and the owner preimage and nullifier collision assumptions at that cost. The construction uses the fixed wallet request above. An end-to-end instance with the wallet producing each submitted payment would also require matching its arguments and receipts to those calls.

I checked the [five files](jointwit/runs6.tsv) separately in 13.63 seconds with peak process RSS of 5,435,520 KiB. Both joint statements use exactly the 86 names in the [PIN-6 baseline](auditfix/axioms-pin6.tsv). The [audit](jointwit/axioms6.tsv) includes the supporting statements. For a focused check, follow the [wallet build instructions](KEYS13.md#reproduction) with a fresh `jointwit` package and the matching Pool6 cache. Check Native before Settlement, SplPath before SplLedger and both branches before Joint.
