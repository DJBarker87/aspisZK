# DEVNET-A2 round 1

Status: target not yet established.

The runner completed the new-pool local flow: 427 successful finalized transactions,
including deposit, real-prover transfer and withdrawal, and both checkpoints. No devnet
or mainnet endpoint was accessed or transaction sent. Nothing here is a proof.

**The old-spend rejection expectation failed:** one valid old-pool local spend still
simulated successfully after the pinned Pool upgrade. It was never broadcast.

- [Lead report](REPORT.md)
- [Runner usage and exact lead commands](USAGE.md)
- [Endpoint-free plan and SOL estimates](PLAN.json)
- [Full CU, signature, slot and signed-byte hash table](CU.tsv)
- [Structured summary](SUMMARY.json)
- [Old-spend control and unmet obligation](OLD-SPEND.md)
- [Attempt and resource records](ATTEMPTS.md)
- [Input pins and source hashes](INPUTS.json)

Host state, keys and ledgers are retained under W/devnet-a2. Only public records and
source/scripts are exported here. The final expanded inventory is records/AUDIT-ALL.json.
