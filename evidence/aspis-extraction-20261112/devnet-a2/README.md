# DEVNET-A2 round 1

Status: target not yet established.

Tool record only. No devnet or mainnet transaction is authorized or performed in this lane.
The runner is `crates/aspis-wallet/examples/devnet_a2.rs`, with the effect adapter in
`examples/devnet_a2_rpc.py` and `examples/devnet_a2/support.rs`.

The runner operates existing programs. Deployment, extension, upgrade and finalization
are external prerequisites. `rehearse.py` performs those operations only on a fresh
loopback validator under W/devnet-a2 and retains all keys, ledgers and accounts.

Validation and the lead handoff are being recorded in this directory. Pending results
must not be interpreted as a completed rehearsal. Nothing here is a proof.
