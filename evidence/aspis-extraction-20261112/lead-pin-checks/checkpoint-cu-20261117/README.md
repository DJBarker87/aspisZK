# Pool checkpoint compute: the cost grows with the number of occupied lanes and passes 1.4M at three (17 November 2026)

Status: target not yet established. Lead (zk-73) record. These are measured local simulations plus a source reading.
Nothing here is proved.

## Finding

The pinned Pool's checkpoint instruction (AS8C) cannot complete within Solana's 1,400,000 compute-unit transaction
limit once three or more of the eight lanes hold notes. This is a liveness defect in the on-chain Pool, not a
soundness defect:
- after it, no new checkpoint can be made;
- notes created after the last successful checkpoint cannot be spent, because spends anchor to the retained
  checkpoint root.
The client, the prover and the proofs are not involved.

## Evidence

**Measured.** The measurements simulate the PINNED Pool ELF (pool.sha256 gives ef97f4f2…6a3e, equal to the pin
record) on a local solana-test-validator, with the requested limit at 1,400,000 (matrix.py, baseline.py,
matrix-results.json; host lane POOLCU-1). The results:

| Occupied lanes | Units consumed | Result |
| ---: | ---: | --- |
| 0 | 185,593 | rejected: no progress (expected) |
| 1 | 597,515 | success |
| 2 | 1,004,970 | success |
| 3 to 8 | 1,400,000 | ProgramFailedToComplete (meter exhausted) |

More results:
- Long (257-leaf) lanes cost the same as one-leaf lanes: 597,461 and 1,004,893. So the cost is per occupied lane,
  not per leaf.
- Unchanged lanes with history cost the same (1,004,971 for two). So the cost does not depend on what changed since
  the last checkpoint.
- The retained WALLET-4 state (3 occupied) reproduces the failure (baseline-simulation.json).
- The approximate cost is 185,000 + 407,000 × (occupied lanes).

**Read from source** (aspis-next dd3a383a63f; the Pool is unchanged since the frozen emission):
- plan_pair_forest_checkpoint_accounts_v1 (pair_forest.rs 893-912) decodes all eight lanes through
  decode_checkpoint_lanes_box_v1 and decode_lane_account (549-586).
- decode_lane_account uses the generic strict codec decode_pool_v1_pair_forest_lane_state_v1 with
  POOL_V1_PAIR_EMPTY_ROOTS. The codec re-validates each lane's stored root and frontier relation, which means hashing
  a full path per occupied lane.
- The cheaper invariant decode (decode_lane_account_from_program_invariant_v1, from 598) exists only for terminal and
  deposit under audit features. The source comment says "Checkpoint keeps the generic strict codec".

**Estimated, not measured.** Notes land in lanes determined by their commitments, so they are effectively spread
evenly across the eight lanes. A pool with a handful of notes will usually have three or more lanes occupied. The
devnet Pool's current occupancy was not read: the lane stopped before that step, and nothing was sent to devnet.

## Mitigations (none implemented)

- A client-side mitigation is not possible. The checkpoint must take all eight lanes, and a lane's occupancy is not
  under any party's control without violating K3.
- On chain, the checkpoint could decode lanes with the Pool-owned-invariant codec, as round 2g did for the deposit's
  repeated stored-root validation, or it could be split across transactions. Either is an on-chain change: a Pool
  redeploy, a new emission, and re-keying of the Pool-side proofs. It goes to the owner.
