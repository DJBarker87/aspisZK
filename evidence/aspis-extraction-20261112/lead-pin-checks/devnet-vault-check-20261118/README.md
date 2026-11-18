# Devnet vault and mint freeze-authority observation (18 November 2026)

Status: target not yet established. Lead (zk-73) record of a read-only devnet observation. Nothing here is a proof, and
no transaction was sent. The owner authorised this check on 18 November (OWNER-DECISIONS-20261118 item 2).

## Scope

This covers the existing devnet Pool 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1. Its deployed ELF is the frozen-tree
Pool 0553a8bd..., not the current pin's. The check covers its three pools, one per mint in the demo records. The
addresses were derived with the deployed source's seeds (3d700effcab: aspis-pair-forest-master-v1,
aspis-pool-vault-token-v1, aspis-pool-vault-authority-v1), using `solana find-program-derived-address`. The
observation slot is in slot.txt (523544868). The raw account bytes are in accounts.jsonl, and their decoding under the
legacy Token layout is in decoded.json. The RPC endpoint is not recorded.

| Mint | Master | Vault | Vault authority PDA | Vault program owner | Token owner = PDA | State | Delegate | Delegated | Close authority | is_native | Amount | Mint freeze authority |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 7f9BSTpB… | CdzsqpUD… | JLq1PzoZ… | s7RVNS89… | Tokenkeg | yes | Initialized | none | 0 | none | none | 2000 | none |
| AdMvqBtn… | 8CdMfJQE… | CkCYPpo2… | BYwpUcje… | Tokenkeg | yes | Initialized | none | 0 | none | none | 1750 | none |
| BPV5Nvhs… | GLDF1UYQ… | ANQP2SB2… | 2ygUpkiP… | Tokenkeg | yes | Initialized | none | 0 | none | none | 2000 | none |

Full addresses are in accounts.jsonl.

## Reading

- Every vault satisfies VAULT-CONFIG's custody configuration: legacy Token owner, the expected mint, authority equal to
  the canonical vault-authority PDA, no delegate, delegated_amount 0, no close authority, and not native.
- No mint has a freeze authority. So for these three pools the freeze-authority availability trust (OWNER-DECISIONS
  item 1) is NOT incurred, and VAULT-CONFIG's freeze statement gives a state byte that never changes.
- Each mint's mint authority is the deploy payer CVZJcAv9…, which is the devnet test setup.
- The amounts are a current observation, not the initialisation-time image. VAULT-CONFIG round 1's physical link (the
  amount at AS8I) needs the initialisation transaction, or an observation at that slot; that is not covered here.
- These pools run the frozen-tree Pool, not the pin. The theorems concern the pin's emission. This observation checks
  the deployed accounts' configuration, which the Pool change does not alter, but not the deployed code.
- Deployment constant check for STATE-RAW (decidable): the devnet Pool program id 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1
  differs from the System program id 11111111111111111111111111111111. This discharges STATE-RAW's explicit hypothesis
  pool != System for this deployment.
