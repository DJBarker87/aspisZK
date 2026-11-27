# Round 25 axiom audit

The final audit module `AspisWithdrawAudit25` (attempt `BFIX25-audit-01`, exit 0) prints the closure of each new top declaration. Every closure contains the three permitted logical axioms and only declarations of the pinned AspisX1/AspisX2 external files; none contains `sorryAx` or `ofReduceBool`. The largest closures (joint witness, Statement25 proof, Layer 2 consequence) contain 63 pinned declarations, the same set as the accepted [round 24 audit](../BORROW-FIX-ROUND24-20261118-evidence/AXIOMS.md), whose table of trust rows applies unchanged; the union over all fifteen closures contains no declaration outside that set. A listed declaration does not assert that its call was reached. The literal outputs are in COMPILES.json.

| Declaration | permitted logical axioms | pinned external declarations |
|---|---|---|
| `AspisRefine.BorrowFix25.registry_auth25` | 3 | 26 |
| `AspisRefine.BorrowFix25.complete_observed25` | 3 | 63 |
| `AspisRefine.BorrowFix25.closed_groups25` | 3 | 2 |
| `AspisRefine.BorrowFix25.relative_coherent25` | 3 | 63 |
| `AspisRefine.BorrowFix25.from_entry_program25` | 3 | 5 |
| `AspisRefine.BorrowFix25.decode_of_result_ok25` | 3 | 1 |
| `AspisRefine.BorrowFix25.authenticate_v2_entry25` | 3 | 17 |
| `AspisRefine.BorrowFix25.v1_branch_entry25` | 3 | 17 |
| `AspisRefine.BorrowFix25.authenticated_registered25` | 3 | 17 |
| `AspisRefine.BorrowFix25.dispatch_registered25` | 3 | 19 |
| `AspisRefine.BorrowFix25.withdraw_layer1_25` | 3 | 63 |
| `AspisRefine.BorrowFix25.statement25_to18` | 3 | 63 |
| `AspisRefine.BorrowFix25.registered_of_legacy25` | 3 | 7 |
| `AspisRefine.BorrowFix25.relative_whole_and_consistent25` | 3 | 63 |
| `AspisRefine.BorrowFix25.withdraw_layer2_with_debit25` | 3 | 63 |

Union of pinned external declarations over the audit: 63.
