# Round 26 axiom audit

Final compiled sources only (see COMPILES.json for the exact output).

| Theorem | Logical axioms | Mapped pinned emitted declarations |
|---|---|---|
| `AspisRefine.BorrowFix26Plug.layer2_of_local26` | propext, Classical.choice, Quot.sound | 4: `solana_pubkey.Pubkey`, `alloc.rc.Rc`, `core.cell.RefCell`, `solana_sdk_ids.system_program.id` |
| `deposit_layer2_plug26`, `deposit_layer2_plug26_genesis`, `deposit_layer2_plug26_rollover` | same three | 54 externals of the pinned AspisX2 emission, named by the statement and the handler body they mention. Includes the System builders (`create_account`, `allocate`, `assign`, `transfer` and the seeded forms) that `systemCall5` names and `Rent.get`, `Rent.is_exempt`, `Rent.minimum_balance`, `AccountInfo.impl.lamports`. Fifty-one of the names were found by text search in the pinned FunsExternal/TypesExternal files; the other three (`Pubkey` equality, `Pubkey` as-ref, `bpf_loader_upgradeable.id`) are declared inside nested namespaces and appear in the round 23 and round 25 axiom outputs under the same names |
| `AspisRefine.BorrowFix26.metas_clause_not_frames26`, `gap_tree_violates_S26` | propext, Quot.sound | `solana_pubkey.Pubkey`, `alloc.rc.Rc`, `core.cell.RefCell` |
| `layout26_constants` | none | none |
| `emitted_genesis_count26`, `emitted_rollover_count26` | propext, Classical.choice, Quot.sound | none |

No sorryAx, no ofReduceBool, no axiom declared by a non-emission module.
