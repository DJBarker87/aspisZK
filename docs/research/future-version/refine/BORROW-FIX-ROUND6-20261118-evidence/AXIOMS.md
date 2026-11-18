# Round 6 executed axioms audits
Only clean attempts are accepted. Historical BFIX6 modules are superseded and do not support the corrected statement.

## BFIX6C-statement-01
```
'AspisRefine.BorrowFix6Corrected.Layer2Statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]

```

## BFIX6C-tools-02
```
'AspisRefine.BorrowFix6Corrected.seven_keys6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes]
'AspisRefine.BorrowFix6Corrected.fee_failure_satisfies6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.FiveInfos6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.five_infos_require_cells6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.empty_cells_stop6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.rollback_excludes_round5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.keys_of_arrays6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes]
'AspisRefine.BorrowFix6Corrected.key_arrays_distinct6' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.BorrowFix6Corrected.byte_transfer6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.BorrowFix6Corrected.transfer_physical6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.quiet_physical6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
'AspisRefine.BorrowFix6Corrected.failed_physical6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]

```
