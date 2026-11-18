# Complete executed round-7 audit

Receipt W/receipts/BFIX7-audit-01, revision ad87e6d51302a428bc41cf69cf406dc8e3456b44; source SHA256 feb13a17394bd699373d2d82b981108c4c812b46e95bce669bd3ccad52b44cc6. Every new theorem is checked here.

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/bfix/objs-x21:/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/sraw/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
feb13a17394bd699373d2d82b981108c4c812b46e95bce669bd3ccad52b44cc6  /home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalAudit7.lean
ad87e6d51302a428bc41cf69cf406dc8e3456b44
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalAudit7.lean:34:42: warning: This simp argument is unused:
  ne 2 3 (by decide)

Hint: Omit it from the simp argument list.
  [apply] simp [sequenceSum17, freshObservations7, freshRoots7, wrap7, call7, transferCallN7, plainIx6,
    scopedReceipts16, deposits16, debits16, contribution, prog, ne 0 1 (by decide), ne 3 2 (by decide),
    ne 2 4 (by decide), ne 4 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'AspisRefine.BorrowFix7Audit.fresh_totals7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.RefCell]
AspisRefine.BorrowFix7.transfer_physical7 : ∀ (pool token src mint dst authority key : solana_pubkey.Pubkey)
  (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (different : pool ≠ token)
  (b a : AspisX2.PhysicalAccountState) (domain : AspisRefine.Pool.VaultCons.NonNative3 token (b key))
  (width : (↑(a key).copied_data.deref).length = 165)
  (effect :
    AspisRefine.Pool.VaultCons.RawEffect3 (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst 1) key (b key)
      (a key)),
  have root :=
    AspisRefine.BorrowFix7.wrap7 outer pool b a
      (AspisRefine.BorrowFix7.transfer7 inner token src mint dst authority b a);
  AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key (AspisRefine.BorrowFix6Corrected.committed6 root)
    [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token [] root]
'AspisRefine.BorrowFix7.transfer_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7.quiet_physical7 : ∀ (pool token program key : solana_pubkey.Pubkey)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (np : program ≠ pool) (nt : program ≠ token)
  (s : AspisX2.PhysicalAccountState),
  have root := AspisRefine.BorrowFix7.wrap7 infos program s s (AspisRefine.Payment.Execution21.atom s s);
  AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key (AspisRefine.BorrowFix6Corrected.committed6 root)
    [[]]
'AspisRefine.BorrowFix7.quiet_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7.named_distinct7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks) (i j : Fin 7)
  (different : i ≠ j), ks i ≠ ks j
'AspisRefine.BorrowFix7.named_distinct7' depends on axioms: [solana_pubkey.Pubkey]
AspisRefine.BorrowFix7.stage_vault7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (v s d : Aeneas.Std.U8) (fee : Aeneas.Std.U64),
  AspisRefine.BorrowFix7.stage7 ks v s d fee (ks 2) = AspisRefine.BorrowFix5.account5 (ks 1) v
'AspisRefine.BorrowFix7.stage_vault7' depends on axioms: [propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey]
AspisRefine.BorrowFix7.roots_physical7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (i : Fin 3),
  AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2)
    (AspisRefine.BorrowFix6Corrected.committed6 (AspisRefine.BorrowFix7.roots7 ks infos i))
    [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 (ks 1) [] (AspisRefine.BorrowFix7.roots7 ks infos i)]
'AspisRefine.BorrowFix7.roots_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7.joint_premises7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  (↑(AspisRefine.BorrowFix7.states7 ks 0 (ks 2)).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 (AspisRefine.BorrowFix7.transactions7 ks infos)
        (AspisRefine.BorrowFix7.states7 ks 0) (AspisRefine.BorrowFix7.states7 ks 4) ∧
      List.Forall₂ (AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
          (AspisRefine.BorrowFix7.transactions7 ks infos) (AspisRefine.BorrowFix7.observations7 ks infos) ∧
        (∀ (i : Fin 5),
            AspisRefine.Pool.VaultCons.vaultAmount1 (AspisRefine.BorrowFix7.states7 ks i (ks 2)) =
              Option.some [1, 2, 1, 0, 0][↑i]) ∧
          (AspisRefine.BorrowFix7.failure7 ks infos).1.committed = Bool.false ∧
            ↑((AspisRefine.BorrowFix7.failure7 ks infos).1.rolledBack (ks 6)).copied_lamports + 1 =
                ↑((AspisRefine.BorrowFix7.failure7 ks infos).1.before (ks 6)).copied_lamports ∧
              ∀ (k : solana_pubkey.Pubkey),
                k ≠ ks 6 →
                  (AspisRefine.BorrowFix7.failure7 ks infos).1.rolledBack k =
                    (AspisRefine.BorrowFix7.failure7 ks infos).1.before k
'AspisRefine.BorrowFix7.joint_premises7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7.joint_satisfier7 : ∀ (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes),
  ∃ ks,
    Function.Injective ks ∧
      ∀ (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
        (↑(AspisRefine.BorrowFix7.states7 ks 0 (ks 2)).copied_data.deref).length = 165 ∧
          AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 (AspisRefine.BorrowFix7.transactions7 ks infos)
              (AspisRefine.BorrowFix7.states7 ks 0) (AspisRefine.BorrowFix7.states7 ks 4) ∧
            List.Forall₂ (AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
              (AspisRefine.BorrowFix7.transactions7 ks infos) (AspisRefine.BorrowFix7.observations7 ks infos)
'AspisRefine.BorrowFix7.joint_satisfier7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes]
AspisRefine.BorrowFix7Proof.data_amount7 : ∀ (b a : AspisX2.account_write.AccountCopyV1)
  (h : a.copied_data = b.copied_data),
  AspisRefine.Pool.VaultCons.vaultAmount1 a = AspisRefine.Pool.VaultCons.vaultAmount1 b
'AspisRefine.BorrowFix7Proof.data_amount7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Proof.width_amount7 : ∀ (a : AspisX2.account_write.AccountCopyV1)
  (h : (↑a.copied_data.deref).length = 165),
  AspisRefine.Pool.VaultCons.vaultAmount1 a = Option.some (AspisRefine.Pool.VaultCons.ledgerValue3 a)
'AspisRefine.BorrowFix7Proof.width_amount7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Proof.token_ledger7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (r : AspisRefine.Pool.VaultCons.Receipt1) (op : AspisRefine.Pool.VaultCons.AmountOp3)
  (b a : AspisX2.account_write.AccountCopyV1) (program : r.1.program_id = token)
  (decoded : AspisRefine.Pool.VaultCons.instructionOp3 r = Option.some op)
  (effect : AspisRefine.Pool.VaultCons.RawEffect3 op key b a)
  (scope :
    (pool ∈ r.2 →
        (∃ src dst n, op = AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst n) ∨
          op = AspisRefine.Pool.VaultCons.AmountOp3.unchanged) ∧
      (pool ∉ r.2 → (AspisRefine.Pool.VaultCons.movement3 key op).2 = 0)),
  AspisRefine.Pool.VaultCons.ledgerValue3 a + (AspisRefine.Pool.VaultCons.contribution4 pool token key r).2.1 =
    AspisRefine.Pool.VaultCons.ledgerValue3 b + (AspisRefine.Pool.VaultCons.contribution4 pool token key r).1 +
      (AspisRefine.Pool.VaultCons.contribution4 pool token key r).2.2
'AspisRefine.BorrowFix7Proof.token_ledger7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Proof.tree_accounting7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (e : AspisRefine.Payment.Execution21) (anc : List solana_pubkey.Pubkey)
  (endpoints : AspisRefine.BorrowFix4.Endpoints4 pool token anc e)
  (frames : AspisRefine.BorrowFix4.Frames4 pool token key anc e)
  (nested : AspisRefine.BorrowFix4.Nested4 pool token anc e)
  (effects : AspisRefine.BorrowFix4.TokenEffects4 pool token key anc e)
  (scope : AspisRefine.BorrowFix4.Scope4 pool token key anc e) (width : (↑(e.pre key).copied_data.deref).length = 165),
  (↑(e.post key).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultCons.ledgerValue3 (e.post key) +
        AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key
          (AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token anc e) =
      AspisRefine.Pool.VaultCons.ledgerValue3 (e.pre key) +
          AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key
            (AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token anc e) +
        AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key
          (AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token anc e)
'AspisRefine.BorrowFix7Proof.tree_accounting7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Proof.roots_accounting7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (es : List AspisRefine.Payment.Execution21) (b a : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Payment.Thread21 es b a)
  (physical :
    ∀ e ∈ es,
      AspisRefine.BorrowFix4.Endpoints4 pool token [] e ∧
        AspisRefine.BorrowFix4.Frames4 pool token key [] e ∧
          AspisRefine.BorrowFix4.Nested4 pool token [] e ∧
            AspisRefine.BorrowFix4.TokenEffects4 pool token key [] e ∧
              AspisRefine.BorrowFix4.Scope4 pool token key [] e)
  (width : (↑(b key).copied_data.deref).length = 165),
  (↑(a key).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultCons.ledgerValue3 (a key) +
        AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key
          (List.flatMap (AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token []) es) =
      AspisRefine.Pool.VaultCons.ledgerValue3 (b key) +
          AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key
            (List.flatMap (AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token []) es) +
        AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key
          (List.flatMap (AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token []) es)
'AspisRefine.BorrowFix7Proof.roots_accounting7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Proof.transaction_accounting7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (rss : List (List AspisRefine.Pool.VaultCons.Receipt1))
  (physical : AspisRefine.BorrowFix4.PhysicalTransaction4 pool token key t rss)
  (rollback : t.1.committed = Bool.false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)
  (width : (↑(t.1.before key).copied_data.deref).length = 165),
  (↑(t.1.after key).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultCons.ledgerValue3 (t.1.after key) +
        AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key rss.flatten =
      AspisRefine.Pool.VaultCons.ledgerValue3 (t.1.before key) +
          AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key rss.flatten +
        AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key rss.flatten
'AspisRefine.BorrowFix7Proof.transaction_accounting7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Proof.sequence_accounting7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (obs : AspisRefine.Pool.VaultCons.Observations1) (b a : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts b a)
  (physical :
    List.Forall₂
      (fun t rs =>
        AspisRefine.BorrowFix4.PhysicalTransaction4 pool token key t rs ∧
          (t.1.committed = Bool.false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data))
      ts obs)
  (width : (↑(b key).copied_data.deref).length = 165),
  (↑(a key).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultCons.ledgerValue3 (a key) +
        AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
          (AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key) obs =
      AspisRefine.Pool.VaultCons.ledgerValue3 (b key) +
          AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
            (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key) obs +
        AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
          (AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key) obs
'AspisRefine.BorrowFix7Proof.sequence_accounting7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Proof.layer2_proved7 : AspisRefine.BorrowFix6Corrected.Layer2Statement
'AspisRefine.BorrowFix7Proof.layer2_proved7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7.joint_conclusion7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix4.SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (AspisRefine.BorrowFix7.observations7 ks infos)
    (AspisRefine.BorrowFix7.states7 ks 0) (AspisRefine.BorrowFix7.states7 ks 4)
'AspisRefine.BorrowFix7.joint_conclusion7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7.joint_totals7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
        (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 (ks 0) (ks 1) (ks 2))
        (AspisRefine.BorrowFix7.observations7 ks infos) =
      1 ∧
    AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
        (AspisRefine.Pool.VaultCons.Hybrid16.debits16 (ks 0) (ks 1) (ks 2))
        (AspisRefine.BorrowFix7.observations7 ks infos) =
      2
'AspisRefine.BorrowFix7.joint_totals7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.zero_flow_bad7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (b a : AspisX2.PhysicalAccountState) (hb : AspisRefine.Pool.VaultCons.vaultAmount1 (b key) = Option.some 1)
  (ha : AspisRefine.Pool.VaultCons.vaultAmount1 (a key) = Option.some 0),
  ¬AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key [[]] b a
'AspisRefine.BorrowFix7Teeth.zero_flow_bad7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Teeth.nil_bad7 : ∀ (pool token key : solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState)
  (hb : AspisRefine.Pool.VaultCons.vaultAmount1 (b key) = Option.some 1)
  (ha : AspisRefine.Pool.VaultCons.vaultAmount1 (a key) = Option.some 0),
  ¬AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key [] b a
'AspisRefine.BorrowFix7Teeth.nil_bad7' depends on axioms: [propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Teeth.tooth_width7 : ∀ (pool token key : solana_pubkey.Pubkey),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.width pool token key
'AspisRefine.BorrowFix7Teeth.tooth_width7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_initial7 : ∀ (pool token key : solana_pubkey.Pubkey),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.initial pool token key
'AspisRefine.BorrowFix7Teeth.tooth_initial7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_thread7 : ∀ (pool token key : solana_pubkey.Pubkey),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.thread pool token key
'AspisRefine.BorrowFix7Teeth.tooth_thread7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_entry7 : ∀ (pool token key : solana_pubkey.Pubkey),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.entry pool token key
'AspisRefine.BorrowFix7Teeth.tooth_entry7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_rootThread7 : ∀ (pool token key : solana_pubkey.Pubkey),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.rootThread pool token key
'AspisRefine.BorrowFix7Teeth.tooth_rootThread7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_rollback7 : ∀ (pool token key : solana_pubkey.Pubkey),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.rollback pool token key
'AspisRefine.BorrowFix7Teeth.tooth_rollback7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.zero_root_bad7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (b a : AspisX2.PhysicalAccountState) (hb : AspisRefine.Pool.VaultCons.vaultAmount1 (b key) = Option.some 1)
  (ha : AspisRefine.Pool.VaultCons.vaultAmount1 (a key) = Option.some 0),
  ¬AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key [[[]]] b a
'AspisRefine.BorrowFix7Teeth.zero_root_bad7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Teeth.root_tooth7 : ∀ (dropped : AspisRefine.BorrowFix7Teeth.Clause7)
  (pool token key : solana_pubkey.Pubkey) (root : AspisRefine.Payment.Execution21)
  (pre : root.pre = AspisRefine.BorrowFix5.state5 token 1#u8)
  (post : root.post = AspisRefine.BorrowFix5.state5 token 0#u8)
  (rules : AspisRefine.BorrowFix7Teeth.rootExcept7 dropped pool token key root)
  (success : AspisRefine.BorrowFix6Corrected.AllCallsSucceeded root)
  (empty : AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token [] root = []),
  AspisRefine.BorrowFix7Teeth.Tooth7 dropped pool token key
'AspisRefine.BorrowFix7Teeth.root_tooth7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_endpoints7 : ∀ (pool token foreign key : solana_pubkey.Pubkey) (np : foreign ≠ pool)
  (nt : foreign ≠ token) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.endpoints pool token key
'AspisRefine.BorrowFix7Teeth.tooth_endpoints7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_frames7 : ∀ (pool token foreign key : solana_pubkey.Pubkey) (np : foreign ≠ pool)
  (nt : foreign ≠ token) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.frames pool token key
'AspisRefine.BorrowFix7Teeth.tooth_frames7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_nested7 : ∀ (pool token foreign key : solana_pubkey.Pubkey) (pt : pool ≠ token)
  (np : foreign ≠ pool) (nt : foreign ≠ token) (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.nested pool token key
'AspisRefine.BorrowFix7Teeth.tooth_nested7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.full_implies_except7 : ∀ (dropped : AspisRefine.BorrowFix7Teeth.Clause7)
  (pool token key : solana_pubkey.Pubkey) (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (rs : List (List AspisRefine.Pool.VaultCons.Receipt1))
  (h : AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key t rs),
  AspisRefine.BorrowFix7Teeth.transactionExcept7 dropped pool token key t rs
'AspisRefine.BorrowFix7Teeth.full_implies_except7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.no_single_allSuccess7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (obs : AspisRefine.Pool.VaultCons.Observations1) (b a : AspisX2.PhysicalAccountState)
  (width : (↑initial.copied_data.deref).length = 165) (image : b key = initial)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts b a)
  (physical :
    List.Forall₂
      (fun t rs =>
        AspisRefine.BorrowFix4.PhysicalTransaction4 pool token key t rs ∧
          (t.1.committed = Bool.false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data))
      ts obs),
  AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key obs b a
'AspisRefine.BorrowFix7Teeth.no_single_allSuccess7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.transfer_contribution7 : ∀ (pool token key src mint dst authority : solana_pubkey.Pubkey)
  (anc : List solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultCons.contribution4 pool token key
      (AspisRefine.BorrowFix2.transferOne2 token src mint dst authority, anc) =
    if src = dst then (0, 0, 0)
    else
      if pool ∈ anc then (if dst = key then 1 else 0, if src = key then 1 else 0, 0)
      else (0, 0, if dst = key then 1 else 0)
'AspisRefine.BorrowFix7Teeth.transfer_contribution7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Teeth.single_premises7 : ∀ (dropped : AspisRefine.BorrowFix7Teeth.Clause7)
  (pool token key : solana_pubkey.Pubkey) (root : AspisRefine.Payment.Execution21)
  (rs : List (List AspisRefine.Pool.VaultCons.Receipt1)) (width : (↑(root.pre key).copied_data.deref).length = 165)
  (rules : AspisRefine.BorrowFix7Teeth.rootExcept7 dropped pool token key root)
  (receipts :
    AspisRefine.BorrowFix7Teeth.retain7 dropped AspisRefine.BorrowFix7Teeth.Clause7.receipts
      (rs = [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token [] root]))
  (success :
    AspisRefine.BorrowFix7Teeth.retain7 dropped AspisRefine.BorrowFix7Teeth.Clause7.allSuccess
      (AspisRefine.BorrowFix6Corrected.AllCallsSucceeded root)),
  AspisRefine.BorrowFix7Teeth.premisesExcept7 dropped pool token key (root.pre key)
    [AspisRefine.BorrowFix6Corrected.committed6 root] [rs] root.pre root.post
'AspisRefine.BorrowFix7Teeth.single_premises7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.numeric_bad7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (obs : AspisRefine.Pool.VaultCons.Observations1) (b a : AspisX2.PhysicalAccountState) (n m d w : ℕ)
  (hb : AspisRefine.Pool.VaultCons.vaultAmount1 (b key) = Option.some n)
  (ha : AspisRefine.Pool.VaultCons.vaultAmount1 (a key) = Option.some m)
  (hd :
    AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17 (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key)
        obs =
      d)
  (hw :
    AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17 (AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key)
        obs =
      w)
  (bad : m + w < n + d), ¬AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key obs b a
'AspisRefine.BorrowFix7Teeth.numeric_bad7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Teeth.withdrawal_except_effect7 : ∀ (pool token key mint dst authority : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (b a : AspisX2.PhysicalAccountState)
  (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.rootExcept7 AspisRefine.BorrowFix7Teeth.Clause7.effects pool token key
    (AspisRefine.BorrowFix7.wrap7 outer pool b a
      (AspisRefine.BorrowFix7.transfer7 inner token key mint dst authority b a))
'AspisRefine.BorrowFix7Teeth.withdrawal_except_effect7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_excess_withdrawal7 : ∀ (pool token key mint dst authority : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (kd : key ≠ dst) (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.effects pool token key
'AspisRefine.BorrowFix7Teeth.tooth_excess_withdrawal7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_foreign_debit7 : ∀ (pool token foreign key mint dst authority : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token) (kd : key ≠ dst)
  (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.scope pool token key
'AspisRefine.BorrowFix7Teeth.tooth_foreign_debit7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.root_except_of_full7 : ∀ (dropped : AspisRefine.BorrowFix7Teeth.Clause7)
  (pool token key : solana_pubkey.Pubkey) (root : AspisRefine.Payment.Execution21)
  (rs : List (List AspisRefine.Pool.VaultCons.Receipt1))
  (h :
    AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key (AspisRefine.BorrowFix6Corrected.committed6 root)
      rs),
  AspisRefine.BorrowFix7Teeth.rootExcept7 dropped pool token key root
'AspisRefine.BorrowFix7Teeth.root_except_of_full7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.outgoing_full7 : ∀ (pool token key mint dst authority : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (kd : key ≠ dst) (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  have b := AspisRefine.BorrowFix5.state5 token 1#u8;
  have a := AspisRefine.BorrowFix5.state5 token 0#u8;
  have root :=
    AspisRefine.BorrowFix7.wrap7 outer pool b a
      (AspisRefine.BorrowFix7.transfer7 inner token key mint dst authority b a);
  AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key (AspisRefine.BorrowFix6Corrected.committed6 root)
    [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token [] root]
'AspisRefine.BorrowFix7Teeth.outgoing_full7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_receipts7 : ∀ (pool token key mint dst authority : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (kd : key ≠ dst) (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.receipts pool token key
'AspisRefine.BorrowFix7Teeth.tooth_receipts7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_positional7 : ∀ (pool token key mint src authority : solana_pubkey.Pubkey)
  (sk : src ≠ key), AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.positional pool token key
'AspisRefine.BorrowFix7Teeth.tooth_positional7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.tooth_roots7 : ∀ (pool token key mint src authority : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (sk : src ≠ key) (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix7Teeth.Tooth7 AspisRefine.BorrowFix7Teeth.Clause7.roots pool token key
'AspisRefine.BorrowFix7Teeth.tooth_roots7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.committed_failed_child7 : ∀ (pool token foreign key : solana_pubkey.Pubkey)
  (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
  (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  have s := AspisRefine.BorrowFix5.state5 token 1#u8;
  have child := AspisRefine.BorrowFix7.call7 inner foreign s s (AspisRefine.Payment.Execution21.atom s s) Bool.false;
  have root := AspisRefine.BorrowFix7.call7 outer pool s s child;
  AspisRefine.BorrowFix7Teeth.transactionExcept7 AspisRefine.BorrowFix7Teeth.Clause7.allSuccess pool token key
      (AspisRefine.BorrowFix6Corrected.committed6 root) [[]] ∧
    ¬AspisRefine.BorrowFix6Corrected.AllCallsSucceeded root ∧
      AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key [[[]]] s s
'AspisRefine.BorrowFix7Teeth.committed_failed_child7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.transaction_no_root_success7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (rss : List (List AspisRefine.Pool.VaultCons.Receipt1))
  (physical : AspisRefine.BorrowFix7Teeth.PhysicalWithoutRootSuccess7 pool token key t rss)
  (rollback : t.1.committed = Bool.false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)
  (width : (↑(t.1.before key).copied_data.deref).length = 165),
  (↑(t.1.after key).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultCons.ledgerValue3 (t.1.after key) +
        AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key rss.flatten =
      AspisRefine.Pool.VaultCons.ledgerValue3 (t.1.before key) +
          AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key rss.flatten +
        AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key rss.flatten
'AspisRefine.BorrowFix7Teeth.transaction_no_root_success7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.sequence_no_root_success7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (obs : AspisRefine.Pool.VaultCons.Observations1) (b a : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts b a)
  (physical :
    List.Forall₂
      (fun t rs =>
        AspisRefine.BorrowFix7Teeth.PhysicalWithoutRootSuccess7 pool token key t rs ∧
          (t.1.committed = Bool.false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data))
      ts obs)
  (width : (↑(b key).copied_data.deref).length = 165),
  (↑(a key).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultCons.ledgerValue3 (a key) +
        AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
          (AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key) obs =
      AspisRefine.Pool.VaultCons.ledgerValue3 (b key) +
          AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
            (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key) obs +
        AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
          (AspisRefine.Pool.VaultCons.Hybrid16.credits16 pool token key) obs
'AspisRefine.BorrowFix7Teeth.sequence_no_root_success7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Teeth.no_single_rootSuccess7 : ∀ (pool token key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (obs : AspisRefine.Pool.VaultCons.Observations1) (b a : AspisX2.PhysicalAccountState)
  (width : (↑initial.copied_data.deref).length = 165) (image : b key = initial)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts b a)
  (physical :
    List.Forall₂
      (fun t rs =>
        AspisRefine.BorrowFix7Teeth.PhysicalWithoutRootSuccess7 pool token key t rs ∧
          (t.1.committed = Bool.false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data))
      ts obs),
  AspisRefine.BorrowFix4.SolvencyConclusion4 pool token key obs b a
'AspisRefine.BorrowFix7Teeth.no_single_rootSuccess7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Fresh.transferN_decodes7 : ∀ (n : Aeneas.Std.U8)
  (token src mint dst authority : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultCons.instructionOp3
      (AspisRefine.BorrowFix7Fresh.transferN7 n token src mint dst authority, anc) =
    Option.some (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n)
'AspisRefine.BorrowFix7Fresh.transferN_decodes7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Fresh.transferN_physical7 : ∀ (n : Aeneas.Std.U8)
  (pool token src mint dst authority key : solana_pubkey.Pubkey)
  (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (different : pool ≠ token)
  (b a : AspisX2.PhysicalAccountState) (domain : AspisRefine.Pool.VaultCons.NonNative3 token (b key))
  (width : (↑(a key).copied_data.deref).length = 165)
  (effect :
    AspisRefine.Pool.VaultCons.RawEffect3 (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n) key (b key)
      (a key)),
  have root :=
    AspisRefine.BorrowFix7.wrap7 outer pool b a
      (AspisRefine.BorrowFix7Fresh.transferCallN7 n inner token src mint dst authority b a);
  AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key (AspisRefine.BorrowFix6Corrected.committed6 root)
    [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token [] root]
'AspisRefine.BorrowFix7Fresh.transferN_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Fresh.byte_transferN7 : ∀ (n : Aeneas.Std.U8) (token src dst key : solana_pubkey.Pubkey)
  (distinct : src ≠ dst) (b a : Aeneas.Std.U8)
  (eqn :
    ↑a + (AspisRefine.Pool.VaultCons.movement3 key (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n)).2 =
      ↑b + (AspisRefine.Pool.VaultCons.movement3 key (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n)).1)
  (moves :
    AspisRefine.Pool.VaultCons.movement3 key (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n) ≠ (0, 0)),
  AspisRefine.Pool.VaultCons.RawEffect3 (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n) key
    (AspisRefine.BorrowFix5.account5 token b) (AspisRefine.BorrowFix5.account5 token a)
'AspisRefine.BorrowFix7Fresh.byte_transferN7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Fresh.freshRoots_physical7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (i : Fin 3),
  AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2)
    (AspisRefine.BorrowFix6Corrected.committed6 (AspisRefine.BorrowFix7Fresh.freshRoots7 ks infos i))
    [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 (ks 1) []
        (AspisRefine.BorrowFix7Fresh.freshRoots7 ks infos i)]
'AspisRefine.BorrowFix7Fresh.freshRoots_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Fresh.fresh_joint_premises7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  (↑(AspisRefine.BorrowFix7Fresh.freshStates7 ks 0 (ks 2)).copied_data.deref).length = 165 ∧
    AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 (AspisRefine.BorrowFix7Fresh.freshTransactions7 ks infos)
        (AspisRefine.BorrowFix7Fresh.freshStates7 ks 0) (AspisRefine.BorrowFix7Fresh.freshStates7 ks 4) ∧
      List.Forall₂ (AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
          (AspisRefine.BorrowFix7Fresh.freshTransactions7 ks infos)
          (AspisRefine.BorrowFix7Fresh.freshObservations7 ks infos) ∧
        (∀ (i : Fin 5),
            AspisRefine.Pool.VaultCons.vaultAmount1 (AspisRefine.BorrowFix7Fresh.freshStates7 ks i (ks 2)) =
              Option.some [0, 3, 2, 1, 1][↑i]) ∧
          (AspisRefine.BorrowFix7Fresh.freshFailure7 ks infos).1.committed = Bool.false ∧
            ↑((AspisRefine.BorrowFix7Fresh.freshFailure7 ks infos).1.rolledBack (ks 6)).copied_lamports + 1 =
                ↑((AspisRefine.BorrowFix7Fresh.freshFailure7 ks infos).1.before (ks 6)).copied_lamports ∧
              ∀ (k : solana_pubkey.Pubkey),
                k ≠ ks 6 →
                  (AspisRefine.BorrowFix7Fresh.freshFailure7 ks infos).1.rolledBack k =
                    (AspisRefine.BorrowFix7Fresh.freshFailure7 ks infos).1.before k
'AspisRefine.BorrowFix7Fresh.fresh_joint_premises7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Fresh.fresh_satisfier7 : ∀ (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes),
  ∃ ks,
    Function.Injective ks ∧
      ∀ (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
        (↑(AspisRefine.BorrowFix7Fresh.freshStates7 ks 0 (ks 2)).copied_data.deref).length = 165 ∧
          AspisRefine.Pool.VaultConfig.Sequence13.Transactions13
              (AspisRefine.BorrowFix7Fresh.freshTransactions7 ks infos) (AspisRefine.BorrowFix7Fresh.freshStates7 ks 0)
              (AspisRefine.BorrowFix7Fresh.freshStates7 ks 4) ∧
            List.Forall₂ (AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
              (AspisRefine.BorrowFix7Fresh.freshTransactions7 ks infos)
              (AspisRefine.BorrowFix7Fresh.freshObservations7 ks infos)
'AspisRefine.BorrowFix7Fresh.fresh_satisfier7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes]
AspisRefine.BorrowFix7Fresh.fresh_conclusion7 : ∀ (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  (infos : Fin 9 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
  AspisRefine.BorrowFix4.SolvencyConclusion4 (ks 0) (ks 1) (ks 2)
    (AspisRefine.BorrowFix7Fresh.freshObservations7 ks infos) (AspisRefine.BorrowFix7Fresh.freshStates7 ks 0)
    (AspisRefine.BorrowFix7Fresh.freshStates7 ks 4)
'AspisRefine.BorrowFix7Fresh.fresh_conclusion7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```

## Final real-shaped satisfier audit

Receipt W/receipts/BFIX7-realshape-03, revision 00cdbc7d1b5c2f5a5760c4f5687681e286f668ea.

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/bfix/objs-x21:/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/sraw/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
15939a697a00d110bd2c4d32fa87d693e45cf4c9347bc37d77a3bf6adb5c13ee  /home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean
00cdbc7d1b5c2f5a5760c4f5687681e286f668ea
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:114:24: warning: This simp argument is unused:
  firstSeven7

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, distinct 3 2 (by decide), distinct 2 3 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:114:61: warning: This simp argument is unused:
  distinct 2 3 (by decide)

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, firstSeven7, distinct 3 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:115:24: warning: This simp argument is unused:
  firstSeven7

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, distinct 3 2 (by decide), distinct 2 3 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:115:61: warning: This simp argument is unused:
  distinct 2 3 (by decide)

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, firstSeven7, distinct 3 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:129:24: warning: This simp argument is unused:
  firstSeven7

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, distinct 2 4 (by decide), distinct 4 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:130:24: warning: This simp argument is unused:
  firstSeven7

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, distinct 2 4 (by decide), distinct 4 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:142:24: warning: This simp argument is unused:
  firstSeven7

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, distinct 2 4 (by decide), distinct 4 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/bfix/src/AspisVaultPhysicalRealShape7.lean:143:24: warning: This simp argument is unused:
  firstSeven7

Hint: Omit it from the simp argument list.
  [apply] simp [movement3, distinct 2 4 (by decide), distinct 4 2 (by decide)]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.BorrowFix7Real.verifier_transfer_physical7 : ∀ (n : Aeneas.Std.U8)
  (pool token src mint dst authority key : solana_pubkey.Pubkey)
  (outer inner : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (verifier : solana_pubkey.Pubkey),
  verifier ≠ token →
    verifier ≠ pool →
      ∀ (vInfos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
        pool ≠ token →
          ∀ (b a : AspisX2.PhysicalAccountState),
            AspisRefine.Pool.VaultCons.NonNative3 token (b key) →
              (↑(a key).copied_data.deref).length = 165 →
                AspisRefine.Pool.VaultCons.RawEffect3 (AspisRefine.Pool.VaultCons.AmountOp3.transfer src dst ↑n) key
                    (b key) (a key) →
                  have root :=
                    AspisRefine.BorrowFix7.wrap7 outer pool b a
                      ((AspisRefine.BorrowFix7.call7 vInfos verifier b b (AspisRefine.Payment.Execution21.atom b b)).seq
                        (AspisRefine.BorrowFix7Fresh.transferCallN7 n inner token src mint dst authority b a));
                  AspisRefine.BorrowFix6Corrected.PhysicalTransaction pool token key
                    (AspisRefine.BorrowFix6Corrected.committed6 root)
                    [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 token [] root]
'AspisRefine.BorrowFix7Real.verifier_transfer_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Real.first_seven_injective7 : ∀ (ks : Fin 12 → solana_pubkey.Pubkey),
  Function.Injective ks → Function.Injective (AspisRefine.BorrowFix7Real.firstSeven7 ks)
'AspisRefine.BorrowFix7Real.first_seven_injective7' depends on axioms: [propext, Quot.sound, solana_pubkey.Pubkey]
AspisRefine.BorrowFix7Real.real_roots_physical7 : ∀ (ks : Fin 12 → solana_pubkey.Pubkey),
  Function.Injective ks →
    ∀ (infos : Fin 10 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (i : Fin 3),
      AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2)
        (AspisRefine.BorrowFix6Corrected.committed6 (AspisRefine.BorrowFix7Real.realRoots7 ks infos i))
        [AspisRefine.Pool.VaultCons.Hybrid16.scopedReceipts16 (ks 1) []
            (AspisRefine.BorrowFix7Real.realRoots7 ks infos i)]
'AspisRefine.BorrowFix7Real.real_roots_physical7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Real.real_joint_premises7 : ∀ (ks : Fin 12 → solana_pubkey.Pubkey),
  Function.Injective ks →
    ∀ (infos : Fin 10 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
      have k := AspisRefine.BorrowFix7Real.firstSeven7 ks;
      (↑(AspisRefine.BorrowFix7Fresh.freshStates7 k 0 (ks 2)).copied_data.deref).length = 165 ∧
        AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 (AspisRefine.BorrowFix7Real.realTransactions7 ks infos)
            (AspisRefine.BorrowFix7Fresh.freshStates7 k 0) (AspisRefine.BorrowFix7Fresh.freshStates7 k 4) ∧
          List.Forall₂ (AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
            (AspisRefine.BorrowFix7Real.realTransactions7 ks infos)
            (AspisRefine.BorrowFix7Real.realObservations7 ks infos)
'AspisRefine.BorrowFix7Real.real_joint_premises7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Real.twelve_arrays_distinct7 : Function.Injective AspisRefine.BorrowFix7Real.twelveArrays7
'AspisRefine.BorrowFix7Real.twelve_arrays_distinct7' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRefine.BorrowFix7Real.real_satisfier7 : AspisContracts.SdkTypeModels.poolPubkeyBytes →
  ∃ ks,
    Function.Injective ks ∧
      ∀ (infos : Fin 10 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
        (↑(AspisRefine.BorrowFix7Fresh.freshStates7 (AspisRefine.BorrowFix7Real.firstSeven7 ks) 0
                      (ks 2)).copied_data.deref).length =
            165 ∧
          AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 (AspisRefine.BorrowFix7Real.realTransactions7 ks infos)
              (AspisRefine.BorrowFix7Fresh.freshStates7 (AspisRefine.BorrowFix7Real.firstSeven7 ks) 0)
              (AspisRefine.BorrowFix7Fresh.freshStates7 (AspisRefine.BorrowFix7Real.firstSeven7 ks) 4) ∧
            List.Forall₂ (AspisRefine.BorrowFix6Corrected.PhysicalTransaction (ks 0) (ks 1) (ks 2))
              (AspisRefine.BorrowFix7Real.realTransactions7 ks infos)
              (AspisRefine.BorrowFix7Real.realObservations7 ks infos)
'AspisRefine.BorrowFix7Real.real_satisfier7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes]
AspisRefine.BorrowFix7Real.real_conclusion7 : ∀ (ks : Fin 12 → solana_pubkey.Pubkey),
  Function.Injective ks →
    ∀ (infos : Fin 10 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
      AspisRefine.BorrowFix4.SolvencyConclusion4 (ks 0) (ks 1) (ks 2)
        (AspisRefine.BorrowFix7Real.realObservations7 ks infos)
        (AspisRefine.BorrowFix7Fresh.freshStates7 (AspisRefine.BorrowFix7Real.firstSeven7 ks) 0)
        (AspisRefine.BorrowFix7Fresh.freshStates7 (AspisRefine.BorrowFix7Real.firstSeven7 ks) 4)
'AspisRefine.BorrowFix7Real.real_conclusion7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.BorrowFix7Real.real_totals7 : ∀ (ks : Fin 12 → solana_pubkey.Pubkey),
  Function.Injective ks →
    ∀ (infos : Fin 10 → Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo),
      AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
            (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 (ks 0) (ks 1) (ks 2))
            (AspisRefine.BorrowFix7Real.realObservations7 ks infos) =
          3 ∧
        AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
            (AspisRefine.Pool.VaultCons.Hybrid16.debits16 (ks 0) (ks 1) (ks 2))
            (AspisRefine.BorrowFix7Real.realObservations7 ks infos) =
          2
'AspisRefine.BorrowFix7Real.real_totals7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
