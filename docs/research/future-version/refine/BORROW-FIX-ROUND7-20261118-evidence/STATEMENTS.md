# Round 7 exact source and statement appendix
All paths below are additions. Line numbers belong to the source bytes hashed here. Full statements include every binder and definition used to interpret the local interface. No complete runtime refinement is claimed.

## docs/research/future-version/lean/refine/AspisVaultPhysicalAudit7.lean
SHA256 feb13a17394bd699373d2d82b981108c4c812b46e95bce669bd3ccad52b44cc6
```lean
   1  import AspisVaultPhysicalSatisfier7
   2  import AspisVaultPhysicalProof7
   3  import AspisVaultPhysicalConclusion7
   4  import AspisVaultPhysicalTeeth7
   5  import AspisVaultPhysicalFlowTeeth7
   6  import AspisVaultPhysicalBoundaryTeeth7
   7  import AspisVaultPhysicalFreshSatisfier7
   8
   9  noncomputable section
  10  namespace AspisRefine.BorrowFix7Audit
  11  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  12  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  13  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  14  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  15  open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
  16  open AspisRefine.BorrowFix7Fresh
  17  attribute [local instance] Classical.propDecidable
  18
  19  theorem fresh_totals7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  20      (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
  21      sequenceSum17 (deposits16 (ks 0) (ks 1) (ks 2)) (freshObservations7 ks infos) = 3 ∧
  22      sequenceSum17 (debits16 (ks 0) (ks 1) (ks 2)) (freshObservations7 ks infos) = 2 := by
  23    have ne := named_distinct7 ks h
  24    have prog (n : U8) (src dst : solana_pubkey.Pubkey) :
  25        (transferN7 n (ks 1) src (ks 5) dst (ks 5)).program_id = ks 1 := rfl
  26    have contribution (n : U8) (src dst : solana_pubkey.Pubkey) :
  27        contribution4 (ks 0) (ks 1) (ks 2) (transferN7 n (ks 1) src (ks 5) dst (ks 5),[ks 0]) =
  28        (if src = dst then (0,0,0) else (if dst = ks 2 then n.val else 0,if src = ks 2 then n.val else 0,0)) := by
  29      unfold contribution4 decodedFlow4
  30      rw [transferN_decodes7]
  31      simp [prog]
  32    simp [sequenceSum17,freshObservations7,freshRoots7,wrap7,call7,transferCallN7,plainIx6,scopedReceipts16,
  33      deposits16,debits16,contribution,prog,
  34      ne 0 1 (by decide),ne 3 2 (by decide),ne 2 3 (by decide),ne 2 4 (by decide),ne 4 2 (by decide)]
  35
  36  #print axioms fresh_totals7
  37  end AspisRefine.BorrowFix7Audit
  38  end
  39
  40  set_option pp.fullNames true
  41  set_option pp.piBinderNames true
  42
  43  #check @AspisRefine.BorrowFix7.transfer_physical7
  44  #print axioms AspisRefine.BorrowFix7.transfer_physical7
  45
  46  #check @AspisRefine.BorrowFix7.quiet_physical7
  47  #print axioms AspisRefine.BorrowFix7.quiet_physical7
  48
  49  #check @AspisRefine.BorrowFix7.named_distinct7
  50  #print axioms AspisRefine.BorrowFix7.named_distinct7
  51
  52  #check @AspisRefine.BorrowFix7.stage_vault7
  53  #print axioms AspisRefine.BorrowFix7.stage_vault7
  54
  55  #check @AspisRefine.BorrowFix7.roots_physical7
  56  #print axioms AspisRefine.BorrowFix7.roots_physical7
  57
  58  #check @AspisRefine.BorrowFix7.joint_premises7
  59  #print axioms AspisRefine.BorrowFix7.joint_premises7
  60
  61  #check @AspisRefine.BorrowFix7.joint_satisfier7
  62  #print axioms AspisRefine.BorrowFix7.joint_satisfier7
  63
  64  #check @AspisRefine.BorrowFix7Proof.data_amount7
  65  #print axioms AspisRefine.BorrowFix7Proof.data_amount7
  66
  67  #check @AspisRefine.BorrowFix7Proof.width_amount7
  68  #print axioms AspisRefine.BorrowFix7Proof.width_amount7
  69
  70  #check @AspisRefine.BorrowFix7Proof.token_ledger7
  71  #print axioms AspisRefine.BorrowFix7Proof.token_ledger7
  72
  73  #check @AspisRefine.BorrowFix7Proof.tree_accounting7
  74  #print axioms AspisRefine.BorrowFix7Proof.tree_accounting7
  75
  76  #check @AspisRefine.BorrowFix7Proof.roots_accounting7
  77  #print axioms AspisRefine.BorrowFix7Proof.roots_accounting7
  78
  79  #check @AspisRefine.BorrowFix7Proof.transaction_accounting7
  80  #print axioms AspisRefine.BorrowFix7Proof.transaction_accounting7
  81
  82  #check @AspisRefine.BorrowFix7Proof.sequence_accounting7
  83  #print axioms AspisRefine.BorrowFix7Proof.sequence_accounting7
  84
  85  #check @AspisRefine.BorrowFix7Proof.layer2_proved7
  86  #print axioms AspisRefine.BorrowFix7Proof.layer2_proved7
  87
  88  #check @AspisRefine.BorrowFix7.joint_conclusion7
  89  #print axioms AspisRefine.BorrowFix7.joint_conclusion7
  90
  91  #check @AspisRefine.BorrowFix7.joint_totals7
  92  #print axioms AspisRefine.BorrowFix7.joint_totals7
  93
  94  #check @AspisRefine.BorrowFix7Teeth.zero_flow_bad7
  95  #print axioms AspisRefine.BorrowFix7Teeth.zero_flow_bad7
  96
  97  #check @AspisRefine.BorrowFix7Teeth.nil_bad7
  98  #print axioms AspisRefine.BorrowFix7Teeth.nil_bad7
  99
 100  #check @AspisRefine.BorrowFix7Teeth.tooth_width7
 101  #print axioms AspisRefine.BorrowFix7Teeth.tooth_width7
 102
 103  #check @AspisRefine.BorrowFix7Teeth.tooth_initial7
 104  #print axioms AspisRefine.BorrowFix7Teeth.tooth_initial7
 105
 106  #check @AspisRefine.BorrowFix7Teeth.tooth_thread7
 107  #print axioms AspisRefine.BorrowFix7Teeth.tooth_thread7
 108
 109  #check @AspisRefine.BorrowFix7Teeth.tooth_entry7
 110  #print axioms AspisRefine.BorrowFix7Teeth.tooth_entry7
 111
 112  #check @AspisRefine.BorrowFix7Teeth.tooth_rootThread7
 113  #print axioms AspisRefine.BorrowFix7Teeth.tooth_rootThread7
 114
 115  #check @AspisRefine.BorrowFix7Teeth.tooth_rollback7
 116  #print axioms AspisRefine.BorrowFix7Teeth.tooth_rollback7
 117
 118  #check @AspisRefine.BorrowFix7Teeth.zero_root_bad7
 119  #print axioms AspisRefine.BorrowFix7Teeth.zero_root_bad7
 120
 121  #check @AspisRefine.BorrowFix7Teeth.root_tooth7
 122  #print axioms AspisRefine.BorrowFix7Teeth.root_tooth7
 123
 124  #check @AspisRefine.BorrowFix7Teeth.tooth_endpoints7
 125  #print axioms AspisRefine.BorrowFix7Teeth.tooth_endpoints7
 126
 127  #check @AspisRefine.BorrowFix7Teeth.tooth_frames7
 128  #print axioms AspisRefine.BorrowFix7Teeth.tooth_frames7
 129
 130  #check @AspisRefine.BorrowFix7Teeth.tooth_nested7
 131  #print axioms AspisRefine.BorrowFix7Teeth.tooth_nested7
 132
 133  #check @AspisRefine.BorrowFix7Teeth.full_implies_except7
 134  #print axioms AspisRefine.BorrowFix7Teeth.full_implies_except7
 135
 136  #check @AspisRefine.BorrowFix7Teeth.no_single_allSuccess7
 137  #print axioms AspisRefine.BorrowFix7Teeth.no_single_allSuccess7
 138
 139  #check @AspisRefine.BorrowFix7Teeth.transfer_contribution7
 140  #print axioms AspisRefine.BorrowFix7Teeth.transfer_contribution7
 141
 142  #check @AspisRefine.BorrowFix7Teeth.single_premises7
 143  #print axioms AspisRefine.BorrowFix7Teeth.single_premises7
 144
 145  #check @AspisRefine.BorrowFix7Teeth.numeric_bad7
 146  #print axioms AspisRefine.BorrowFix7Teeth.numeric_bad7
 147
 148  #check @AspisRefine.BorrowFix7Teeth.withdrawal_except_effect7
 149  #print axioms AspisRefine.BorrowFix7Teeth.withdrawal_except_effect7
 150
 151  #check @AspisRefine.BorrowFix7Teeth.tooth_excess_withdrawal7
 152  #print axioms AspisRefine.BorrowFix7Teeth.tooth_excess_withdrawal7
 153
 154  #check @AspisRefine.BorrowFix7Teeth.tooth_foreign_debit7
 155  #print axioms AspisRefine.BorrowFix7Teeth.tooth_foreign_debit7
 156
 157  #check @AspisRefine.BorrowFix7Teeth.root_except_of_full7
 158  #print axioms AspisRefine.BorrowFix7Teeth.root_except_of_full7
 159
 160  #check @AspisRefine.BorrowFix7Teeth.outgoing_full7
 161  #print axioms AspisRefine.BorrowFix7Teeth.outgoing_full7
 162
 163  #check @AspisRefine.BorrowFix7Teeth.tooth_receipts7
 164  #print axioms AspisRefine.BorrowFix7Teeth.tooth_receipts7
 165
 166  #check @AspisRefine.BorrowFix7Teeth.tooth_positional7
 167  #print axioms AspisRefine.BorrowFix7Teeth.tooth_positional7
 168
 169  #check @AspisRefine.BorrowFix7Teeth.tooth_roots7
 170  #print axioms AspisRefine.BorrowFix7Teeth.tooth_roots7
 171
 172  #check @AspisRefine.BorrowFix7Teeth.committed_failed_child7
 173  #print axioms AspisRefine.BorrowFix7Teeth.committed_failed_child7
 174
 175  #check @AspisRefine.BorrowFix7Teeth.transaction_no_root_success7
 176  #print axioms AspisRefine.BorrowFix7Teeth.transaction_no_root_success7
 177
 178  #check @AspisRefine.BorrowFix7Teeth.sequence_no_root_success7
 179  #print axioms AspisRefine.BorrowFix7Teeth.sequence_no_root_success7
 180
 181  #check @AspisRefine.BorrowFix7Teeth.no_single_rootSuccess7
 182  #print axioms AspisRefine.BorrowFix7Teeth.no_single_rootSuccess7
 183
 184  #check @AspisRefine.BorrowFix7Fresh.transferN_decodes7
 185  #print axioms AspisRefine.BorrowFix7Fresh.transferN_decodes7
 186
 187  #check @AspisRefine.BorrowFix7Fresh.transferN_physical7
 188  #print axioms AspisRefine.BorrowFix7Fresh.transferN_physical7
 189
 190  #check @AspisRefine.BorrowFix7Fresh.byte_transferN7
 191  #print axioms AspisRefine.BorrowFix7Fresh.byte_transferN7
 192
 193  #check @AspisRefine.BorrowFix7Fresh.freshRoots_physical7
 194  #print axioms AspisRefine.BorrowFix7Fresh.freshRoots_physical7
 195
 196  #check @AspisRefine.BorrowFix7Fresh.fresh_joint_premises7
 197  #print axioms AspisRefine.BorrowFix7Fresh.fresh_joint_premises7
 198
 199  #check @AspisRefine.BorrowFix7Fresh.fresh_satisfier7
 200  #print axioms AspisRefine.BorrowFix7Fresh.fresh_satisfier7
 201
 202  #check @AspisRefine.BorrowFix7Fresh.fresh_conclusion7
 203  #print axioms AspisRefine.BorrowFix7Fresh.fresh_conclusion7
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalBoundaryTeeth7.lean
SHA256 da1950135b88f9933b56c4474a1b00694da41e12c2b85ee337d0f4a4c45afa94
```lean
   1  import AspisVaultPhysicalFlowTeeth7
   2
   3  noncomputable section
   4  namespace AspisRefine.BorrowFix7Teeth
   5  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   6  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   7  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
   8  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
   9  open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
  10  attribute [local instance] Classical.propDecidable
  11
  12  theorem root_except_of_full7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
  13      (root : Execution21) (rs : List (List Receipt1))
  14      (h : PhysicalTransaction pool token key (committed6 root) rs) : rootExcept7 dropped pool token key root := by
  15    obtain ⟨_,_,_,rules⟩ := h.1.2
  16    obtain ⟨su,ep,fr,ne,ef,sc⟩ := rules (root,[]) (by simp [committed6])
  17    exact ⟨Or.inr su,Or.inr ep,Or.inr fr,Or.inr ne,Or.inr ef,Or.inr sc⟩
  18
  19  /-- Exact effect of the one-unit fixture, with arbitrary account slices. -/
  20  theorem outgoing_full7 (pool token key mint dst authority : solana_pubkey.Pubkey)
  21      (pt : pool ≠ token) (kd : key ≠ dst)
  22      (outer inner : Slice solana_account_info.AccountInfo) :
  23      let b := state5 token 1#u8
  24      let a := state5 token 0#u8
  25      let root := wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)
  26      PhysicalTransaction pool token key (committed6 root) [scopedReceipts16 token [] root] := by
  27    dsimp only
  28    apply transfer_physical7
  29    · exact pt
  30    · exact (token_byte_amount3 _ _ _).1
  31    · exact (token_byte_amount3 _ _ _).1.2.1
  32    · apply byte_transfer6 _ _ _ _ kd
  33      · simp [movement3,kd,Ne.symm kd]
  34      · simp [movement3,kd,Ne.symm kd]
  35
  36  /-- Withdrawing one unit but omitting its receipt violates only receipt equality. -/
  37  theorem tooth_receipts7 (pool token key mint dst authority : solana_pubkey.Pubkey)
  38      (pt : pool ≠ token) (kd : key ≠ dst)
  39      (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .receipts pool token key := by
  40    let b := state5 token 1#u8
  41    let a := state5 token 0#u8
  42    let root := wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)
  43    have full := outgoing_full7 pool token key mint dst authority pt kd outer inner
  44    refine ⟨root.pre key,[committed6 root],[[[]]],root.pre,root.post,?_,?_⟩
  45    · exact single_premises7 .receipts pool token key root [[]] (token_byte_amount3 _ _ _).1.2.1
  46        (root_except_of_full7 .receipts pool token key root _ full) (Or.inl rfl)
  47        (Or.inr ⟨rfl,rfl,True.intro⟩)
  48    · exact zero_root_bad7 pool token key _ _ (amount5 token 1#u8) (amount5 token 0#u8)
  49
  50  /-- A fake deposit observation with no transaction violates only the positional
  51  matching premise; roots/data/amounts inside the fake observation are immaterial. -/
  52  theorem tooth_positional7 (pool token key mint src authority : solana_pubkey.Pubkey)
  53      (sk : src ≠ key) : Tooth7 .positional pool token key := by
  54    let r : Receipt1 := (transferOne2 token src mint key authority,[pool])
  55    let b := state5 token 1#u8
  56    refine ⟨b key,[],[[[r]]],b,b,?_,?_⟩
  57    · exact ⟨Or.inr (token_byte_amount3 _ _ _).1.2.1,Or.inr rfl,Or.inr rfl,Or.inl rfl⟩
  58    · apply numeric_bad7 pool token key [[[r]]] b b 1 1 1 0
  59      · exact amount5 token 1#u8
  60      · exact amount5 token 1#u8
  61      · simp [r,sequenceSum17,deposits16,transfer_contribution7,sk,Ne.symm sk]
  62      · simp [r,sequenceSum17,debits16,transfer_contribution7,sk,Ne.symm sk]
  63      · omega
  64
  65  /-- The observed root is a genuine one-unit deposit, but the transaction has
  66  no instructions and stays at the before state: only root-list identity fails. -/
  67  theorem tooth_roots7 (pool token key mint src authority : solana_pubkey.Pubkey)
  68      (pt : pool ≠ token) (sk : src ≠ key)
  69      (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .roots pool token key := by
  70    let b := state5 token 1#u8
  71    let a := state5 token 2#u8
  72    let root := wrap7 outer pool b a (transfer7 inner token src mint key authority b a)
  73    let t : ObservedTransaction13 := (⟨[],b,b,b,b,true⟩,[(root,[])])
  74    let rs := [scopedReceipts16 token [] root]
  75    have full : PhysicalTransaction pool token key (committed6 root) rs := by
  76      apply transfer_physical7
  77      · exact pt
  78      · exact (token_byte_amount3 _ _ _).1
  79      · exact (token_byte_amount3 _ _ _).1.2.1
  80      · apply byte_transfer6 _ _ _ _ sk
  81        · simp [movement3,sk,Ne.symm sk]
  82        · simp [movement3,sk,Ne.symm sk]
  83    have rules := root_except_of_full7 .roots pool token key root rs full
  84    refine ⟨b key,[t],[rs],b,b,?_,?_⟩
  85    · refine ⟨Or.inr (token_byte_amount3 _ _ _).1.2.1,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
  86      refine ⟨Or.inr rfl,?_,Or.inr (by simp [t]),Or.inr (by simp [t])⟩
  87      refine ⟨Or.inl rfl,Or.inr (.nil b),Or.inr rfl,?_⟩
  88      intro r hr; simp only [t,List.mem_singleton] at hr; subst r; exact rules
  89    · have prog : (transferOne2 token src mint key authority).program_id = token := rfl
  90      apply numeric_bad7 pool token key [rs] b b 1 1 1 0
  91      · exact amount5 token 1#u8
  92      · exact amount5 token 1#u8
  93      · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,prog,
  94          sequenceSum17,deposits16,transfer_contribution7,sk,Ne.symm sk]
  95      · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,prog,
  96          sequenceSum17,debits16,transfer_contribution7,sk,Ne.symm sk]
  97      · omega
  98
  99  /-- Committed with a failed call inside: every clause except allSuccess holds.
 100  The amount conclusion still holds, as the no-single-violator theorem requires. -/
 101  theorem committed_failed_child7 (pool token foreign key : solana_pubkey.Pubkey)
 102      (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
 103      (outer inner : Slice solana_account_info.AccountInfo) :
 104      let s := state5 token 1#u8
 105      let child := call7 inner foreign s s (.atom s s) false
 106      let root := call7 outer pool s s child
 107      transactionExcept7 .allSuccess pool token key (committed6 root) [[]] ∧
 108      ¬ AllCallsSucceeded root ∧
 109      SolvencyConclusion4 pool token key [[[]]] s s := by
 110    dsimp only
 111    let s := state5 token 1#u8
 112    let child := call7 inner foreign s s (.atom s s) false
 113    let root := call7 outer pool s s child
 114    have rules : rootExcept7 .allSuccess pool token key root := by
 115      simp [root,child,call7,plainIx6,rootExcept7,retain7,Execution21.RootSuccess,
 116        Execution21.pre,Execution21.post,Endpoints4,Frames4,Nested4,TokenEffects4,Scope4,pt]
 117    have premises := single_premises7 .allSuccess pool token key root [[]]
 118      (token_byte_amount3 _ _ _).1.2.1 rules (Or.inr (by simp [root,child,call7,plainIx6,scopedReceipts16,pt])) (Or.inl rfl)
 119    refine ⟨?_,?_,1,1,amount5 token 1#u8,amount5 token 1#u8,?_⟩
 120    · rcases premises.2.2.2 with same | matched
 121      · cases same
 122      · cases matched with | cons one tail => exact one
 123    · simp [root,child,call7,AllCallsSucceeded]
 124    · simp [sequenceSum17,deposits16,debits16]
 125
 126  /-- Exactly PhysicalTransaction4, omitting RootSuccess alone. -/
 127  def PhysicalWithoutRootSuccess7 (pool token key : solana_pubkey.Pubkey)
 128      (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
 129    (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
 130    if t.1.committed then
 131      t.1.instructions = t.2.map Prod.fst ∧
 132      Thread21 t.1.instructions t.1.entry t.1.tentative ∧
 133      rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
 134      ∀ r ∈ t.2, Endpoints4 pool token [] r.1 ∧ Frames4 pool token key [] r.1 ∧
 135        Nested4 pool token [] r.1 ∧ TokenEffects4 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
 136    else rss = []
 137
 138  theorem transaction_no_root_success7 (pool token key : solana_pubkey.Pubkey)
 139      (t : ObservedTransaction13) (rss : List (List Receipt1))
 140      (physical : PhysicalWithoutRootSuccess7 pool token key t rss)
 141      (rollback : t.1.committed = false →
 142        (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)
 143      (width : (t.1.before key).copied_data.deref.val.length = 165) :
 144      (t.1.after key).copied_data.deref.val.length = 165 ∧
 145      ledgerValue3 (t.1.after key) + debits16 pool token key rss.flatten =
 146        ledgerValue3 (t.1.before key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
 147    obtain ⟨entry,rest⟩ := physical
 148    cases hc : t.1.committed with
 149    | false =>
 150      have rs : rss = [] := by simpa only [hc,Bool.false_eq_true,if_false] using rest
 151      have data := rollback hc
 152      subst rss
 153      refine ⟨?_,?_⟩
 154      · simpa only [Transaction21.after,hc,Bool.false_eq_true,ite_false,data] using width
 155      · simp only [Transaction21.after,hc,Bool.false_eq_true,ite_false,List.flatten_nil,debits16,deposits16,
 156          credits16,List.map_nil,List.sum_nil,Nat.add_zero,ledgerValue3]
 157        rw [data_amount7 _ _ data]
 158    | true =>
 159      have rest' := rest
 160      simp only [hc,ite_true] at rest'
 161      obtain ⟨roots,thread,receipts,rules⟩ := rest'
 162      have entryWidth : (t.1.entry key).copied_data.deref.val.length = 165 := by rw [entry]; exact width
 163      have actual : ∀ e ∈ t.1.instructions, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
 164          Nested4 pool token [] e ∧ TokenEffects4 pool token key [] e ∧ Scope4 pool token key [] e := by
 165        intro e he
 166        rw [roots] at he
 167        obtain ⟨r,hr,eq⟩ := List.mem_map.mp he
 168        subst e
 169        exact rules r hr
 170      have result := roots_accounting7 pool token key _ _ _ thread actual entryWidth
 171      have eqReceipts : rss.flatten = t.1.instructions.flatMap (scopedReceipts16 token []) := by
 172        rw [receipts,roots]
 173        simp only [List.flatMap_map,Function.comp_def]
 174        induction t.2 with
 175        | nil => rfl
 176        | cons x xs ih =>
 177          simpa only [List.map_cons,List.flatten_cons,List.flatMap_cons] using
 178            congrArg (fun ys : List Receipt1 => scopedReceipts16 token [] x.1 ++ ys) ih
 179      rw [eqReceipts]
 180      have pre := data_amount7 _ _ entry
 181      simpa only [Transaction21.after,hc,ite_true,ledgerValue3,pre] using result
 182
 183  /-- General sequence induction with rollback data only. This also proves that
 184  AllCallsSucceeded admits no single-premise conclusion violator. -/
 185  theorem sequence_no_root_success7 (pool token key : solana_pubkey.Pubkey)
 186      (ts : List ObservedTransaction13) (obs : Observations1) (b a : PhysicalAccountState)
 187      (thread : Transactions13 ts b a)
 188      (physical : List.Forall₂ (fun t rs => PhysicalWithoutRootSuccess7 pool token key t rs ∧
 189        (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs)
 190      (width : (b key).copied_data.deref.val.length = 165) :
 191      (a key).copied_data.deref.val.length = 165 ∧
 192      ledgerValue3 (a key) + sequenceSum17 (debits16 pool token key) obs =
 193        ledgerValue3 (b key) + sequenceSum17 (deposits16 pool token key) obs +
 194          sequenceSum17 (credits16 pool token key) obs := by
 195    induction physical generalizing b a with
 196    | nil =>
 197      change b = a at thread
 198      subst a
 199      exact ⟨width,by simp [sequenceSum17]⟩
 200    | @cons t rs ts obs one tail ih =>
 201      obtain ⟨first,rest⟩ := thread
 202      have next := transaction_no_root_success7 pool token key t rs one.1 one.2 (by rw [first]; exact width)
 203      have later := ih _ _ rest next.1
 204      refine ⟨later.1,?_⟩
 205      have begin := congrArg (fun st => ledgerValue3 (st key)) first
 206      simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
 207      omega
 208
 209  /-- RootSuccess has no single-premise solvency violator. -/
 210  theorem no_single_rootSuccess7 (pool token key : solana_pubkey.Pubkey)
 211      (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
 212      (obs : Observations1) (b a : PhysicalAccountState)
 213      (width : initial.copied_data.deref.val.length = 165) (image : b key = initial)
 214      (thread : Transactions13 ts b a)
 215      (physical : List.Forall₂ (fun t rs => PhysicalWithoutRootSuccess7 pool token key t rs ∧
 216        (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs) :
 217      SolvencyConclusion4 pool token key obs b a := by
 218    have start : (b key).copied_data.deref.val.length = 165 := by rw [image]; exact width
 219    have result := sequence_no_root_success7 pool token key ts obs b a thread physical start
 220    exact ⟨_,_,width_amount7 _ start,width_amount7 _ result.1,by omega⟩
 221
 222  #print axioms no_single_rootSuccess7
 223  #print axioms tooth_receipts7
 224  #print axioms tooth_positional7
 225  #print axioms tooth_roots7
 226  #print axioms committed_failed_child7
 227  end AspisRefine.BorrowFix7Teeth
 228  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalConclusion7.lean
SHA256 50689e1a9b5ef4906edd06b9684d1581cf2fe8aabb9b15d4200b0377cbcb9573
```lean
   1  import AspisVaultPhysicalSatisfier7
   2  import AspisVaultPhysicalProof7
   3
   4  noncomputable section
   5  namespace AspisRefine.BorrowFix7
   6  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   7  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   8  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
   9  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  10  open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7Proof
  11  attribute [local instance] Classical.propDecidable
  12
  13  /-- Apply the Layer 2 theorem to B once. -/
  14  theorem joint_conclusion7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  15      (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
  16      SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (observations7 ks infos) (states7 ks 0) (states7 ks 4) := by
  17    have all := joint_premises7 ks h infos
  18    exact layer2_proved7 (ks 0) (ks 1) (ks 2) (states7 ks 0 (ks 2))
  19      (transactions7 ks infos) (observations7 ks infos) (states7 ks 0) (states7 ks 4)
  20      all.1 rfl all.2.1 all.2.2.1
  21
  22  /-- The unchanged D/W observers compute one deposit and two outward units.
  23  The theorem's inequality is exactly 1 + 1 ≤ 0 + 2. -/
  24  theorem joint_totals7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  25      (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
  26      sequenceSum17 (deposits16 (ks 0) (ks 1) (ks 2)) (observations7 ks infos) = 1 ∧
  27      sequenceSum17 (debits16 (ks 0) (ks 1) (ks 2)) (observations7 ks infos) = 2 := by
  28    have ne := named_distinct7 ks h
  29    have prog (src dst : solana_pubkey.Pubkey) :
  30        (transferOne2 (ks 1) src (ks 5) dst (ks 5)).program_id = ks 1 := rfl
  31    have contribution (src dst : solana_pubkey.Pubkey) :
  32        contribution4 (ks 0) (ks 1) (ks 2) (transferOne2 (ks 1) src (ks 5) dst (ks 5),[ks 0]) =
  33        (if src = dst then (0,0,0) else (if dst = ks 2 then 1 else 0,if src = ks 2 then 1 else 0,0)) := by
  34      unfold contribution4 decodedFlow4
  35      have decode : instructionOp3 (transferOne2 (ks 1) src (ks 5) dst (ks 5),[ks 0]) =
  36          some (.transfer src dst 1) := transfer_one_decodes2 (ks 1) src (ks 5) dst (ks 5)
  37      rw [decode]
  38      simp [prog]
  39    simp [sequenceSum17,observations7,roots7,wrap7,call7,transfer7,plainIx6,scopedReceipts16,
  40      deposits16,debits16,contribution,prog,
  41      ne 0 1 (by decide),ne 3 2 (by decide),ne 2 3 (by decide),ne 2 4 (by decide),ne 4 2 (by decide)]
  42
  43  #print axioms joint_conclusion7
  44  #print axioms joint_totals7
  45  end AspisRefine.BorrowFix7
  46  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalFlowTeeth7.lean
SHA256 d9a2ee63b2bf3ac30d0592265f1010b0572dd8830c678884ba0929706f531e2f
```lean
   1  import AspisVaultPhysicalTeeth7
   2
   3  noncomputable section
   4  namespace AspisRefine.BorrowFix7Teeth
   5  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   6  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   7  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
   8  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
   9  open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
  10  attribute [local instance] Classical.propDecidable
  11
  12  /-- Instruction-defined flow, not a balance residual. -/
  13  theorem transfer_contribution7 (pool token key src mint dst authority : solana_pubkey.Pubkey)
  14      (anc : List solana_pubkey.Pubkey) :
  15      contribution4 pool token key (transferOne2 token src mint dst authority,anc) =
  16        if src = dst then (0,0,0) else if pool ∈ anc then
  17          (if dst = key then 1 else 0,if src = key then 1 else 0,0)
  18        else (0,0,if dst = key then 1 else 0) := by
  19    unfold contribution4 decodedFlow4
  20    have decode : instructionOp3 (transferOne2 token src mint dst authority,anc) =
  21        some (.transfer src dst 1) := transfer_one_decodes2 token src mint dst authority
  22    rw [decode]
  23    simp [transferOne2]
  24
  25  theorem single_premises7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
  26      (root : Execution21) (rs : List (List Receipt1))
  27      (width : (root.pre key).copied_data.deref.val.length = 165)
  28      (rules : rootExcept7 dropped pool token key root)
  29      (receipts : retain7 dropped .receipts (rs = [scopedReceipts16 token [] root]))
  30      (success : retain7 dropped .allSuccess (AllCallsSucceeded root)) :
  31      premisesExcept7 dropped pool token key (root.pre key) [committed6 root] [rs] root.pre root.post := by
  32    refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
  33    refine ⟨Or.inr rfl,?_,Or.inr (by simp [committed6]),?_⟩
  34    · refine ⟨Or.inr rfl,Or.inr (.cons _ _ _ _ rfl (.nil _)),?_,?_⟩
  35      · simpa only [committed6,List.map_cons,List.map_nil] using receipts
  36      · intro r hr; simp only [committed6,List.mem_singleton] at hr; subst r; exact rules
  37    · rcases success with same | hs
  38      · exact Or.inl same
  39      · right; intro _ e he; simp only [committed6,List.mem_singleton] at he; subst e; exact hs
  40
  41  theorem numeric_bad7 (pool token key : solana_pubkey.Pubkey) (obs : Observations1)
  42      (b a : PhysicalAccountState) (n m d w : Nat)
  43      (hb : vaultAmount1 (b key) = some n) (ha : vaultAmount1 (a key) = some m)
  44      (hd : sequenceSum17 (deposits16 pool token key) obs = d)
  45      (hw : sequenceSum17 (debits16 pool token key) obs = w)
  46      (bad : m + w < n + d) : ¬ SolvencyConclusion4 pool token key obs b a := by
  47    rintro ⟨x,y,hx,hy,ineq⟩
  48    have xx := Option.some.inj (hx.symm.trans hb)
  49    have yy := Option.some.inj (hy.symm.trans ha)
  50    omega
  51
  52  /-- Full withdrawal-root shape except its Token amount effect. -/
  53  theorem withdrawal_except_effect7 (pool token key mint dst authority : solana_pubkey.Pubkey)
  54      (pt : pool ≠ token) (b a : PhysicalAccountState)
  55      (outer inner : Slice solana_account_info.AccountInfo) :
  56      rootExcept7 .effects pool token key
  57        (wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)) := by
  58    have decoded (anc : List solana_pubkey.Pubkey) :
  59        instructionOp3 (transferOne2 token key mint dst authority,anc) = some (.transfer key dst 1) :=
  60      transfer_one_decodes2 token key mint dst authority
  61    refine ⟨Or.inr rfl,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inl rfl,Or.inr ?_⟩
  62    · simp [Endpoints4,wrap7,call7,transfer7,plainIx6,transferOne2,pt,Execution21.pre,Execution21.post]
  63    · simp [Frames4,wrap7,call7,transfer7,plainIx6,transferOne2,pt]
  64    · simp [Nested4,wrap7,call7,transfer7,plainIx6,transferOne2,pt,Ne.symm pt]
  65    · simp only [Scope4,wrap7,call7,plainIx6,transfer7]
  66      refine ⟨fun h => False.elim (pt h),fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
  67      intro _ _ op dec
  68      have same := Option.some.inj ((decoded _).symm.trans dec)
  69      subst op
  70      exact ⟨fun _ => Or.inl ⟨key,dst,1,rfl⟩,fun h => False.elim (h (by simp))⟩
  71
  72  /-- A withdrawal debits TWO physical units while encoding/accounting for ONE.
  73  Every expanded clause except TokenEffects4 holds. -/
  74  theorem tooth_excess_withdrawal7 (pool token key mint dst authority : solana_pubkey.Pubkey)
  75      (pt : pool ≠ token) (kd : key ≠ dst)
  76      (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .effects pool token key := by
  77    have prog : (transferOne2 token key mint dst authority).program_id = token := rfl
  78    let b := state5 token 2#u8
  79    let a := state5 token 0#u8
  80    let root := wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)
  81    let rs := [scopedReceipts16 token [] root]
  82    refine ⟨root.pre key,[committed6 root],[rs],root.pre,root.post,?_,?_⟩
  83    · exact single_premises7 .effects pool token key root rs (token_byte_amount3 _ _ _).1.2.1
  84        (withdrawal_except_effect7 pool token key mint dst authority pt b a outer inner) (Or.inr rfl)
  85        (Or.inr ⟨rfl,rfl,True.intro⟩)
  86    · apply numeric_bad7 pool token key [rs] root.pre root.post 2 0 0 1
  87      · exact amount5 token 2#u8
  88      · exact amount5 token 0#u8
  89      · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,
  90          sequenceSum17,deposits16,transfer_contribution7,kd,Ne.symm kd,prog]
  91      · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,
  92          sequenceSum17,debits16,transfer_contribution7,kd,Ne.symm kd,prog]
  93      · omega
  94
  95  /-- A foreign transaction's Token instruction debits the vault. Only Scope4
  96  is absent: the raw Token effect still subtracts the exact encoded amount. -/
  97  theorem tooth_foreign_debit7 (pool token foreign key mint dst authority : solana_pubkey.Pubkey)
  98      (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token) (kd : key ≠ dst)
  99      (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .scope pool token key := by
 100    have prog : (transferOne2 token key mint dst authority).program_id = token := rfl
 101    let b := state5 token 1#u8
 102    let a := state5 token 0#u8
 103    let root := wrap7 outer foreign b a (transfer7 inner token key mint dst authority b a)
 104    let rs := [scopedReceipts16 token [] root]
 105    have effect : RawEffect3 (.transfer key dst 1) key (b key) (a key) := by
 106      apply byte_transfer6 _ _ _ _ kd
 107      · simp [movement3,kd,Ne.symm kd]
 108      · simp [movement3,kd,Ne.symm kd]
 109    have rules : rootExcept7 .scope pool token key root := by
 110      refine ⟨Or.inr rfl,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inl rfl⟩
 111      · simp [root,Endpoints4,wrap7,call7,transfer7,plainIx6,transferOne2,ft,fp,Execution21.pre,Execution21.post]
 112      · simp [root,Frames4,wrap7,call7,transfer7,plainIx6,transferOne2,ft,fp]
 113      · simp [root,Nested4,wrap7,call7,transfer7,plainIx6,transferOne2,ft,fp,pt,Ne.symm pt]
 114      · simp only [root,TokenEffects4,wrap7,call7,plainIx6,transfer7]
 115        refine ⟨fun h => False.elim (ft h),fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
 116        intro _ _
 117        exact ⟨(token_byte_amount3 _ _ _).1,(token_byte_amount3 _ _ _).1.2.1,
 118          _,transfer_one_decodes2 token key mint dst authority,effect⟩
 119    refine ⟨root.pre key,[committed6 root],[rs],root.pre,root.post,?_,?_⟩
 120    · exact single_premises7 .scope pool token key root rs (token_byte_amount3 _ _ _).1.2.1
 121        rules (Or.inr rfl) (Or.inr ⟨rfl,rfl,True.intro⟩)
 122    · apply numeric_bad7 pool token key [rs] root.pre root.post 1 0 0 0
 123      · exact amount5 token 1#u8
 124      · exact amount5 token 0#u8
 125      · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,ft,
 126          sequenceSum17,deposits16,transfer_contribution7,kd,Ne.symm kd,fp,Ne.symm fp,prog]
 127      · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,ft,
 128          sequenceSum17,debits16,transfer_contribution7,kd,Ne.symm kd,fp,Ne.symm fp,prog]
 129      · omega
 130
 131  #print axioms tooth_excess_withdrawal7
 132  #print axioms tooth_foreign_debit7
 133  end AspisRefine.BorrowFix7Teeth
 134  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalFreshSatisfier7.lean
SHA256 258ae9a06136f186b00bea63c1e3aab1f6171a2c388cde54962248e67ce7dff5
```lean
   1  import AspisVaultPhysicalSatisfier7
   2  import AspisVaultPhysicalProof7
   3
   4  /-! Round 7 joint physical satisfier: AccountInfo slices are universally
   5  quantified, never constructed. No premise reads their length or keys. -/
   6  noncomputable section
   7  namespace AspisRefine.BorrowFix7Fresh
   8  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   9  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  10  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  11  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  12  open AspisRefine.BorrowFix6Corrected
  13  open AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
  14  attribute [local instance] Classical.propDecidable
  15
  16  def transferN7 (n : U8) (token src mint dst authority : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  17    {transferOne2 token src mint dst authority with data := ⟨Array.to_slice (Array.make 10#usize
  18      [12#u8,n,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])⟩}
  19
  20  theorem transferN_decodes7 (n : U8) (token src mint dst authority : solana_pubkey.Pubkey)
  21      (anc : List solana_pubkey.Pubkey) :
  22      instructionOp3 (transferN7 n token src mint dst authority,anc) = some (.transfer src dst n.val) := by
  23    simp [instructionOp3,decodedFlow1,transferN7,transferOne2,metaKey1,Array.to_slice,Array.make,
  24      alloc.vec.Vec.val,littleEndian1]
  25
  26  def transferCallN7 (n : U8) (infos : Slice solana_account_info.AccountInfo)
  27      (token src mint dst authority : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Execution21 :=
  28    .call (transferN7 n token src mint dst authority) infos [authority] b a true (.atom b a)
  29
  30  theorem transferN_physical7 (n : U8) (pool token src mint dst authority key : solana_pubkey.Pubkey)
  31      (outer inner : Slice solana_account_info.AccountInfo)
  32      (different : pool ≠ token) (b a : PhysicalAccountState)
  33      (domain : NonNative3 token (b key))
  34      (width : (a key).copied_data.deref.val.length = 165)
  35      (effect : RawEffect3 (.transfer src dst n.val) key (b key) (a key)) :
  36      let root := wrap7 outer pool b a (transferCallN7 n inner token src mint dst authority b a)
  37      PhysicalTransaction pool token key (committed6 root)
  38        [scopedReceipts16 token [] root] := by
  39    dsimp only
  40    have decode (anc : List solana_pubkey.Pubkey) :
  41        instructionOp3 (transferN7 n token src mint dst authority,anc) = some (.transfer src dst n.val) :=
  42      transferN_decodes7 n token src mint dst authority _
  43    refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
  44    · exact .cons _ _ _ _ rfl (.nil _)
  45    · intro r hr
  46      simp only [committed6,List.mem_singleton] at hr
  47      subst r
  48      refine ⟨rfl,?_,?_,?_,?_,?_⟩
  49      · simp [Endpoints4,wrap7,call7,transferCallN7,plainIx6,different,Execution21.pre,Execution21.post]
  50      · simp [Frames4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different]
  51      · simp [Nested4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different,Ne.symm different]
  52      · simp only [TokenEffects4,wrap7,call7,plainIx6,transferCallN7]
  53        refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
  54        intro h; exact False.elim (different h)
  55      · simp only [Scope4,wrap7,call7,plainIx6,transferCallN7]
  56        refine ⟨?_,fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
  57        · intro h; exact False.elim (different h)
  58        · intro _ _ op decoded
  59          have same := Option.some.inj ((decode _).symm.trans decoded)
  60          subst op
  61          exact ⟨fun _ => Or.inl ⟨src,dst,n.val,rfl⟩,fun h => False.elim (h (by simp))⟩
  62    · simp [committed6]
  63    · intro _ e he
  64      simp only [committed6,List.mem_singleton] at he
  65      subst e
  66      exact ⟨rfl,rfl,True.intro⟩
  67
  68  theorem byte_transferN7 (n : U8) (token src dst key : solana_pubkey.Pubkey) (distinct : src ≠ dst)
  69      (b a : U8) (eqn : a.val + (movement3 key (.transfer src dst n.val)).2 =
  70        b.val + (movement3 key (.transfer src dst n.val)).1)
  71      (moves : movement3 key (.transfer src dst n.val) ≠ (0,0)) :
  72      RawEffect3 (.transfer src dst n.val) key (account5 token b) (account5 token a) := by
  73    have bound (x : U8) : x.val < 2^64 := by
  74      have := x.hmax
  75      norm_num [U8.max,U8.numBits] at this ⊢
  76      omega
  77    exact ⟨b.val,amount5 token b,bound b,a.val,amount5 token a,bound a,eqn,
  78      fun h => False.elim (moves h)⟩
  79
  80  /-- Post-initialisation, deposit, shielded payment's outward transfer, withdrawal,
  81  whole failed transaction charging its System-owned payer, then quiet foreign tx.
  82  Distinct CPI occurrences have independently supplied AccountInfo slices. -/
  83  def freshStates7 (ks : Fin 7 → solana_pubkey.Pubkey) (i : Fin 5) : PhysicalAccountState :=
  84    match i.val with
  85    | 0 => stage7 ks 0#u8 3#u8 0#u8 2#u64
  86    | 1 => stage7 ks 3#u8 0#u8 0#u8 2#u64
  87    | 2 => stage7 ks 2#u8 0#u8 1#u8 2#u64
  88    | 3 => stage7 ks 1#u8 0#u8 2#u8 2#u64
  89    | _ => stage7 ks 1#u8 0#u8 2#u8 1#u64
  90
  91  def freshRoots7 (ks : Fin 7 → solana_pubkey.Pubkey)
  92      (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) : Execution21 :=
  93    let src := if i.val = 0 then ks 3 else ks 2
  94    let dst := if i.val = 0 then ks 2 else ks 4
  95    wrap7 (infos ⟨2*i.val,by omega⟩) (ks 0) (freshStates7 ks ⟨i.val,by omega⟩)
  96      (freshStates7 ks ⟨i.val+1,by omega⟩)
  97      (transferCallN7 (if i.val = 0 then 3#u8 else 1#u8) (infos ⟨2*i.val+1,by omega⟩) (ks 1) src (ks 5) dst (ks 5)
  98        (freshStates7 ks ⟨i.val,by omega⟩) (freshStates7 ks ⟨i.val+1,by omega⟩))
  99
 100  def freshFailure7 (ks : Fin 7 → solana_pubkey.Pubkey)
 101      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : ObservedTransaction13 :=
 102    let a := freshStates7 ks 4
 103    let nested := call7 (infos 7) (ks 0) a a (.atom a a) false
 104    let outer := call7 (infos 6) (ks 5) a a nested false
 105    (⟨[outer],freshStates7 ks 3,a,a,a,false⟩,[(outer,[])])
 106
 107  def freshQuiet7 (ks : Fin 7 → solana_pubkey.Pubkey)
 108      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Execution21 :=
 109    call7 (infos 8) (ks 5) (freshStates7 ks 4) (freshStates7 ks 4) (.atom (freshStates7 ks 4) (freshStates7 ks 4))
 110
 111  def freshTransactions7 (ks : Fin 7 → solana_pubkey.Pubkey)
 112      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : List ObservedTransaction13 :=
 113    [committed6 (freshRoots7 ks infos 0),committed6 (freshRoots7 ks infos 1),
 114      committed6 (freshRoots7 ks infos 2),freshFailure7 ks infos,committed6 (freshQuiet7 ks infos)]
 115
 116  def freshObservations7 (ks : Fin 7 → solana_pubkey.Pubkey)
 117      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Observations1 :=
 118    [[scopedReceipts16 (ks 1) [] (freshRoots7 ks infos 0)],
 119     [scopedReceipts16 (ks 1) [] (freshRoots7 ks infos 1)],
 120     [scopedReceipts16 (ks 1) [] (freshRoots7 ks infos 2)],[],[[]]]
 121
 122  theorem freshRoots_physical7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 123      (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) :
 124      PhysicalTransaction (ks 0) (ks 1) (ks 2) (committed6 (freshRoots7 ks infos i))
 125        [scopedReceipts16 (ks 1) [] (freshRoots7 ks infos i)] := by
 126    have neq := named_distinct7 ks h
 127    have state (v s d : U8) (fee : U64) := stage_vault7 ks h v s d fee
 128    fin_cases i <;> unfold freshRoots7 <;> dsimp only
 129    all_goals apply transferN_physical7
 130    all_goals try exact neq 0 1 (by decide)
 131    all_goals try (dsimp only [freshStates7]; simp only [state]; exact (token_byte_amount3 _ _ _).1)
 132    all_goals try (dsimp only [freshStates7]; simp only [state]; exact (token_byte_amount3 _ _ _).1.2.1)
 133    all_goals dsimp only [freshStates7]; simp only [state]
 134    all_goals apply byte_transferN7
 135    all_goals try exact neq _ _ (by decide)
 136    all_goals simp [movement3,neq 3 2 (by decide),neq 2 3 (by decide),neq 2 4 (by decide),neq 4 2 (by decide)]
 137
 138  theorem fresh_joint_premises7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 139      (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
 140      (freshStates7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
 141      Transactions13 (freshTransactions7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4) ∧
 142      List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 143        (freshTransactions7 ks infos) (freshObservations7 ks infos) ∧
 144      (∀ i : Fin 5, vaultAmount1 (freshStates7 ks i (ks 2)) =
 145        some ([0,3,2,1,1][i.val]'(by have := i.isLt; simp))) ∧
 146      (freshFailure7 ks infos).1.committed = false ∧
 147      ((freshFailure7 ks infos).1.rolledBack (ks 6)).copied_lamports.val + 1 =
 148        ((freshFailure7 ks infos).1.before (ks 6)).copied_lamports.val ∧
 149      (∀ k, k ≠ ks 6 → (freshFailure7 ks infos).1.rolledBack k = (freshFailure7 ks infos).1.before k) := by
 150    have state := stage_vault7 ks h
 151    have failed : PhysicalTransaction (ks 0) (ks 1) (ks 2) (freshFailure7 ks infos) [] := by
 152      have data : (freshStates7 ks 4 (ks 2)).copied_data = (freshStates7 ks 3 (ks 2)).copied_data := by
 153        change (stage7 ks 1#u8 0#u8 2#u8 1#u64 (ks 2)).copied_data =
 154          (stage7 ks 1#u8 0#u8 2#u8 2#u64 (ks 2)).copied_data
 155        rw [state,state]
 156      exact ⟨⟨data,rfl⟩,fun _ => data,by simp [freshFailure7]⟩
 157    refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
 158    · change (stage7 ks 0#u8 3#u8 0#u8 2#u64 (ks 2)).copied_data.deref.val.length = 165
 159      rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
 160    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
 161    · exact .cons (freshRoots_physical7 ks h infos 0) (.cons (freshRoots_physical7 ks h infos 1)
 162        (.cons (freshRoots_physical7 ks h infos 2) (.cons failed (.cons
 163          (quiet_physical7 _ _ _ _ _ (named_distinct7 ks h 5 0 (by decide))
 164            (named_distinct7 ks h 5 1 (by decide)) _) .nil))))
 165    · intro i; fin_cases i <;> simp only [freshStates7,state,amount5] <;> rfl
 166    · simp [freshFailure7,freshStates7,stage7]
 167    · intro k ne; simp [freshFailure7,freshStates7,stage7,ne]
 168
 169  theorem fresh_satisfier7 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
 170      ∃ ks : Fin 7 → solana_pubkey.Pubkey, Function.Injective ks ∧
 171        ∀ infos : Fin 9 → Slice solana_account_info.AccountInfo,
 172        (freshStates7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
 173        Transactions13 (freshTransactions7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4) ∧
 174        List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 175          (freshTransactions7 ks infos) (freshObservations7 ks infos) := by
 176    obtain ⟨ks,h⟩ := seven_keys6 sdk
 177    exact ⟨ks,h,fun infos => ⟨(fresh_joint_premises7 ks h infos).1,
 178      (fresh_joint_premises7 ks h infos).2.1,(fresh_joint_premises7 ks h infos).2.2.1⟩⟩
 179
 180  theorem fresh_conclusion7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 181      (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
 182      SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (freshObservations7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4) := by
 183    have all := fresh_joint_premises7 ks h infos
 184    exact layer2_proved7 (ks 0) (ks 1) (ks 2) (freshStates7 ks 0 (ks 2))
 185      (freshTransactions7 ks infos) (freshObservations7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4)
 186      all.1 rfl all.2.1 all.2.2.1
 187
 188  #print axioms fresh_joint_premises7
 189  #print axioms fresh_satisfier7
 190  #print axioms fresh_conclusion7
 191  end AspisRefine.BorrowFix7Fresh
 192  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalProof7.lean
SHA256 22cd3c4bdc5d0659050d3a7a36b1420a07de7f7ab741a1a58071c0f51b4f97b4
```lean
   1  import AspisVaultPhysicalCorrected6
   2
   3  /-! Layer 2 arithmetic only. No environment-dependent interpretation appears.
   4  AllCallsSucceeded and RootSuccess are unnecessary for the amount inequality;
   5  they remain in the corrected statement as real-execution restrictions. -/
   6  noncomputable section
   7  namespace AspisRefine.BorrowFix7Proof
   8  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   9  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  10  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  11  open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
  12  attribute [local instance] Classical.propDecidable
  13
  14  theorem data_amount7 (b a : account_write.AccountCopyV1)
  15      (h : a.copied_data = b.copied_data) : vaultAmount1 a = vaultAmount1 b := by
  16    simp only [vaultAmount1,h]
  17
  18  theorem width_amount7 (a : account_write.AccountCopyV1)
  19      (h : a.copied_data.deref.val.length = 165) :
  20      vaultAmount1 a = some (ledgerValue3 a) := by
  21    simp [vaultAmount1,ledgerValue3,h]
  22
  23  /-- Token one-occurrence arithmetic, by application of the old physical lemmas. -/
  24  theorem token_ledger7 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
  25      (op : AmountOp3) (b a : account_write.AccountCopyV1)
  26      (program : r.1.program_id = token) (decoded : instructionOp3 r = some op)
  27      (effect : RawEffect3 op key b a)
  28      (scope : (pool ∈ r.2 → (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged) ∧
  29        (pool ∉ r.2 → (movement3 key op).2 = 0)) :
  30      ledgerValue3 a + (contribution4 pool token key r).2.1 =
  31        ledgerValue3 b + (contribution4 pool token key r).1 + (contribution4 pool token key r).2.2 := by
  32    by_cases hp : pool ∈ r.2
  33    · obtain ⟨eqn,zero,_⟩ := pool_ledger16 pool token key r op b a program hp decoded (scope.1 hp) effect
  34      omega
  35    · obtain ⟨eqn,d,w,_⟩ := unsigned_ledger16 pool token key r op b a program hp decoded effect (scope.2 hp)
  36      omega
  37
  38  /-- Induction on the physical effective tree. Failed calls use their effective
  39  pre-state; nested successful Pool scopes contradict Nested4. Token scopes are
  40  summarized once, so their implementation bodies are deliberately not unfolded. -/
  41  theorem tree_accounting7 (pool token key : solana_pubkey.Pubkey) (e : Execution21)
  42      (anc : List solana_pubkey.Pubkey)
  43      (endpoints : Endpoints4 pool token anc e) (frames : Frames4 pool token key anc e)
  44      (nested : Nested4 pool token anc e) (effects : TokenEffects4 pool token key anc e)
  45      (scope : Scope4 pool token key anc e)
  46      (width : (e.pre key).copied_data.deref.val.length = 165) :
  47      (e.post key).copied_data.deref.val.length = 165 ∧
  48      ledgerValue3 (e.post key) + debits16 pool token key (scopedReceipts16 token anc e) =
  49        ledgerValue3 (e.pre key) + deposits16 pool token key (scopedReceipts16 token anc e) +
  50          credits16 pool token key (scopedReceipts16 token anc e) := by
  51    induction e generalizing anc with
  52    | atom b a =>
  53      refine ⟨?_,?_⟩
  54      · change (a key).copied_data.deref.val.length = 165
  55        rw [frames]; exact width
  56      · simp only [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,
  57          credits16,List.map_nil,List.sum_nil,Nat.add_zero,ledgerValue3]
  58        rw [data_amount7 _ _ frames]
  59    | seq a b ia ib =>
  60      obtain ⟨link,ea,eb⟩ := endpoints
  61      have first := ia anc ea frames.1 nested.1 effects.1 scope.1 width
  62      have nextWidth : (b.pre key).copied_data.deref.val.length = 165 := by rw [← link]; exact first.1
  63      have last := ib anc eb frames.2 nested.2 effects.2 scope.2 nextWidth
  64      refine ⟨last.1,?_⟩
  65      have amounts := congrArg (fun st => ledgerValue3 (st key)) link
  66      simp only [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,credits16,
  67        List.map_append,List.sum_append] at *
  68      omega
  69    | call ix infos signers b a success body ih =>
  70      cases success with
  71      | false =>
  72        exact ⟨width,by simp [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,credits16]⟩
  73      | true =>
  74        by_cases tok : ix.program_id = token
  75        · obtain ⟨domain,outWidth,op,decoded,effect⟩ := effects.1 tok rfl
  76          have eqn := token_ledger7 pool token key (ix,anc) op (b key) (a key) tok decoded effect
  77            (scope.1 tok rfl op decoded)
  78          exact ⟨outWidth,by simpa [Execution21.pre,Execution21.post,scopedReceipts16,tok,
  79            debits16,deposits16,credits16] using eqn⟩
  80        · have top : ix.program_id = pool → anc = [] := by
  81            intro hp
  82            by_contra hn
  83            have impossible := nested.1 hp hn
  84            cases impossible
  85          obtain ⟨start,finish,ep⟩ := endpoints rfl tok top
  86          have childWidth : (body.pre key).copied_data.deref.val.length = 165 := by rw [start]; exact width
  87          have child := ih (anc ++ [ix.program_id]) ep (frames rfl tok top)
  88            (nested.2 rfl tok) (effects.2 rfl tok top) (scope.2 rfl tok top) childWidth
  89          rw [start,finish] at child
  90          simpa [Execution21.pre,Execution21.post,scopedReceipts16,tok] using child
  91
  92  /-- Ordered physical instruction thread, with no source callbacks. -/
  93  theorem roots_accounting7 (pool token key : solana_pubkey.Pubkey)
  94      (es : List Execution21) (b a : PhysicalAccountState) (thread : Thread21 es b a)
  95      (physical : ∀ e ∈ es, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
  96        Nested4 pool token [] e ∧ TokenEffects4 pool token key [] e ∧ Scope4 pool token key [] e)
  97      (width : (b key).copied_data.deref.val.length = 165) :
  98      (a key).copied_data.deref.val.length = 165 ∧
  99      ledgerValue3 (a key) + debits16 pool token key (es.flatMap (scopedReceipts16 token [])) =
 100        ledgerValue3 (b key) + deposits16 pool token key (es.flatMap (scopedReceipts16 token [])) +
 101          credits16 pool token key (es.flatMap (scopedReceipts16 token [])) := by
 102    induction thread with
 103    | nil b => exact ⟨width,by simp [debits16,deposits16,credits16]⟩
 104    | cons e es b a link rest ih =>
 105      obtain ⟨ep,fr,ne,ef,sc⟩ := physical e List.mem_cons_self
 106      have one := tree_accounting7 pool token key e [] ep fr ne ef sc (by rw [link]; exact width)
 107      have later := ih (fun x hx => physical x (List.mem_cons_of_mem _ hx)) one.1
 108      refine ⟨later.1,?_⟩
 109      have begin := congrArg (fun st => ledgerValue3 (st key)) link
 110      simp only [List.flatMap_cons,debits16,deposits16,credits16,List.map_append,List.sum_append] at *
 111      omega
 112
 113  /-- A failed transaction's data frame is sufficient; fees remain visible in
 114  other fields. The committed call-success clause is not needed for accounting. -/
 115  theorem transaction_accounting7 (pool token key : solana_pubkey.Pubkey)
 116      (t : ObservedTransaction13) (rss : List (List Receipt1))
 117      (physical : PhysicalTransaction4 pool token key t rss)
 118      (rollback : t.1.committed = false →
 119        (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)
 120      (width : (t.1.before key).copied_data.deref.val.length = 165) :
 121      (t.1.after key).copied_data.deref.val.length = 165 ∧
 122      ledgerValue3 (t.1.after key) + debits16 pool token key rss.flatten =
 123        ledgerValue3 (t.1.before key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
 124    obtain ⟨entry,rest⟩ := physical
 125    cases hc : t.1.committed with
 126    | false =>
 127      have rs : rss = [] := by simpa only [hc,Bool.false_eq_true,if_false] using rest
 128      have data := rollback hc
 129      subst rss
 130      refine ⟨?_,?_⟩
 131      · simpa only [Transaction21.after,hc,Bool.false_eq_true,ite_false,data] using width
 132      · simp only [Transaction21.after,hc,Bool.false_eq_true,ite_false,List.flatten_nil,debits16,deposits16,
 133          credits16,List.map_nil,List.sum_nil,Nat.add_zero,ledgerValue3]
 134        rw [data_amount7 _ _ data]
 135    | true =>
 136      have rest' := rest
 137      simp only [hc,ite_true] at rest'
 138      obtain ⟨roots,thread,receipts,rules⟩ := rest'
 139      have entryWidth : (t.1.entry key).copied_data.deref.val.length = 165 := by rw [entry]; exact width
 140      have actual : ∀ e ∈ t.1.instructions, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
 141          Nested4 pool token [] e ∧ TokenEffects4 pool token key [] e ∧ Scope4 pool token key [] e := by
 142        intro e he
 143        rw [roots] at he
 144        obtain ⟨r,hr,eq⟩ := List.mem_map.mp he
 145        subst e
 146        exact (rules r hr).2
 147      have result := roots_accounting7 pool token key _ _ _ thread actual entryWidth
 148      have eqReceipts : rss.flatten = t.1.instructions.flatMap (scopedReceipts16 token []) := by
 149        rw [receipts,roots]
 150        simp only [List.flatMap_map,Function.comp_def]
 151        induction t.2 with
 152        | nil => rfl
 153        | cons x xs ih =>
 154          simpa only [List.map_cons,List.flatten_cons,List.flatMap_cons] using
 155            congrArg (fun ys : List Receipt1 => scopedReceipts16 token [] x.1 ++ ys) ih
 156      rw [eqReceipts]
 157      have pre := data_amount7 _ _ entry
 158      simpa only [Transaction21.after,hc,ite_true,ledgerValue3,pre] using result
 159
 160  /-- General sequence induction with rollback data only. This also proves that
 161  AllCallsSucceeded admits no single-premise conclusion violator. -/
 162  theorem sequence_accounting7 (pool token key : solana_pubkey.Pubkey)
 163      (ts : List ObservedTransaction13) (obs : Observations1) (b a : PhysicalAccountState)
 164      (thread : Transactions13 ts b a)
 165      (physical : List.Forall₂ (fun t rs => PhysicalTransaction4 pool token key t rs ∧
 166        (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs)
 167      (width : (b key).copied_data.deref.val.length = 165) :
 168      (a key).copied_data.deref.val.length = 165 ∧
 169      ledgerValue3 (a key) + sequenceSum17 (debits16 pool token key) obs =
 170        ledgerValue3 (b key) + sequenceSum17 (deposits16 pool token key) obs +
 171          sequenceSum17 (credits16 pool token key) obs := by
 172    induction physical generalizing b a with
 173    | nil =>
 174      change b = a at thread
 175      subst a
 176      exact ⟨width,by simp [sequenceSum17]⟩
 177    | @cons t rs ts obs one tail ih =>
 178      obtain ⟨first,rest⟩ := thread
 179      have next := transaction_accounting7 pool token key t rs one.1 one.2 (by rw [first]; exact width)
 180      have later := ih _ _ rest next.1
 181      refine ⟨later.1,?_⟩
 182      have begin := congrArg (fun st => ledgerValue3 (st key)) first
 183      simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
 184      omega
 185
 186  /-- Corrected BorrowFix6Corrected statement, with exactly its original binders. -/
 187  theorem layer2_proved7 : Layer2Statement := by
 188    intro pool token key initial ts obs b a width init thread physical
 189    have evidence : List.Forall₂ (fun t rs => PhysicalTransaction4 pool token key t rs ∧
 190        (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs :=
 191      physical.imp (fun _ _ h => ⟨h.1,h.2.1⟩)
 192    have startWidth : (b key).copied_data.deref.val.length = 165 := by rw [init]; exact width
 193    have result := sequence_accounting7 pool token key ts obs b a thread evidence startWidth
 194    exact ⟨ledgerValue3 (b key),ledgerValue3 (a key),width_amount7 _ startWidth,
 195      width_amount7 _ result.1,by omega⟩
 196
 197  #print axioms token_ledger7
 198  #print axioms tree_accounting7
 199  #print axioms transaction_accounting7
 200  #print axioms sequence_accounting7
 201  #print axioms layer2_proved7
 202  end AspisRefine.BorrowFix7Proof
 203  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalRealShape7.lean
SHA256 15939a697a00d110bd2c4d32fa87d693e45cf4c9347bc37d77a3bf6adb5c13ee
```lean
   1  import AspisVaultPhysicalFreshSatisfier7
   2  import AspisVaultPhysicalAudit7
   3
   4  noncomputable section
   5  namespace AspisRefine.BorrowFix7Real
   6  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   7  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   8  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
   9  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  10  open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
  11  open AspisRefine.BorrowFix7Fresh
  12  attribute [local instance] Classical.propDecidable
  13
  14  theorem verifier_transfer_physical7 (n : U8) (pool token src mint dst authority key : solana_pubkey.Pubkey)
  15      (outer inner : Slice solana_account_info.AccountInfo)
  16      (verifier : solana_pubkey.Pubkey) (vt : verifier ≠ token) (vp : verifier ≠ pool)
  17      (vInfos : Slice solana_account_info.AccountInfo)
  18      (different : pool ≠ token) (b a : PhysicalAccountState)
  19      (domain : NonNative3 token (b key))
  20      (width : (a key).copied_data.deref.val.length = 165)
  21      (effect : RawEffect3 (.transfer src dst n.val) key (b key) (a key)) :
  22      let root := wrap7 outer pool b a (.seq (call7 vInfos verifier b b (.atom b b))
  23        (transferCallN7 n inner token src mint dst authority b a))
  24      PhysicalTransaction pool token key (committed6 root)
  25        [scopedReceipts16 token [] root] := by
  26    dsimp only
  27    have decode (anc : List solana_pubkey.Pubkey) :
  28        instructionOp3 (transferN7 n token src mint dst authority,anc) = some (.transfer src dst n.val) :=
  29      transferN_decodes7 n token src mint dst authority _
  30    refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
  31    · exact .cons _ _ _ _ rfl (.nil _)
  32    · intro r hr
  33      simp only [committed6,List.mem_singleton] at hr
  34      subst r
  35      refine ⟨rfl,?_,?_,?_,?_,?_⟩
  36      · simp [Endpoints4,wrap7,call7,transferCallN7,plainIx6,different,Execution21.pre,Execution21.post,vt,vp]
  37      · simp [Frames4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different,vt,vp]
  38      · simp [Nested4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different,Ne.symm different,vt,vp]
  39      · simp only [TokenEffects4,wrap7,call7,plainIx6,transferCallN7]
  40        refine ⟨?_,fun _ _ _ => ⟨⟨fun h => False.elim (vt h),fun _ _ _ => True.intro⟩,
  41          ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩⟩
  42        intro h; exact False.elim (different h)
  43      · simp only [Scope4,wrap7,call7,plainIx6,transferCallN7]
  44        refine ⟨?_,fun _ _ _ => ⟨⟨fun h => False.elim (vt h),fun _ _ _ => True.intro⟩,
  45          ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩⟩
  46        · intro h; exact False.elim (different h)
  47        · intro _ _ op decoded
  48          have same := Option.some.inj ((decode _).symm.trans decoded)
  49          subst op
  50          exact ⟨fun _ => Or.inl ⟨src,dst,n.val,rfl⟩,fun h => False.elim (h (by simp))⟩
  51    · simp [committed6]
  52    · intro _ e he
  53      simp only [committed6,List.mem_singleton] at he
  54      subst e
  55      exact ⟨rfl,⟨rfl,True.intro⟩,rfl,True.intro⟩
  56
  57  /-- A separate verifier program key, distinct from the seven existing keys. -/
  58  def firstSeven7 (ks : Fin 12 → solana_pubkey.Pubkey) : Fin 7 → solana_pubkey.Pubkey :=
  59    fun i => ks ⟨i.val,by omega⟩
  60  def firstNine7 (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
  61      Fin 9 → Slice solana_account_info.AccountInfo := fun i => infos ⟨i.val,by omega⟩
  62
  63  theorem first_seven_injective7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks) :
  64      Function.Injective (firstSeven7 ks) := by
  65    intro i j eq
  66    exact Fin.ext (congrArg (fun x : Fin 12 => x.val) (h eq))
  67
  68  def realRoots7 (ks : Fin 12 → solana_pubkey.Pubkey)
  69      (infos : Fin 10 → Slice solana_account_info.AccountInfo) (i : Fin 3) : Execution21 :=
  70    let k := firstSeven7 ks
  71    let f := firstNine7 infos
  72    let src := if i.val = 0 then ks 3 else ks 2
  73    let dst := if i.val = 0 then ks 2 else ks 4
  74    let authority := if i.val = 0 then ks 10 else ks 9
  75    let n := if i.val = 0 then 3#u8 else 1#u8
  76    let b := freshStates7 k ⟨i.val,by omega⟩
  77    let a := freshStates7 k ⟨i.val+1,by omega⟩
  78    let tokenCall := transferCallN7 n (infos ⟨2*i.val+1,by omega⟩) (ks 1) src (ks 8) dst authority b a
  79    wrap7 (infos ⟨2*i.val,by omega⟩) (ks 0) b a
  80      (if i.val = 1 then .seq (call7 (infos 9) (ks 7) b b (.atom b b)) tokenCall else tokenCall)
  81
  82  def realTransactions7 (ks : Fin 12 → solana_pubkey.Pubkey)
  83      (infos : Fin 10 → Slice solana_account_info.AccountInfo) : List ObservedTransaction13 :=
  84    let k := firstSeven7 ks
  85    let f := firstNine7 infos
  86    [committed6 (realRoots7 ks infos 0),committed6 (realRoots7 ks infos 1),
  87      committed6 (realRoots7 ks infos 2),freshFailure7 k f,committed6 (freshQuiet7 k f)]
  88
  89  def realObservations7 (ks : Fin 12 → solana_pubkey.Pubkey)
  90      (infos : Fin 10 → Slice solana_account_info.AccountInfo) : Observations1 :=
  91    [[scopedReceipts16 (ks 1) [] (realRoots7 ks infos 0)],
  92     [scopedReceipts16 (ks 1) [] (realRoots7 ks infos 1)],
  93     [scopedReceipts16 (ks 1) [] (realRoots7 ks infos 2)],[],[[]]]
  94
  95  theorem real_roots_physical7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
  96      (infos : Fin 10 → Slice solana_account_info.AccountInfo) (i : Fin 3) :
  97      PhysicalTransaction (ks 0) (ks 1) (ks 2) (committed6 (realRoots7 ks infos i))
  98        [scopedReceipts16 (ks 1) [] (realRoots7 ks infos i)] := by
  99    have distinct (i j : Fin 12) (ne : i ≠ j) : ks i ≠ ks j := fun eq => ne (h eq)
 100    have kh := first_seven_injective7 ks h
 101    have state := stage_vault7 (firstSeven7 ks) kh
 102    fin_cases i <;> unfold realRoots7 <;> dsimp only
 103    · apply transferN_physical7
 104      · exact distinct 0 1 (by decide)
 105      · change NonNative3 (ks 1) (stage7 (firstSeven7 ks) 0#u8 3#u8 0#u8 2#u64 (firstSeven7 ks 2))
 106        rw [state]; exact (token_byte_amount3 _ _ _).1
 107      · change (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2)).copied_data.deref.val.length = 165
 108        rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
 109      · change RawEffect3 (.transfer (ks 3) (ks 2) 3) (ks 2)
 110          (stage7 (firstSeven7 ks) 0#u8 3#u8 0#u8 2#u64 (firstSeven7 ks 2))
 111          (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2))
 112        rw [state,state]
 113        apply byte_transferN7 (3#u8) _ _ _ _ (distinct 3 2 (by decide))
 114        · simp [movement3,firstSeven7,distinct 3 2 (by decide),distinct 2 3 (by decide)]
 115        · simp [movement3,firstSeven7,distinct 3 2 (by decide),distinct 2 3 (by decide)]
 116    · apply verifier_transfer_physical7
 117      · exact distinct 7 1 (by decide)
 118      · exact distinct 7 0 (by decide)
 119      · exact distinct 0 1 (by decide)
 120      · change NonNative3 (ks 1) (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2))
 121        rw [state]; exact (token_byte_amount3 _ _ _).1
 122      · change (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2)).copied_data.deref.val.length = 165
 123        rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
 124      · change RawEffect3 (.transfer (ks 2) (ks 4) 1) (ks 2)
 125          (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2))
 126          (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2))
 127        rw [state,state]
 128        apply byte_transferN7 (1#u8) _ _ _ _ (distinct 2 4 (by decide))
 129        · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
 130        · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
 131    · apply transferN_physical7
 132      · exact distinct 0 1 (by decide)
 133      · change NonNative3 (ks 1) (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2))
 134        rw [state]; exact (token_byte_amount3 _ _ _).1
 135      · change (stage7 (firstSeven7 ks) 1#u8 0#u8 2#u8 2#u64 (firstSeven7 ks 2)).copied_data.deref.val.length = 165
 136        rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
 137      · change RawEffect3 (.transfer (ks 2) (ks 4) 1) (ks 2)
 138          (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2))
 139          (stage7 (firstSeven7 ks) 1#u8 0#u8 2#u8 2#u64 (firstSeven7 ks 2))
 140        rw [state,state]
 141        apply byte_transferN7 (1#u8) _ _ _ _ (distinct 2 4 (by decide))
 142        · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
 143        · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
 144
 145  theorem real_joint_premises7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 146      (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
 147      let k := firstSeven7 ks
 148      (freshStates7 k 0 (ks 2)).copied_data.deref.val.length = 165 ∧
 149      Transactions13 (realTransactions7 ks infos) (freshStates7 k 0) (freshStates7 k 4) ∧
 150      List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 151        (realTransactions7 ks infos) (realObservations7 ks infos) := by
 152    dsimp only
 153    have kh := first_seven_injective7 ks h
 154    have all := fresh_joint_premises7 (firstSeven7 ks) kh (firstNine7 infos)
 155    have tail : List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 156        [freshFailure7 (firstSeven7 ks) (firstNine7 infos),committed6 (freshQuiet7 (firstSeven7 ks) (firstNine7 infos))]
 157        [[],[[]]] := by
 158      cases all.2.2.1 with | cons _ t => cases t with | cons _ t => cases t with | cons _ t => exact t
 159    refine ⟨all.1,?_,?_⟩
 160    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
 161    · exact .cons (real_roots_physical7 ks h infos 0) (.cons (real_roots_physical7 ks h infos 1)
 162        (.cons (real_roots_physical7 ks h infos 2) tail))
 163
 164  def twelveArrays7 (i : Fin 12) : Array U8 32#usize :=
 165    Array.make 32#usize (List.replicate 32 (U8.ofNatCore i.val (by have := i.isLt; change i.val < 256; omega)))
 166
 167  theorem twelve_arrays_distinct7 : Function.Injective twelveArrays7 := by
 168    intro i j h
 169    have heads := congrArg (fun a : Array U8 32#usize => a.val.head?) h
 170    simp only [twelveArrays7,Array.make,Array.from_val,List.head?_replicate,Nat.reduceEqDiff,ite_false,
 171      Option.some.injEq] at heads
 172    exact Fin.ext (congrArg (fun x : U8 => x.val) heads)
 173
 174  /-- Final B: verifier CPI included; the ONLY external Prop hypothesis is SDK
 175  key bytes. Ten actual call-node slices are supplied universally without tests. -/
 176  theorem real_satisfier7 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
 177      ∃ ks : Fin 12 → solana_pubkey.Pubkey, Function.Injective ks ∧
 178        ∀ infos : Fin 10 → Slice solana_account_info.AccountInfo,
 179        (freshStates7 (firstSeven7 ks) 0 (ks 2)).copied_data.deref.val.length = 165 ∧
 180        Transactions13 (realTransactions7 ks infos) (freshStates7 (firstSeven7 ks) 0) (freshStates7 (firstSeven7 ks) 4) ∧
 181        List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 182          (realTransactions7 ks infos) (realObservations7 ks infos) := by
 183    obtain ⟨ks,h,_⟩ := keys_of_arrays6 twelveArrays7 twelve_arrays_distinct7 sdk
 184    exact ⟨ks,h,real_joint_premises7 ks h⟩
 185
 186  theorem real_conclusion7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 187      (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
 188      SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (realObservations7 ks infos)
 189        (freshStates7 (firstSeven7 ks) 0) (freshStates7 (firstSeven7 ks) 4) := by
 190    have all := real_joint_premises7 ks h infos
 191    exact layer2_proved7 (ks 0) (ks 1) (ks 2) (freshStates7 (firstSeven7 ks) 0 (ks 2))
 192      (realTransactions7 ks infos) (realObservations7 ks infos) _ _ all.1 rfl all.2.1 all.2.2
 193
 194  theorem real_totals7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 195      (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
 196      sequenceSum17 (deposits16 (ks 0) (ks 1) (ks 2)) (realObservations7 ks infos) = 3 ∧
 197      sequenceSum17 (debits16 (ks 0) (ks 1) (ks 2)) (realObservations7 ks infos) = 2 := by
 198    have ne (i j : Fin 12) (diff : i ≠ j) : ks i ≠ ks j := fun eq => diff (h eq)
 199    have prog (n : U8) (src mint dst auth : solana_pubkey.Pubkey) :
 200        (transferN7 n (ks 1) src mint dst auth).program_id = ks 1 := rfl
 201    have contribution (n : U8) (src mint dst auth : solana_pubkey.Pubkey) :
 202        contribution4 (ks 0) (ks 1) (ks 2) (transferN7 n (ks 1) src mint dst auth,[ks 0]) =
 203        (if src = dst then (0,0,0) else (if dst = ks 2 then n.val else 0,if src = ks 2 then n.val else 0,0)) := by
 204      unfold contribution4 decodedFlow4
 205      rw [transferN_decodes7]
 206      simp [prog]
 207    simp [sequenceSum17,realObservations7,realRoots7,wrap7,call7,transferCallN7,plainIx6,scopedReceipts16,
 208      deposits16,debits16,contribution,prog,
 209      ne 0 1 (by decide),ne 7 1 (by decide),ne 3 2 (by decide),ne 2 4 (by decide),ne 4 2 (by decide)]
 210
 211  set_option pp.fullNames true
 212
 213  #check @verifier_transfer_physical7
 214  #print axioms verifier_transfer_physical7
 215
 216  #check @first_seven_injective7
 217  #print axioms first_seven_injective7
 218
 219  #check @real_roots_physical7
 220  #print axioms real_roots_physical7
 221
 222  #check @real_joint_premises7
 223  #print axioms real_joint_premises7
 224
 225  #check @twelve_arrays_distinct7
 226  #print axioms twelve_arrays_distinct7
 227
 228  #check @real_satisfier7
 229  #print axioms real_satisfier7
 230
 231  #check @real_conclusion7
 232  #print axioms real_conclusion7
 233
 234  #check @real_totals7
 235  #print axioms real_totals7
 236  end AspisRefine.BorrowFix7Real
 237  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalSatisfier7.lean
SHA256 cd65888dd1e561453da0ca7490a525740bb1bec77b327089b0bfaa3fc261ba55
```lean
   1  import AspisVaultPhysicalWitnessTools6
   2
   3  /-! Round 7 joint physical satisfier: AccountInfo slices are universally
   4  quantified, never constructed. No premise reads their length or keys. -/
   5  noncomputable section
   6  namespace AspisRefine.BorrowFix7
   7  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   8  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   9  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  10  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  11  open AspisRefine.BorrowFix6Corrected
  12  attribute [local instance] Classical.propDecidable
  13
  14  def call7 (infos : Slice solana_account_info.AccountInfo)
  15      (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  16      (body : Execution21) (success : Bool := true) : Execution21 :=
  17    .call (plainIx6 program) infos [] b a success body
  18
  19  def transfer7 (infos : Slice solana_account_info.AccountInfo)
  20      (token src mint dst authority : solana_pubkey.Pubkey)
  21      (b a : PhysicalAccountState) : Execution21 :=
  22    .call (transferOne2 token src mint dst authority) infos [authority] b a true (.atom b a)
  23
  24  def wrap7 := call7
  25
  26  theorem transfer_physical7 (pool token src mint dst authority key : solana_pubkey.Pubkey)
  27      (outer inner : Slice solana_account_info.AccountInfo)
  28      (different : pool ≠ token) (b a : PhysicalAccountState)
  29      (domain : NonNative3 token (b key))
  30      (width : (a key).copied_data.deref.val.length = 165)
  31      (effect : RawEffect3 (.transfer src dst 1) key (b key) (a key)) :
  32      let root := wrap7 outer pool b a (transfer7 inner token src mint dst authority b a)
  33      PhysicalTransaction pool token key (committed6 root)
  34        [scopedReceipts16 token [] root] := by
  35    dsimp only
  36    have decode (anc : List solana_pubkey.Pubkey) :
  37        instructionOp3 (transferOne2 token src mint dst authority,anc) = some (.transfer src dst 1) :=
  38      transfer_one_decodes2 token src mint dst authority
  39    refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
  40    · exact .cons _ _ _ _ rfl (.nil _)
  41    · intro r hr
  42      simp only [committed6,List.mem_singleton] at hr
  43      subst r
  44      refine ⟨rfl,?_,?_,?_,?_,?_⟩
  45      · simp [Endpoints4,wrap7,call7,transfer7,plainIx6,different,Execution21.pre,Execution21.post]
  46      · simp [Frames4,wrap7,call7,transfer7,plainIx6,transferOne2,different]
  47      · simp [Nested4,wrap7,call7,transfer7,plainIx6,transferOne2,different,Ne.symm different]
  48      · simp only [TokenEffects4,wrap7,call7,plainIx6,transfer7]
  49        refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
  50        intro h; exact False.elim (different h)
  51      · simp only [Scope4,wrap7,call7,plainIx6,transfer7]
  52        refine ⟨?_,fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
  53        · intro h; exact False.elim (different h)
  54        · intro _ _ op decoded
  55          have same := Option.some.inj ((decode _).symm.trans decoded)
  56          subst op
  57          exact ⟨fun _ => Or.inl ⟨src,dst,1,rfl⟩,fun h => False.elim (h (by simp))⟩
  58    · simp [committed6]
  59    · intro _ e he
  60      simp only [committed6,List.mem_singleton] at he
  61      subst e
  62      exact ⟨rfl,rfl,True.intro⟩
  63
  64  theorem quiet_physical7 (pool token program key : solana_pubkey.Pubkey)
  65      (infos : Slice solana_account_info.AccountInfo)
  66      (np : program ≠ pool) (nt : program ≠ token) (s : PhysicalAccountState) :
  67      let root := wrap7 infos program s s (.atom s s)
  68      PhysicalTransaction pool token key (committed6 root) [[]] := by
  69    dsimp only
  70    refine ⟨⟨rfl,rfl,.cons _ _ _ _ rfl (.nil _),?_,?_⟩,?_,?_⟩
  71    · simp [committed6,wrap7,call7,scopedReceipts16,plainIx6,nt]
  72    · intro r hr
  73      simp only [committed6,List.mem_singleton] at hr
  74      subst r
  75      simp [wrap7,call7,plainIx6,Execution21.RootSuccess,Endpoints4,Frames4,Nested4,
  76        TokenEffects4,Scope4,nt,np,Execution21.pre,Execution21.post]
  77    · simp [committed6]
  78    · intro _ e he
  79      simp only [committed6,List.mem_singleton] at he
  80      subst e
  81      exact ⟨rfl,True.intro⟩
  82
  83
  84  /-- Seven distinct named keys, with no external-function premise. -/
  85  def stage7 (ks : Fin 7 → solana_pubkey.Pubkey) (v s d : U8) (fee : U64) : PhysicalAccountState :=
  86    fun k => if k = ks 6 then ⟨ks 5,fee,⟨Slice.from [] (by simp)⟩⟩ else
  87      account5 (ks 1) (if k = ks 2 then v else if k = ks 3 then s else if k = ks 4 then d else 0#u8)
  88
  89  /-- Post-initialisation, deposit, shielded payment's outward transfer, withdrawal,
  90  whole failed transaction charging its System-owned payer, then quiet foreign tx.
  91  Distinct CPI occurrences have independently supplied AccountInfo slices. -/
  92  def states7 (ks : Fin 7 → solana_pubkey.Pubkey) (i : Fin 5) : PhysicalAccountState :=
  93    match i.val with
  94    | 0 => stage7 ks 1#u8 3#u8 0#u8 2#u64
  95    | 1 => stage7 ks 2#u8 2#u8 0#u8 2#u64
  96    | 2 => stage7 ks 1#u8 2#u8 1#u8 2#u64
  97    | 3 => stage7 ks 0#u8 2#u8 2#u8 2#u64
  98    | _ => stage7 ks 0#u8 2#u8 2#u8 1#u64
  99
 100  def roots7 (ks : Fin 7 → solana_pubkey.Pubkey)
 101      (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) : Execution21 :=
 102    let src := if i.val = 0 then ks 3 else ks 2
 103    let dst := if i.val = 0 then ks 2 else ks 4
 104    wrap7 (infos ⟨2*i.val,by omega⟩) (ks 0) (states7 ks ⟨i.val,by omega⟩)
 105      (states7 ks ⟨i.val+1,by omega⟩)
 106      (transfer7 (infos ⟨2*i.val+1,by omega⟩) (ks 1) src (ks 5) dst (ks 5)
 107        (states7 ks ⟨i.val,by omega⟩) (states7 ks ⟨i.val+1,by omega⟩))
 108
 109  def failure7 (ks : Fin 7 → solana_pubkey.Pubkey)
 110      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : ObservedTransaction13 :=
 111    let a := states7 ks 4
 112    let nested := call7 (infos 7) (ks 0) a a (.atom a a) false
 113    let outer := call7 (infos 6) (ks 5) a a nested false
 114    (⟨[outer],states7 ks 3,a,a,a,false⟩,[(outer,[])])
 115
 116  def quiet7 (ks : Fin 7 → solana_pubkey.Pubkey)
 117      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Execution21 :=
 118    call7 (infos 8) (ks 5) (states7 ks 4) (states7 ks 4) (.atom (states7 ks 4) (states7 ks 4))
 119
 120  def transactions7 (ks : Fin 7 → solana_pubkey.Pubkey)
 121      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : List ObservedTransaction13 :=
 122    [committed6 (roots7 ks infos 0),committed6 (roots7 ks infos 1),
 123      committed6 (roots7 ks infos 2),failure7 ks infos,committed6 (quiet7 ks infos)]
 124
 125  def observations7 (ks : Fin 7 → solana_pubkey.Pubkey)
 126      (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Observations1 :=
 127    [[scopedReceipts16 (ks 1) [] (roots7 ks infos 0)],
 128     [scopedReceipts16 (ks 1) [] (roots7 ks infos 1)],
 129     [scopedReceipts16 (ks 1) [] (roots7 ks infos 2)],[],[[]]]
 130
 131  theorem named_distinct7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 132      (i j : Fin 7) (different : i ≠ j) : ks i ≠ ks j := fun eq => different (h eq)
 133
 134  theorem stage_vault7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 135      (v s d : U8) (fee : U64) : stage7 ks v s d fee (ks 2) = account5 (ks 1) v := by
 136    simp [stage7,named_distinct7 ks h 2 6 (by decide)]
 137
 138  theorem roots_physical7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 139      (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) :
 140      PhysicalTransaction (ks 0) (ks 1) (ks 2) (committed6 (roots7 ks infos i))
 141        [scopedReceipts16 (ks 1) [] (roots7 ks infos i)] := by
 142    have neq := named_distinct7 ks h
 143    have state (v s d : U8) (fee : U64) := stage_vault7 ks h v s d fee
 144    fin_cases i <;> unfold roots7 <;> dsimp only
 145    all_goals apply transfer_physical7
 146    all_goals try exact neq 0 1 (by decide)
 147    all_goals try (dsimp only [states7]; simp only [state]; exact (token_byte_amount3 _ _ _).1)
 148    all_goals try (dsimp only [states7]; simp only [state]; exact (token_byte_amount3 _ _ _).1.2.1)
 149    all_goals dsimp only [states7]; simp only [state]
 150    all_goals apply byte_transfer6
 151    all_goals try exact neq _ _ (by decide)
 152    all_goals simp [movement3,neq 3 2 (by decide),neq 2 3 (by decide),neq 2 4 (by decide),neq 4 2 (by decide)]
 153
 154  theorem joint_premises7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
 155      (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
 156      (states7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
 157      Transactions13 (transactions7 ks infos) (states7 ks 0) (states7 ks 4) ∧
 158      List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 159        (transactions7 ks infos) (observations7 ks infos) ∧
 160      (∀ i : Fin 5, vaultAmount1 (states7 ks i (ks 2)) =
 161        some ([1,2,1,0,0][i.val]'(by have := i.isLt; simp))) ∧
 162      (failure7 ks infos).1.committed = false ∧
 163      ((failure7 ks infos).1.rolledBack (ks 6)).copied_lamports.val + 1 =
 164        ((failure7 ks infos).1.before (ks 6)).copied_lamports.val ∧
 165      (∀ k, k ≠ ks 6 → (failure7 ks infos).1.rolledBack k = (failure7 ks infos).1.before k) := by
 166    have state := stage_vault7 ks h
 167    have failed : PhysicalTransaction (ks 0) (ks 1) (ks 2) (failure7 ks infos) [] := by
 168      have data : (states7 ks 4 (ks 2)).copied_data = (states7 ks 3 (ks 2)).copied_data := by
 169        change (stage7 ks 0#u8 2#u8 2#u8 1#u64 (ks 2)).copied_data =
 170          (stage7 ks 0#u8 2#u8 2#u8 2#u64 (ks 2)).copied_data
 171        rw [state,state]
 172      exact ⟨⟨data,rfl⟩,fun _ => data,by simp [failure7]⟩
 173    refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
 174    · change (stage7 ks 1#u8 3#u8 0#u8 2#u64 (ks 2)).copied_data.deref.val.length = 165
 175      rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
 176    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
 177    · exact .cons (roots_physical7 ks h infos 0) (.cons (roots_physical7 ks h infos 1)
 178        (.cons (roots_physical7 ks h infos 2) (.cons failed (.cons
 179          (quiet_physical7 _ _ _ _ _ (named_distinct7 ks h 5 0 (by decide))
 180            (named_distinct7 ks h 5 1 (by decide)) _) .nil))))
 181    · intro i; fin_cases i <;> simp only [states7,state,amount5] <;> rfl
 182    · simp [failure7,states7,stage7]
 183    · intro k ne; simp [failure7,states7,stage7,ne]
 184
 185  /-- The only Prop hypothesis about externals is the adopted key carrier row.
 186  Every supplied slice is accepted without length/key/borrow hypotheses. -/
 187  theorem joint_satisfier7 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
 188      ∃ ks : Fin 7 → solana_pubkey.Pubkey, Function.Injective ks ∧
 189        ∀ infos : Fin 9 → Slice solana_account_info.AccountInfo,
 190        (states7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
 191        Transactions13 (transactions7 ks infos) (states7 ks 0) (states7 ks 4) ∧
 192        List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
 193          (transactions7 ks infos) (observations7 ks infos) := by
 194    obtain ⟨ks,h⟩ := seven_keys6 sdk
 195    exact ⟨ks,h,fun infos => ⟨(joint_premises7 ks h infos).1,
 196      (joint_premises7 ks h infos).2.1,(joint_premises7 ks h infos).2.2.1⟩⟩
 197
 198  #print axioms joint_premises7
 199  #print axioms joint_satisfier7
 200  end AspisRefine.BorrowFix7
 201  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalTeeth7.lean
SHA256 82df61773976d3a1385bf7dcea37b2e75c14eeaf2e04fe3af299635506ec6500
```lean
   1  import AspisVaultPhysicalSatisfier7
   2  import AspisVaultPhysicalProof7
   3
   4  noncomputable section
   5  namespace AspisRefine.BorrowFix7Teeth
   6  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   7  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   8  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
   9  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  10  open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
  11  attribute [local instance] Classical.propDecidable
  12
  13  /-- Omission indices refer to expanded antecedent clauses, not conclusions. -/
  14  inductive Clause7 where
  15    | width | initial | thread | positional | entry | roots | rootThread | receipts
  16    | rootSuccess | endpoints | frames | nested | effects | scope | rollback | allSuccess
  17    deriving DecidableEq
  18
  19  def retain7 (dropped clause : Clause7) (p : Prop) : Prop := dropped = clause ∨ p
  20
  21  def rootExcept7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey) (e : Execution21) : Prop :=
  22    retain7 dropped .rootSuccess e.RootSuccess ∧
  23    retain7 dropped .endpoints (Endpoints4 pool token [] e) ∧
  24    retain7 dropped .frames (Frames4 pool token key [] e) ∧
  25    retain7 dropped .nested (Nested4 pool token [] e) ∧
  26    retain7 dropped .effects (TokenEffects4 pool token key [] e) ∧
  27    retain7 dropped .scope (Scope4 pool token key [] e)
  28
  29  def transactionExcept7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
  30      (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  31    retain7 dropped .entry ((t.1.entry key).copied_data = (t.1.before key).copied_data) ∧
  32    (if t.1.committed then
  33      retain7 dropped .roots (t.1.instructions = t.2.map Prod.fst) ∧
  34      retain7 dropped .rootThread (Thread21 t.1.instructions t.1.entry t.1.tentative) ∧
  35      retain7 dropped .receipts (rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) ∧
  36      ∀ r ∈ t.2, rootExcept7 dropped pool token key r.1
  37    else retain7 dropped .receipts (rss = [])) ∧
  38    retain7 dropped .rollback (t.1.committed = false →
  39      (t.1.rolledBack key).copied_data = (t.1.before key).copied_data) ∧
  40    retain7 dropped .allSuccess (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
  41
  42  def premisesExcept7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
  43      (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
  44      (obs : Observations1) (b a : PhysicalAccountState) : Prop :=
  45    retain7 dropped .width (initial.copied_data.deref.val.length = 165) ∧
  46    retain7 dropped .initial (b key = initial) ∧
  47    retain7 dropped .thread (Transactions13 ts b a) ∧
  48    retain7 dropped .positional (List.Forall₂ (transactionExcept7 dropped pool token key) ts obs)
  49
  50  /-- A complete conclusion violation, retaining every clause except the named
  51  one. The proved Layer 2 theorem ensures the omitted clause cannot also hold. -/
  52  def Tooth7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey) : Prop :=
  53    ∃ initial ts obs b a, premisesExcept7 dropped pool token key initial ts obs b a ∧
  54      ¬ SolvencyConclusion4 pool token key obs b a
  55
  56  /-- An empty instruction transaction, useful for boundary/frame tests. -/
  57  def emptyTx7 (b e a : PhysicalAccountState) : ObservedTransaction13 :=
  58    (⟨[],b,e,a,b,true⟩,[])
  59
  60  theorem zero_flow_bad7 (pool token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  61      (hb : vaultAmount1 (b key) = some 1) (ha : vaultAmount1 (a key) = some 0) :
  62      ¬ SolvencyConclusion4 pool token key [[]] b a := by
  63    rintro ⟨x,y,hx,hy,ineq⟩
  64    have xx := Option.some.inj (hx.symm.trans hb)
  65    have yy := Option.some.inj (hy.symm.trans ha)
  66    simp [sequenceSum17,deposits16,debits16,xx,yy] at ineq
  67
  68  theorem nil_bad7 (pool token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  69      (hb : vaultAmount1 (b key) = some 1) (ha : vaultAmount1 (a key) = some 0) :
  70      ¬ SolvencyConclusion4 pool token key [] b a := by
  71    rintro ⟨x,y,hx,hy,ineq⟩
  72    have xx := Option.some.inj (hx.symm.trans hb)
  73    have yy := Option.some.inj (hy.symm.trans ha)
  74    simp [sequenceSum17,xx,yy] at ineq
  75
  76  /-- Every counterexample below quantifies over the actual call slices. -/
  77  def down7 (infos : Slice solana_account_info.AccountInfo) (program token : solana_pubkey.Pubkey)
  78      (body : Execution21) : Execution21 :=
  79    call7 infos program (state5 token 1#u8) (state5 token 0#u8) body
  80
  81  theorem tooth_width7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .width pool token key := by
  82    let blank : account_write.AccountCopyV1 := ⟨token,0#u64,⟨Slice.from [] (by simp)⟩⟩
  83    refine ⟨blank,[],[],(fun _ => blank),(fun _ => blank),?_,?_⟩
  84    · simp [premisesExcept7,retain7,Transactions13]
  85    · rintro ⟨x,y,hx,hy,ineq⟩
  86      simp [vaultAmount1,blank,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at hx
  87
  88  theorem tooth_initial7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .initial pool token key := by
  89    let blank : account_write.AccountCopyV1 := ⟨token,0#u64,⟨Slice.from [] (by simp)⟩⟩
  90    refine ⟨account5 token 1#u8,[],[],(fun _ => blank),(fun _ => blank),?_,?_⟩
  91    · have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
  92        (token_byte_amount3 _ token (1#u8)).1.2.1
  93      simp [premisesExcept7,retain7,Transactions13,account5] at *
  94      exact width
  95    · rintro ⟨x,y,hx,hy,ineq⟩
  96      simp [vaultAmount1,blank,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at hx
  97
  98  theorem tooth_thread7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .thread pool token key := by
  99    refine ⟨account5 token 1#u8,[],[],state5 token 1#u8,state5 token 0#u8,?_,
 100      nil_bad7 pool token key _ _ (amount5 token 1#u8) (amount5 token 0#u8)⟩
 101    have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
 102        (token_byte_amount3 _ token (1#u8)).1.2.1
 103    simpa [premisesExcept7,retain7,state5,account5] using width
 104
 105  theorem tooth_entry7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .entry pool token key := by
 106    let b := state5 token 1#u8
 107    let a := state5 token 0#u8
 108    refine ⟨account5 token 1#u8,[emptyTx7 b a a],[[]],b,a,?_,
 109      zero_flow_bad7 pool token key b a (amount5 token 1#u8) (amount5 token 0#u8)⟩
 110    have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
 111        (token_byte_amount3 _ token (1#u8)).1.2.1
 112    refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
 113    simp [transactionExcept7,retain7,emptyTx7]
 114    exact Thread21.nil a
 115
 116  theorem tooth_rootThread7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .rootThread pool token key := by
 117    let b := state5 token 1#u8
 118    let a := state5 token 0#u8
 119    refine ⟨account5 token 1#u8,[emptyTx7 b b a],[[]],b,a,?_,
 120      zero_flow_bad7 pool token key b a (amount5 token 1#u8) (amount5 token 0#u8)⟩
 121    have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
 122        (token_byte_amount3 _ token (1#u8)).1.2.1
 123    refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
 124    simp [transactionExcept7,retain7,emptyTx7]
 125
 126  /-- The old failed-data counterexample isolates only the corrected rollback. -/
 127  theorem tooth_rollback7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .rollback pool token key := by
 128    refine ⟨account5 token 1#u8,[failed5 token],[[]],state5 token 1#u8,state5 token 0#u8,?_,?_⟩
 129    · have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
 130        (token_byte_amount3 _ token (1#u8)).1.2.1
 131      refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
 132      simp [transactionExcept7,retain7,failed5]
 133    · exact (failed_rollback_counterexample5 pool token key).2.2.2.2
 134
 135  theorem zero_root_bad7 (pool token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
 136      (hb : vaultAmount1 (b key) = some 1) (ha : vaultAmount1 (a key) = some 0) :
 137      ¬ SolvencyConclusion4 pool token key [[[]]] b a := by
 138    rintro ⟨x,y,hx,hy,ineq⟩
 139    have xx := Option.some.inj (hx.symm.trans hb)
 140    have yy := Option.some.inj (hy.symm.trans ha)
 141    simp [sequenceSum17,deposits16,debits16,xx,yy] at ineq
 142
 143  theorem root_tooth7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
 144      (root : Execution21)
 145      (pre : root.pre = state5 token 1#u8) (post : root.post = state5 token 0#u8)
 146      (rules : rootExcept7 dropped pool token key root) (success : AllCallsSucceeded root)
 147      (empty : scopedReceipts16 token [] root = []) : Tooth7 dropped pool token key := by
 148    refine ⟨account5 token 1#u8,[committed6 root],[[[]]],root.pre,root.post,?_,?_⟩
 149    · refine ⟨Or.inr (token_byte_amount3 _ _ _).1.2.1,Or.inr ?_,
 150        Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
 151      · rw [pre]; rfl
 152      · refine ⟨Or.inr rfl,?_,Or.inr (by simp [committed6]),Or.inr ?_⟩
 153        · refine ⟨Or.inr rfl,Or.inr (.cons _ _ _ _ rfl (.nil _)),Or.inr ?_,?_⟩
 154          · simp [committed6,empty]
 155          · intro r hr; simp only [committed6,List.mem_singleton] at hr; subst r; exact rules
 156        · intro _ e he; simp only [committed6,List.mem_singleton] at he; subst e; exact success
 157    · apply zero_root_bad7
 158      · rw [pre]; exact amount5 _ _
 159      · rw [post]; exact amount5 _ _
 160
 161  theorem tooth_endpoints7 (pool token foreign key : solana_pubkey.Pubkey)
 162      (np : foreign ≠ pool) (nt : foreign ≠ token)
 163      (infos : Slice solana_account_info.AccountInfo) : Tooth7 .endpoints pool token key := by
 164    let b := state5 token 1#u8
 165    let root := down7 infos foreign token (.atom b b)
 166    apply root_tooth7 .endpoints pool token key root rfl rfl
 167    · simp [root,down7,call7,plainIx6,rootExcept7,retain7,Endpoints4,Frames4,Nested4,
 168        TokenEffects4,Scope4,Execution21.RootSuccess,np,nt]
 169    · exact ⟨rfl,True.intro⟩
 170    · simp [root,down7,call7,plainIx6,scopedReceipts16,nt]
 171
 172  theorem tooth_frames7 (pool token foreign key : solana_pubkey.Pubkey)
 173      (np : foreign ≠ pool) (nt : foreign ≠ token)
 174      (infos : Slice solana_account_info.AccountInfo) : Tooth7 .frames pool token key := by
 175    let b := state5 token 1#u8
 176    let a := state5 token 0#u8
 177    let root := down7 infos foreign token (.atom b a)
 178    apply root_tooth7 .frames pool token key root rfl rfl
 179    · simp [root,down7,call7,plainIx6,rootExcept7,retain7,Endpoints4,Frames4,Nested4,
 180        TokenEffects4,Scope4,Execution21.RootSuccess,Execution21.pre,Execution21.post,np,nt,b,a]
 181    · exact ⟨rfl,True.intro⟩
 182    · simp [root,down7,call7,plainIx6,scopedReceipts16,nt]
 183
 184  /-- Successful Pool at a nested depth; only Nested4 is removed. -/
 185  theorem tooth_nested7 (pool token foreign key : solana_pubkey.Pubkey)
 186      (pt : pool ≠ token) (np : foreign ≠ pool) (nt : foreign ≠ token)
 187      (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .nested pool token key := by
 188    let b := state5 token 1#u8
 189    let a := state5 token 0#u8
 190    let child := call7 inner pool b a (.atom b a)
 191    let root := down7 outer foreign token child
 192    apply root_tooth7 .nested pool token key root rfl rfl
 193    · simp [root,child,down7,call7,plainIx6,rootExcept7,retain7,Endpoints4,Frames4,Nested4,
 194        TokenEffects4,Scope4,Execution21.RootSuccess,Execution21.pre,Execution21.post,pt,np,nt,b,a]
 195    · exact ⟨rfl,rfl,True.intro⟩
 196    · simp [root,child,down7,call7,plainIx6,scopedReceipts16,pt,nt]
 197
 198  /-- Physical transaction evidence implies every corresponding retained clause. -/
 199  theorem full_implies_except7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
 200      (t : ObservedTransaction13) (rs : List (List Receipt1))
 201      (h : PhysicalTransaction pool token key t rs) : transactionExcept7 dropped pool token key t rs := by
 202    obtain ⟨⟨entry,rest⟩,rollback,success⟩ := h
 203    refine ⟨Or.inr entry,?_,Or.inr rollback,Or.inr success⟩
 204    cases hc : t.1.committed <;> simp only [hc,Bool.false_eq_true,ite_false,ite_true] at rest ⊢
 205    · exact Or.inr rest
 206    · obtain ⟨roots,thread,receipts,rules⟩ := rest
 207      refine ⟨Or.inr roots,Or.inr thread,Or.inr receipts,?_⟩
 208      intro r hr
 209      obtain ⟨su,ep,fr,ne,ef,sc⟩ := rules r hr
 210      exact ⟨Or.inr su,Or.inr ep,Or.inr fr,Or.inr ne,Or.inr ef,Or.inr sc⟩
 211
 212  /-- AllCallsSucceeded can be removed without changing the amount conclusion.
 213  Hence no single-premise conclusion violator for this clause exists. -/
 214  theorem no_single_allSuccess7 (pool token key : solana_pubkey.Pubkey)
 215      (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
 216      (obs : Observations1) (b a : PhysicalAccountState)
 217      (width : initial.copied_data.deref.val.length = 165) (image : b key = initial)
 218      (thread : Transactions13 ts b a)
 219      (physical : List.Forall₂ (fun t rs => PhysicalTransaction4 pool token key t rs ∧
 220        (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs) :
 221      SolvencyConclusion4 pool token key obs b a := by
 222    have start : (b key).copied_data.deref.val.length = 165 := by rw [image]; exact width
 223    have result := sequence_accounting7 pool token key ts obs b a thread physical start
 224    exact ⟨_,_,width_amount7 _ start,width_amount7 _ result.1,by omega⟩
 225
 226  #print axioms tooth_width7
 227  #print axioms tooth_initial7
 228  #print axioms tooth_thread7
 229  #print axioms tooth_entry7
 230  #print axioms tooth_rootThread7
 231  #print axioms tooth_rollback7
 232  #print axioms tooth_endpoints7
 233  #print axioms tooth_frames7
 234  #print axioms tooth_nested7
 235  #print axioms no_single_allSuccess7
 236  end AspisRefine.BorrowFix7Teeth
 237  end
```
