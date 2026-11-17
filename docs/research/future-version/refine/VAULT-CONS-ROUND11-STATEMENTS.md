# Round 11 structural audit: full source and printed statements

Status: target not yet established. These are interface tests, not deployed-execution counterexamples.

```lean
   1: import AspisVaultClosePrefix10
   2: import AspisVaultAmountClassification4
   3: 
   4: /-! Round 11 interface audit. These are structural countermodels to an
   5: endpoint-to-call-tree inference, NOT counterexamples to deployed execution.
   6: No new runtime contract, exclusion premise, or security theorem is installed.
   7: The requested custody exclusion remains unproved. -/
   8: noncomputable section
   9: namespace AspisRefine.Pool.VaultCons.Gap11
  10: open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  11: open AspisRefine.Pool.VaultConfig.Split11
  12: open AspisRefine.Pool.VaultConfig.Sequence13
  13: open Trace6 Owner8
  14: 
  15: /-- Root13 observes endpoints, source computations and the supplied Step11
  16: list. It does not relate a Pool source log to the raw body's call occurrences.
  17: Keep even the root instruction, infos, signer list and outcome unchanged. -/
  18: theorem root13_body_unconstrained11
  19:     (pool token mint pda key : solana_pubkey.Pubkey)
  20:     (initial : account_write.AccountCopyV1)
  21:     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  22:     (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  23:     (success : Bool) (old replacement : Execution21) (events : List Step11)
  24:     (source : Root13 pool token mint pda key initial
  25:       (.call ix infos signers b a success old) events) :
  26:     Root13 pool token mint pda key initial
  27:       (.call ix infos signers b a success replacement) events := by
  28:   cases source with
  29:   | terminal => apply Root13.terminal <;> assumption
  30:   | handler => apply Root13.handler <;> assumption
  31:   | nonPool => apply Root13.nonPool <;> assumption
  32: 
  33: /-- Append an arbitrary successful identity-endpoint call. This operation
  34: preserves all physical root endpoints; it changes the committed call list. -/
  35: def insert11 (rootIx extraIx : solana_instruction.Instruction)
  36:     (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
  37:     (rootSigners extraSigners : List solana_pubkey.Pubkey)
  38:     (b a : PhysicalAccountState) (body : Execution21) : Execution21 :=
  39:   .call rootIx rootInfos rootSigners b a true
  40:     (.seq body (.call extraIx extraInfos extraSigners a a true (.atom a a)))
  41: 
  42: /-- In particular the inserted call is an actual successful occurrence in
  43: the unchanged round-6 positional traversal, with the exact Pool ancestry. -/
  44: theorem inserted_occurrence11
  45:     (rootIx extraIx : solana_instruction.Instruction)
  46:     (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
  47:     (rootSigners extraSigners : List solana_pubkey.Pubkey)
  48:     (b a : PhysicalAccountState) (body : Execution21) :
  49:     (extraIx,[rootIx.program_id]) ∈
  50:       allReceipts10 [] (insert11 rootIx extraIx rootInfos extraInfos
  51:         rootSigners extraSigners b a body) := by
  52:   simp [insert11,allReceipts10]
  53: 
  54: /-- The SAME Root13 evidence survives that insertion; neither the actual
  55: source equation nor its SDK/primitive hypotheses are changed. This includes
  56: the Pool terminal and other-handler source-shape evidence inside Root13. -/
  57: theorem root13_insertion11
  58:     (pool token mint pda key : solana_pubkey.Pubkey)
  59:     (initial : account_write.AccountCopyV1)
  60:     (rootIx extraIx : solana_instruction.Instruction)
  61:     (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
  62:     (rootSigners extraSigners : List solana_pubkey.Pubkey)
  63:     (b a : PhysicalAccountState) (body : Execution21) (events : List Step11)
  64:     (source : Root13 pool token mint pda key initial
  65:       (.call rootIx rootInfos rootSigners b a true body) events) :
  66:     Root13 pool token mint pda key initial
  67:       (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) events :=
  68:   root13_body_unconstrained11 pool token mint pda key initial rootIx rootInfos rootSigners
  69:     b a true body _ events source
  70: 
  71: /-- Raw6 checks the instruction interpretation and recursive threading, not
  72: source-log provenance. If that interpretation allows the identity call, raw
  73: validity is also retained. This is a structural test, not a validator instance.
  74: The identity-write input is explicit and is never assumed for arbitrary writes. -/
  75: theorem raw_insertion11 (writes : Writes6) (exec : Exec6)
  76:     (rootIx extraIx : solana_instruction.Instruction)
  77:     (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
  78:     (rootSigners extraSigners : List solana_pubkey.Pubkey)
  79:     (b a : PhysicalAccountState) (body : Execution21)
  80:     (raw : Raw6 writes exec (.call rootIx rootInfos rootSigners b a true body))
  81:     (extra : exec extraIx a = some a) (identityWrite : writes a a) :
  82:     Raw6 writes exec
  83:       (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) := by
  84:   obtain ⟨inv,valid,first,last⟩ := raw
  85:   exact ⟨inv,⟨valid,⟨extra,identityWrite,rfl,rfl⟩,last⟩,first,rfl⟩
  86: 
  87: /-- Round 10's per-mutation rules see no owner/data mutation in the appended
  88: identity atom. No pending owner-change fact is used to license a mutation. -/
  89: theorem runtime_insertion11
  90:     (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
  91:     (program : solana_pubkey.Pubkey)
  92:     (rootIx extraIx : solana_instruction.Instruction)
  93:     (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
  94:     (rootSigners extraSigners : List solana_pubkey.Pubkey)
  95:     (b a : PhysicalAccountState) (body : Execution21)
  96:     (runtime : Runtime8 writable program
  97:       (.call rootIx rootInfos rootSigners b a true body)) :
  98:     Runtime8 writable program
  99:       (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) := by
 100:   exact ⟨runtime,⟨fun _ _ => rfl,fun _ changed => False.elim (changed rfl)⟩⟩
 101: 
 102: /-- The direct Token no-CPI/owner-change projection also accepts this
 103: identity body. The enclosing root is foreign, as an actual Pool root is. -/
 104: theorem token_source_insertion11
 105:     (token : solana_pubkey.Pubkey)
 106:     (rootIx extraIx : solana_instruction.Instruction)
 107:     (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
 108:     (rootSigners extraSigners : List solana_pubkey.Pubkey)
 109:     (b a : PhysicalAccountState) (body : Execution21)
 110:     (foreign : rootIx.program_id ≠ token)
 111:     (source : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token
 112:       (.call rootIx rootInfos rootSigners b a true body)) :
 113:     AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token
 114:       (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) := by
 115:   refine ⟨fun eq => False.elim (foreign eq),source.2,?_,True.intro⟩
 116:   intro _ key changed
 117:   exact False.elim (changed rfl)
 118: 
 119: /-- A zero Burn is numerically invisible to round 4, while still being a
 120: Burn occurrence forbidden by the requested round-11 statement. Ordinary
 121: owner validation is still required for zero Burn by the external processor.
 122: This is about the existing RawEffect3 formula only, not Token success. -/
 123: theorem zero_burn_effect11 (key : solana_pubkey.Pubkey)
 124:     (a : account_write.AccountCopyV1) (n : Nat)
 125:     (amount : vaultAmount1 a = some n) (bound : n < 2^64) :
 126:     RawEffect3 (.burn key 0) key a a := by
 127:   exact ⟨n,amount,bound,n,amount,bound,by simp [movement3],fun _ => rfl⟩
 128: 
 129: /-- The unfiltered complete receipt list really contains the inserted
 130: instruction even if a later ledger gives it numeric zero. -/
 131: theorem inserted_burn11
 132:     (pool token mint pda key : solana_pubkey.Pubkey)
 133:     (initial : account_write.AccountCopyV1)
 134:     (rootIx burnIx : solana_instruction.Instruction)
 135:     (rootInfos burnInfos : Slice solana_account_info.AccountInfo)
 136:     (rootSigners burnSigners : List solana_pubkey.Pubkey)
 137:     (b a : PhysicalAccountState) (body : Execution21) (events : List Step11)
 138:     (source : Root13 pool token mint pda key initial
 139:       (.call rootIx rootInfos rootSigners b a true body) events)
 140:     (decoded : instructionOp3 (burnIx,[rootIx.program_id]) = some (.burn key 0)) :
 141:     ∃ e, Root13 pool token mint pda key initial e events ∧ e.RootSuccess ∧
 142:       e.pre = b ∧ e.post = a ∧
 143:       ∃ r ∈ allReceipts10 [] e, instructionOp3 r = some (.burn key 0) := by
 144:   exact ⟨insert11 rootIx burnIx rootInfos burnInfos rootSigners burnSigners b a body,
 145:     root13_insertion11 pool token mint pda key initial rootIx burnIx rootInfos burnInfos
 146:       rootSigners burnSigners b a body events source,rfl,rfl,rfl,
 147:     (burnIx,[rootIx.program_id]),inserted_occurrence11 _ _ _ _ _ _ _ _ _,decoded⟩
 148: 
 149: /-- Change only each root's internal body. All transaction fields except
 150: its instruction list remain literal projections of the original observation. -/
 151: def changeBody11 (f : Execution21 → Execution21) : Execution21 → Execution21
 152:   | .call ix infos signers b a success body => .call ix infos signers b a success (f body)
 153:   | other => other
 154: 
 155: def changeTransaction11 (f : Execution21 → Execution21) (t : ObservedTransaction13) :
 156:     ObservedTransaction13 :=
 157:   let roots := t.2.map (fun r => (changeBody11 f r.1,r.2))
 158:   ({t.1 with instructions := roots.map Prod.fst}, roots)
 159: 
 160: theorem changed_pre11 (f : Execution21 → Execution21) (e : Execution21) :
 161:     (changeBody11 f e).pre = e.pre := by cases e <;> rfl
 162: 
 163: theorem changed_post11 (f : Execution21 → Execution21) (e : Execution21) :
 164:     (changeBody11 f e).post = e.post := by cases e <;> rfl
 165: 
 166: theorem changed_thread11 (f : Execution21 → Execution21) (es : List Execution21)
 167:     (b a : PhysicalAccountState) (thread : Thread21 es b a) :
 168:     Thread21 (es.map (changeBody11 f)) b a := by
 169:   induction thread with
 170:   | nil => exact .nil _
 171:   | cons e es b a first tail ih =>
 172:     exact .cons _ _ _ _ ((changed_pre11 f e).trans first)
 173:       (by rw [changed_post11]; exact ih)
 174: 
 175: /-- The complete existing CommittedTrace13 package is insensitive to these
 176: body changes. Raw validator/source linkage is NOT a conclusion of this lemma.
 177: In particular this is not an assertion that the changed tree is physical. -/
 178: theorem committed_trace_body_unconstrained11
 179:     (f : Execution21 → Execution21)
 180:     (pool system token mint pda key : solana_pubkey.Pubkey)
 181:     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13)
 182:     (source : CommittedTrace13 pool system token mint pda key initial t) :
 183:     CommittedTrace13 pool system token mint pda key initial (changeTransaction11 f t) := by
 184:   obtain ⟨committed,roots,thread,evidence,preprocess⟩ := source
 185:   refine ⟨committed,rfl,?_,?_,preprocess⟩
 186:   · have mapped := changed_thread11 f _ _ _ thread
 187:     rw [roots] at mapped
 188:     simpa [changeTransaction11,List.map_map,Function.comp_def] using mapped
 189:   · intro r mem
 190:     obtain ⟨old,member,rfl⟩ := List.mem_map.mp mem
 191:     obtain ⟨src,success⟩ := evidence old member
 192:     rcases old with ⟨e,events⟩
 193:     cases e with
 194:     | atom => exact False.elim success
 195:     | seq => exact False.elim success
 196:     | call ix infos signers b a outcome body =>
 197:       exact ⟨root13_body_unconstrained11 pool token mint pda key initial
 198:         ix infos signers b a outcome body (f body) events src,success⟩
 199: 
 200: /-- Physical transaction threading, including the empty sequence, also
 201: survives. This is exactly Transactions13, not a weakened sequence carrier. -/
 202: theorem transactions_body_unconstrained11 (f : Execution21 → Execution21)
 203:     (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
 204:     (thread : Transactions13 ts before after) :
 205:     Transactions13 (ts.map (changeTransaction11 f)) before after := by
 206:   induction ts generalizing before with
 207:   | nil => exact thread
 208:   | cons t ts ih => exact ⟨thread.1,ih _ thread.2⟩
 209: 
 210: set_option pp.fullNames true
 211: set_option pp.piBinderNames true
 212: #check @root13_body_unconstrained11
 213: #check @root13_insertion11
 214: #check @raw_insertion11
 215: #check @runtime_insertion11
 216: #check @token_source_insertion11
 217: #check @inserted_burn11
 218: #print axioms root13_body_unconstrained11
 219: #print axioms inserted_occurrence11
 220: #print axioms root13_insertion11
 221: #print axioms raw_insertion11
 222: #print axioms runtime_insertion11
 223: #print axioms token_source_insertion11
 224: #print axioms zero_burn_effect11
 225: #print axioms inserted_burn11
 226: #check @committed_trace_body_unconstrained11
 227: #check @transactions_body_unconstrained11
 228: #print axioms changed_pre11
 229: #print axioms changed_post11
 230: #print axioms changed_thread11
 231: #print axioms committed_trace_body_unconstrained11
 232: #print axioms transactions_body_unconstrained11
 233: end AspisRefine.Pool.VaultCons.Gap11
 234: end
```

## Final compiler stdout

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
a814ae4a0ae9d8eee887dc5154c3a84e5ea70c75d29a46af1576160ef7904558  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultCustodyExclusionGap11.lean
AspisRefine.Pool.VaultCons.Gap11.root13_body_unconstrained11 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (b a : AspisX2.PhysicalAccountState) (success : Bool) (old replacement : AspisRefine.Payment.Execution21)
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (source :
    AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (AspisRefine.Payment.Execution21.call ix infos signers b a success old) events),
  AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
    (AspisRefine.Payment.Execution21.call ix infos signers b a success replacement) events
AspisRefine.Pool.VaultCons.Gap11.root13_insertion11 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (rootIx extraIx : AspisX2.solana_instruction.Instruction)
  (rootInfos extraInfos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (rootSigners extraSigners : List solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (source :
    AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (AspisRefine.Payment.Execution21.call rootIx rootInfos rootSigners b a Bool.true body) events),
  AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
    (AspisRefine.Pool.VaultCons.Gap11.insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body)
    events
AspisRefine.Pool.VaultCons.Gap11.raw_insertion11 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (rootIx extraIx : AspisX2.solana_instruction.Instruction)
  (rootInfos extraInfos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (rootSigners extraSigners : List solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (raw :
    AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec
      (AspisRefine.Payment.Execution21.call rootIx rootInfos rootSigners b a Bool.true body))
  (extra : exec extraIx a = Option.some a) (identityWrite : writes a a),
  AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec
    (AspisRefine.Pool.VaultCons.Gap11.insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body)
AspisRefine.Pool.VaultCons.Gap11.runtime_insertion11 : ∀ (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
  (program : solana_pubkey.Pubkey) (rootIx extraIx : AspisX2.solana_instruction.Instruction)
  (rootInfos extraInfos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (rootSigners extraSigners : List solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (runtime :
    AspisRefine.Pool.VaultCons.Owner8.Runtime8 writable program
      (AspisRefine.Payment.Execution21.call rootIx rootInfos rootSigners b a Bool.true body)),
  AspisRefine.Pool.VaultCons.Owner8.Runtime8 writable program
    (AspisRefine.Pool.VaultCons.Gap11.insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body)
AspisRefine.Pool.VaultCons.Gap11.token_source_insertion11 : ∀ (token : solana_pubkey.Pubkey)
  (rootIx extraIx : AspisX2.solana_instruction.Instruction)
  (rootInfos extraInfos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (rootSigners extraSigners : List solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (foreign : rootIx.program_id ≠ token)
  (source :
    AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token
      (AspisRefine.Payment.Execution21.call rootIx rootInfos rootSigners b a Bool.true body)),
  AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token
    (AspisRefine.Pool.VaultCons.Gap11.insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body)
AspisRefine.Pool.VaultCons.Gap11.inserted_burn11 : ∀ (pool token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (rootIx burnIx : AspisX2.solana_instruction.Instruction)
  (rootInfos burnInfos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (rootSigners burnSigners : List solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (source :
    AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (AspisRefine.Payment.Execution21.call rootIx rootInfos rootSigners b a Bool.true body) events)
  (decoded :
    AspisRefine.Pool.VaultCons.instructionOp3 (burnIx, [rootIx.program_id]) =
      Option.some (AspisRefine.Pool.VaultCons.AmountOp3.burn key 0)),
  ∃ e,
    AspisRefine.Pool.VaultConfig.Sequence13.Root13 pool token mint pda key initial e events ∧
      e.RootSuccess ∧
        e.pre = b ∧
          e.post = a ∧
            ∃ r ∈ AspisRefine.Pool.VaultCons.Owner8.allReceipts10 [] e,
              AspisRefine.Pool.VaultCons.instructionOp3 r =
                Option.some (AspisRefine.Pool.VaultCons.AmountOp3.burn key 0)
'AspisRefine.Pool.VaultCons.Gap11.root13_body_unconstrained11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Gap11.inserted_occurrence11' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.root13_insertion11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Gap11.raw_insertion11' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.runtime_insertion11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.token_source_insertion11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.zero_burn_effect11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.Gap11.inserted_burn11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.Pool.VaultCons.Gap11.committed_trace_body_unconstrained11 : ∀
  (f : AspisRefine.Payment.Execution21 → AspisRefine.Payment.Execution21)
  (pool system token mint pda key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
  (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source : AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t),
  AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial
    (AspisRefine.Pool.VaultCons.Gap11.changeTransaction11 f t)
AspisRefine.Pool.VaultCons.Gap11.transactions_body_unconstrained11 : ∀
  (f : AspisRefine.Payment.Execution21 → AspisRefine.Payment.Execution21)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.Pool.VaultConfig.Sequence13.Transactions13
    (List.map (AspisRefine.Pool.VaultCons.Gap11.changeTransaction11 f) ts) before after
'AspisRefine.Pool.VaultCons.Gap11.changed_pre11' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.changed_post11' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.changed_thread11' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Gap11.committed_trace_body_unconstrained11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Gap11.transactions_body_unconstrained11' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

```
