# Round 5 full statements and axioms

Complete numbered source (definitions expand every statement):

```lean
  1: import AspisVaultPrimitive3
  2: import AspisVaultCallSafety
  3: import contracts.RuntimeFaithful31
  4: 
  5: /-! Round 5. ADOPTED RuntimeCpi row, quoted verbatim from
  6: research:ASPIS-TRUST-ROWS-20261112.md:103:
  7: - RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).
  8: 
  9: Only the successful System field-footprint projection is specified here.
 10: The new account's data/owner and the create payer's lamports can change;
 11: allocate/assign do not move lamports; transfer changes only addressed lamports.
 12: A successful config-changing System operation requires a System-owned target;
 13: assign to the existing owner can succeed without a change. Thus the disjunction
 14: below retains that no-op case even for a non-System-owned target. No new owner
 15: adoption, instruction decoder, deployed-image linkage, balance arithmetic,
 16: all-WRITE source facts, fold induction or conservation is established here.
 17: -/
 18: noncomputable section
 19: namespace AspisX2
 20: open Aeneas Aeneas.Std
 21: 
 22: /-- Exact emitted builder provenance and addressed keys. Both seeded and
 23: unseeded forms used by the Pool are covered. A false config flag is transfer;
 24: a false debit flag is allocate/assign. No writable metas are guessed. -/
 25: inductive systemCall5 (ix : solana_instruction.Instruction) :
 26:     solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool → Bool → Prop where
 27:   | create (payer target owner : solana_pubkey.Pubkey) (amount space : U64)
 28:       (builder : solana_system_interface.instruction.create_account payer target amount space owner = .ok ix) :
 29:       systemCall5 ix payer target true true
 30:   | allocate (target : solana_pubkey.Pubkey) (space : U64)
 31:       (builder : solana_system_interface.instruction.allocate target space = .ok ix) :
 32:       systemCall5 ix target target true false
 33:   | assign (target owner : solana_pubkey.Pubkey)
 34:       (builder : solana_system_interface.instruction.assign target owner = .ok ix) :
 35:       systemCall5 ix target target true false
 36:   | createSeed (payer target base owner : solana_pubkey.Pubkey) (seed : Str) (amount space : U64)
 37:       (builder : solana_system_interface.instruction.create_account_with_seed payer target base seed amount space owner = .ok ix) :
 38:       systemCall5 ix payer target true true
 39:   | allocateSeed (target base owner : solana_pubkey.Pubkey) (seed : Str) (space : U64)
 40:       (builder : solana_system_interface.instruction.allocate_with_seed target base seed space owner = .ok ix) :
 41:       systemCall5 ix target target true false
 42:   | assignSeed (target base owner : solana_pubkey.Pubkey) (seed : Str)
 43:       (builder : solana_system_interface.instruction.assign_with_seed target base seed owner = .ok ix) :
 44:       systemCall5 ix target target true false
 45:   | transfer (payer target : solana_pubkey.Pubkey) (amount : U64)
 46:       (builder : solana_system_interface.instruction.transfer payer target amount = .ok ix) :
 47:       systemCall5 ix payer target false true
 48: 
 49: /-- Configuration is full data and owner; lamports are deliberately separate. -/
 50: def systemConfig5 (a : account_write.AccountCopyV1) := (a.copied_owner, a.copied_data)
 51: 
 52: /-- Callee field effects, not a stored vault-invariant conclusion. Unaddressed
 53: accounts are completely unchanged. Config changes require both the config
 54: operation and its System-owned addressed target. The no-op assign is retained.
 55: The amount and new data contents are intentionally unspecified. -/
 56: def systemFields5 (system payer target : solana_pubkey.Pubkey) (config debit : Bool)
 57:     (before after : PhysicalAccountState) : Prop :=
 58:   (∀ key, key ≠ target → key ≠ payer → after key = before key) ∧
 59:   (∀ key, config = false ∨ key ≠ target →
 60:     systemConfig5 (after key) = systemConfig5 (before key)) ∧
 61:   (systemConfig5 (after target) = systemConfig5 (before target) ∨
 62:     (before target).copied_owner = system) ∧
 63:   (∀ key, debit = false ∨ (key ≠ payer ∧ key ≠ target) →
 64:     (after key).copied_lamports = (before key).copied_lamports)
 65: 
 66: /-- The SAME unsigned and signed functions supplied to Faithful31.fold.
 67: Builder success identifies the instruction; actual invoke success selects the
 68: adopted row's successful domain, including for copy wrappers. -/
 69: def _root_.AspisContracts.RuntimeCpi.poolSystem
 70:     (unsigned : InvocationPostState) (signed : SignedInvocationPostState) : Prop :=
 71:   (∀ ix infos before system payer target config debit,
 72:     solana_sdk_ids.system_program.id = .ok system →
 73:     systemCall5 ix payer target config debit →
 74:     solana_program.program.invoke ix infos = .ok (.Ok ()) →
 75:     systemFields5 system payer target config debit before (unsigned ix infos before)) ∧
 76:   (∀ ix infos seeds before system payer target config debit,
 77:     solana_sdk_ids.system_program.id = .ok system →
 78:     systemCall5 ix payer target config debit →
 79:     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) →
 80:     systemFields5 system payer target config debit before (signed ix infos seeds before))
 81: 
 82: end AspisX2
 83: namespace AspisRefine.Pool.VaultConfig.System5
 84: open Aeneas Aeneas.Std AspisX2 Logged28 Faithful31 Primitive3
 85: 
 86: /-- Underlying successful runtime invocation for every one of the seven forms.
 87: Wrapper result alone is not silently converted to opaque invoke success. -/
 88: def success {R : Type} : CallRecord R → Prop
 89:   | .invoke _ _ ix infos _ | .invoke_copy_v1 _ _ ix infos _ _ |
 90:     .invoke_copy_two_v1 _ _ ix infos _ _ _ =>
 91:       solana_program.program.invoke ix infos = .ok (.Ok ())
 92:   | .invoke_signed _ _ ix infos seeds _ | .invoke_signed_copy_v1 _ _ ix infos seeds _ _ |
 93:     .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ |
 94:     .invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
 95:       solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())
 96: 
 97: /-- For any occurrence, hence every selected occurrence in a handler's log,
 98: prove the complete addressed field footprint on the actual fold primitive.
 99: Source success-to-runtime linkage is the existing RuntimeCpi boundary. -/
100: theorem occurrence_fields {R : Type}
101:     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
102:     (row : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
103:     (call : CallRecord R) (before : PhysicalAccountState)
104:     (system payer target : solana_pubkey.Pubkey) (config debit : Bool)
105:     (systemId : solana_sdk_ids.system_program.id = .ok system)
106:     (built : systemCall5 (instruction call) payer target config debit)
107:     (ok : success call) :
108:     systemFields5 system payer target config debit before
109:       (poolEffect unsigned signed before call) := by
110:   cases call <;> first
111:     | exact row.1 _ _ _ _ _ _ _ _ systemId built ok
112:     | exact row.2 _ _ _ _ _ _ _ _ _ systemId built ok
113: 
114: /-- A token-owned vault has a non-System owner. Even if its key aliases payer,
115: transfer destination, or the config target, its entire data and owner survive.
116: There is no lamports equality in this conclusion. -/
117: theorem fields_vault (system payer target vault : solana_pubkey.Pubkey)
118:     (config debit : Bool) (before after : PhysicalAccountState)
119:     (fields : systemFields5 system payer target config debit before after)
120:     (tokenOwner : (before vault).copied_owner ≠ system) :
121:     systemConfig5 (after vault) = systemConfig5 (before vault) := by
122:   by_cases same : vault = target
123:   · subst vault
124:     rcases fields.2.2.1 with unchanged | owned
125:     · exact unchanged
126:     · exact False.elim (tokenOwner owned)
127:   · exact fields.2.1 vault (Or.inr same)
128: 
129: /-- Same fold occurrence; full configuration equality, stronger than the
130: amount-erasing projection used for Token. No distinct-address premise. -/
131: theorem occurrence_vault {R : Type}
132:     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
133:     (row : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
134:     (call : CallRecord R) (before : PhysicalAccountState)
135:     (system payer target vault : solana_pubkey.Pubkey) (config debit : Bool)
136:     (systemId : solana_sdk_ids.system_program.id = .ok system)
137:     (built : systemCall5 (instruction call) payer target config debit)
138:     (ok : success call)
139:     (tokenOwner : (before vault).copied_owner ≠ system) :
140:     systemConfig5 (poolEffect unsigned signed before call vault) = systemConfig5 (before vault) ∧
141:     configurationBytes (poolEffect unsigned signed before call vault) = configurationBytes (before vault) := by
142:   have h := fields_vault system payer target vault config debit before _
143:     (occurrence_fields unsigned signed row call before system payer target config debit systemId built ok)
144:     tokenOwner
145:   refine ⟨h, ?_⟩
146:   have ho := congrArg Prod.fst h
147:   have hd := congrArg Prod.snd h
148:   exact Prod.ext ho (congrArg (fun d => d.deref.val.take 64 ++ d.deref.val.drop 72) hd)
149: 
150: /-- Identity satisfies only this footprint projection, not full positive
151: create/transfer amount semantics. -/
152: theorem satisfier : AspisContracts.RuntimeCpi.poolSystem identityUnsigned identitySigned := by
153:   constructor
154:   all_goals
155:     intros
156:     exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, Or.inl rfl, fun _ _ => rfl⟩
157: 
158: def changedOwner (owner : solana_pubkey.Pubkey) : InvocationPostState :=
159:   fun _ _ before key => { before key with copied_owner := owner }
160: 
161: /-- Supplied successful System occurrence with non-System vault owner: the
162: bad interpretation changing that owner violates the contract even for aliases.
163: Opaque runtime success and a distinct Pubkey are not fabricated here. -/
164: theorem violator (owner system payer target vault : solana_pubkey.Pubkey)
165:     (signed : SignedInvocationPostState) (ix : solana_instruction.Instruction)
166:     (infos : Slice solana_account_info.AccountInfo) (before : PhysicalAccountState)
167:     (config debit : Bool) (systemId : solana_sdk_ids.system_program.id = .ok system)
168:     (built : systemCall5 ix payer target config debit)
169:     (ok : solana_program.program.invoke ix infos = .ok (.Ok ()))
170:     (tokenOwner : (before vault).copied_owner ≠ system)
171:     (different : owner ≠ (before vault).copied_owner) :
172:     ¬ AspisContracts.RuntimeCpi.poolSystem (changedOwner owner) signed := by
173:   intro row
174:   have h := fields_vault system payer target vault config debit before _
175:     (row.1 ix infos before system payer target config debit systemId built ok) tokenOwner
176:   exact different (congrArg Prod.fst h)
177: 
178: set_option pp.fullNames true
179: set_option pp.piBinderNames true
180: #check @occurrence_fields
181: #print axioms occurrence_fields
182: #check @fields_vault
183: #print axioms fields_vault
184: #check @occurrence_vault
185: #print axioms occurrence_vault
186: #check @satisfier
187: #print axioms satisfier
188: #check @violator
189: #print axioms violator
190: end AspisRefine.Pool.VaultConfig.System5
191: end
```

Elaborated statements and axiom audits from the sole exit-0 compile:

```text
@AspisRefine.Pool.VaultConfig.System5.occurrence_fields : ∀ {R : Type} (unsigned : AspisX2.InvocationPostState)
  (signed : AspisX2.SignedInvocationPostState) (row : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (system payer target : solana_pubkey.Pubkey) (config debit : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config debit)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call),
  AspisX2.systemFields5 system payer target config debit before
    (AspisRefine.Pool.Faithful31.poolEffect unsigned signed before call)
'AspisRefine.Pool.VaultConfig.System5.occurrence_fields' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
AspisRefine.Pool.VaultConfig.System5.fields_vault : ∀ (system payer target vault : solana_pubkey.Pubkey)
  (config debit : Bool) (before after : AspisX2.PhysicalAccountState)
  (fields : AspisX2.systemFields5 system payer target config debit before after)
  (tokenOwner : (before vault).copied_owner ≠ system),
  AspisX2.systemConfig5 (after vault) = AspisX2.systemConfig5 (before vault)
'AspisRefine.Pool.VaultConfig.System5.fields_vault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
@AspisRefine.Pool.VaultConfig.System5.occurrence_vault : ∀ {R : Type} (unsigned : AspisX2.InvocationPostState)
  (signed : AspisX2.SignedInvocationPostState) (row : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
  (call : AspisRefine.Pool.Logged28.CallRecord R) (before : AspisX2.PhysicalAccountState)
  (system payer target vault : solana_pubkey.Pubkey) (config debit : Bool)
  (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 (AspisRefine.Pool.VaultConfig.instruction call) payer target config debit)
  (ok : AspisRefine.Pool.VaultConfig.System5.success call) (tokenOwner : (before vault).copied_owner ≠ system),
  AspisX2.systemConfig5 (AspisRefine.Pool.Faithful31.poolEffect unsigned signed before call vault) =
      AspisX2.systemConfig5 (before vault) ∧
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes
        (AspisRefine.Pool.Faithful31.poolEffect unsigned signed before call vault) =
      AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (before vault)
'AspisRefine.Pool.VaultConfig.System5.occurrence_vault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
AspisRefine.Pool.VaultConfig.System5.satisfier : AspisContracts.RuntimeCpi.poolSystem
  AspisRefine.Pool.Faithful31.identityUnsigned AspisRefine.Pool.Faithful31.identitySigned
'AspisRefine.Pool.VaultConfig.System5.satisfier' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
AspisRefine.Pool.VaultConfig.System5.violator : ∀ (owner system payer target vault : solana_pubkey.Pubkey)
  (signed : AspisX2.SignedInvocationPostState) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (before : AspisX2.PhysicalAccountState)
  (config debit : Bool) (systemId : AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system)
  (built : AspisX2.systemCall5 ix payer target config debit)
  (ok : AspisX2.solana_program.program.invoke ix infos = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (tokenOwner : (before vault).copied_owner ≠ system) (different : owner ≠ (before vault).copied_owner),
  ¬AspisContracts.RuntimeCpi.poolSystem (AspisRefine.Pool.VaultConfig.System5.changedOwner owner) signed
'AspisRefine.Pool.VaultConfig.System5.violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
```
