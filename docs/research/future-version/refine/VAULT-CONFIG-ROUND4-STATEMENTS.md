# Round 4 — full statements and definitions

Source: `lean/refine/contracts/RuntimeCpi_poolTokenTransferChecked.lean`.

```lean
   1 import AspisVaultPrimitive3
   2 import AspisVaultConfiguration
   3 import contracts.RuntimeFaithful31
   4 
   5 /-! Round 4. ADOPTED RuntimeCpi row, ASPIS-TRUST-- RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).S-20261112.md:103,
   6 quoted verbatim:
   7 - RuntimeCpi. Realiser: the validator, not the SDK (solana-cpi 2.2.1 lib.rs:300-326 only calls sol_invoke_signed_rust; the account refresh is solana-program-runtime cpi.rs:1234). Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state; key, is_signer, is_writable, executable and rent_epoch are unchanged; read-only accounts are untouched. The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row and are checkable against no SDK crate: they rest on the program versions deployed on the cluster, recorded in the manifest. The CPI read-back boundary (R2F) copies exactly the refreshed fields (owner, lamports, data).
   8 
   9 ADOPTED SPL-LEGACY-EXEC21 wording (P1-ACC-ROUND21-CUSTODY.md):
  10 For the measured, deployed legacy Tokenkeg program, its successful instructions
  11 have the SPL Token state-transition semantics. In particular, for an existing,
  12 initialized, non-native token account whose token authority is the canonical
  13 Pool PDA (not a multisig or the system/incinerator special owner), a strict
  14 decrease in its amount at a token instruction is a Transfer/TransferChecked or
  15 Burn/BurnChecked from that account. Authority validation succeeds for its
  16 owner or its recorded delegate; for the delegate, the delegated allowance must
  17 cover the amount. For this non-multisig authority, validation requires the
  18 runtime signer privilege. Transfer to a distinct destination of the same mint
  19 subtracts the encoded amount from source and adds it to destination, with
  20 checked arithmetic; self-transfer does not create a strict debit. An error
  21 rolls back that instruction's changes. Token data cannot be changed directly
  22 by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
  23 image must be linked to these semantics at release.
  24 
  25 This contract is the clean non-native TransferChecked byte-effect projection
  26 of those full semantics, not a new adoption or a decoder/deployment proof.
  27 It deliberately leaves the new amount unspecified: checked amount arithmetic,
  28 authority validation, mint/decimal checks and rejection semantics are not
  29 needed for this projection and are not claimed proved here. The unchanged
  30 case includes self-transfer. Delegated source accounts are excluded by Clean;
  31 no such exclusion is imposed on a distinct destination's delegate fields.
  32 The supplied unsigned/signed functions are literally the fold parameters.
  33 -/
  34 noncomputable section
  35 namespace AspisX2
  36 open Aeneas Aeneas.Std
  37 open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Primitive3
  38 
  39 /-- Decode just the TransferChecked tag, exact data length and source/destination
  40 meta positions. Successful Token execution supplies all remaining validation.
  41 No source account is inferred from an AccountInfo display name. -/
  42 def transferChecked4 (ix : solana_instruction.Instruction)
  43     (source destination : solana_pubkey.Pubkey) : Prop :=
  44   vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok ix.program_id ∧
  45   ix.data.slice.val.head? = some (12#u8) ∧ ix.data.slice.val.length = 10 ∧
  46   ∃ sm dm, Slice.index_usize ix.accounts.slice 0#usize = .ok sm ∧
  47     Slice.index_usize ix.accounts.slice 2#usize = .ok dm ∧
  48     sm.pubkey = source ∧ dm.pubkey = destination
  49 
  50 /-- The exact clean initialized domain for the selected vault account.
  51 For a destination only non-native is required; for a source the clean base
  52 rules out the delegated branch's allowance/delegate writes. Parser-to-image
  53 linkage and the deployed Token image remain the adopted row's release inputs. -/
  54 def transferVault4 (before : PhysicalAccountState)
  55     (source destination key : solana_pubkey.Pubkey) : Prop :=
  56   (key = source ∨ key = destination) ∧
  57   ∃ token tokenProgram,
  58     vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokenProgram ∧
  59     (before key).copied_owner = tokenProgram ∧
  60     vault.parse_legacy_token_account_v1 (before key).copied_data.deref = .ok (.Ok token) ∧
  61     72 ≤ (before key).copied_data.deref.val.length ∧
  62     token.is_native = false ∧ (key = source → Clean token)
  63 
  64 /-- Byte packing effect, prior to taking the configuration projection.
  65 No claim about lamports is made. Both cases preserve program ownership.
  66 The existential amount is the eight bytes packed by Token, not an assumed
  67 configurationBytes equality. -/
  68 def transferBytes4 (before after : account_write.AccountCopyV1) : Prop :=
  69   after.copied_owner = before.copied_owner ∧
  70   (after.copied_data.deref.val = before.copied_data.deref.val ∨
  71     ∃ amount : List U8, amount.length = 8 ∧
  72       after.copied_data.deref.val = replaceAmount before.copied_data.deref.val amount)
  73 
  74 /-- One shared contract on the SAME two interpretations used by Faithful31.
  75 This is only the successful clean TransferChecked projection of the adopted
  76 full Token semantics. It asserts no whole-fold or source-call provenance. -/
  77 def _root_.AspisContracts.RuntimeCpi.poolTokenTransferChecked
  78     (unsigned : InvocationPostState) (signed : SignedInvocationPostState) : Prop :=
  79   (∀ ix infos before source destination key,
  80     transferChecked4 ix source destination → transferVault4 before source destination key →
  81     solana_program.program.invoke ix infos = .ok (.Ok ()) →
  82     transferBytes4 (before key) (unsigned ix infos before key)) ∧
  83   (∀ ix infos seeds before source destination key,
  84     transferChecked4 ix source destination → transferVault4 before source destination key →
  85     solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) →
  86     transferBytes4 (before key) (signed ix infos seeds before key))
  87 
  88 end AspisX2
  89 namespace AspisRefine.Pool.VaultConfig.Token4
  90 open Aeneas Aeneas.Std AspisX2
  91 open Primitive3 AspisRefine.Pool.Faithful31
  92 
  93 /-- The byte-effect contract yields the requested configuration equality by
  94 Round 3's symbolic replacement lemma, without evaluating a concrete account. -/
  95 theorem bytes_configuration (before after : account_write.AccountCopyV1)
  96     (size : 72 ≤ before.copied_data.deref.val.length)
  97     (effect : transferBytes4 before after) :
  98     configurationBytes after = configurationBytes before := by
  99   obtain ⟨owner, same | ⟨amount, length, packed⟩⟩ := effect
 100   · exact Prod.ext owner (by simp only [configurationBytes, same])
 101   · apply Prod.ext owner
 102     change after.copied_data.deref.val.take 64 ++ after.copied_data.deref.val.drop 72 = _
 103     rw [packed]
 104     exact replaceAmount_configuration _ amount size length
 105 
 106 /-- Actual unsigned fold primitive, with no replacement post-function. -/
 107 theorem unsigned_configuration {R : Type}
 108     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 109     (row : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
 110     (r s : R) (ix : solana_instruction.Instruction)
 111     (infos : Slice solana_account_info.AccountInfo)
 112     (before : PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
 113     (instruction : transferChecked4 ix source destination)
 114     (vault : transferVault4 before source destination key)
 115     (success : solana_program.program.invoke ix infos = .ok (.Ok ())) :
 116     configurationBytes (poolEffect unsigned signed before (.invoke r s ix infos (.Ok ())) key) =
 117       configurationBytes (before key) := by
 118   have size : 72 ≤ (before key).copied_data.deref.val.length := by
 119     obtain ⟨token, program, _, _, _, size, _, _⟩ := vault.2
 120     exact size
 121   exact bytes_configuration _ _ size
 122     (row.1 ix infos before source destination key instruction vault success)
 123 
 124 /-- Actual signed fold primitive; seeds are the occurrence's supplied seeds. -/
 125 theorem signed_configuration {R : Type}
 126     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 127     (row : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
 128     (r s : R) (ix : solana_instruction.Instruction)
 129     (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
 130     (before : PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
 131     (instruction : transferChecked4 ix source destination)
 132     (vault : transferVault4 before source destination key)
 133     (success : solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())) :
 134     configurationBytes (poolEffect unsigned signed before
 135       (.invoke_signed r s ix infos seeds (.Ok ())) key) = configurationBytes (before key) := by
 136   have size : 72 ≤ (before key).copied_data.deref.val.length := by
 137     obtain ⟨token, program, _, _, _, size, _, _⟩ := vault.2
 138     exact size
 139   exact bytes_configuration _ _ size
 140     (row.2 ix infos seeds before source destination key instruction vault success)
 141 
 142 /-- Structural satisfier only: identity has an allowed unchanged byte effect.
 143 This does not assert identity implements actual positive distinct transfers. -/
 144 theorem satisfier : AspisContracts.RuntimeCpi.poolTokenTransferChecked
 145     identityUnsigned identitySigned := by
 146   constructor
 147   · intro ix infos before source destination key _ _ _
 148     exact ⟨rfl, Or.inl rfl⟩
 149   · intro ix infos seeds before source destination key _ _ _
 150     exact ⟨rfl, Or.inl rfl⟩
 151 
 152 /-- A concrete bad interpretation used only for the contract test. -/
 153 def changedOwner (owner : solana_pubkey.Pubkey) : InvocationPostState :=
 154   fun _ _ before key => { before key with copied_owner := owner }
 155 
 156 /-- Non-vacuous-on-the-supplied-occurrence violator: a successful clean Token
 157 transfer cannot use a post-function changing the selected vault's program owner.
 158 The instruction, clean pre-state and success must be supplied, not fabricated
 159 from the opaque runtime. This is a contract test, not a deployment finding. -/
 160 theorem violator (owner : solana_pubkey.Pubkey) (signed : SignedInvocationPostState)
 161     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 162     (before : PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
 163     (instruction : transferChecked4 ix source destination)
 164     (vault : transferVault4 before source destination key)
 165     (success : solana_program.program.invoke ix infos = .ok (.Ok ()))
 166     (changed : owner ≠ (before key).copied_owner) :
 167     ¬ AspisContracts.RuntimeCpi.poolTokenTransferChecked (changedOwner owner) signed := by
 168   intro row
 169   exact changed (row.1 ix infos before source destination key instruction vault success).1
 170 
 171 set_option pp.fullNames true
 172 set_option pp.piBinderNames true
 173 #check @bytes_configuration
 174 #check @unsigned_configuration
 175 #check @signed_configuration
 176 #check @satisfier
 177 #check @violator
 178 #print axioms bytes_configuration
 179 #print axioms unsigned_configuration
 180 #print axioms signed_configuration
 181 #print axioms satisfier
 182 #print axioms violator
 183 end AspisRefine.Pool.VaultConfig.Token4
 184 end
```

Final X20 elaborated statements and axiom audit (`VAULT-r4-token-03`):

```text
AspisRefine.Pool.VaultConfig.Token4.bytes_configuration : ∀ (before after : AspisX2.account_write.AccountCopyV1)
  (size : 72 ≤ (↑before.copied_data.deref).length) (effect : AspisX2.transferBytes4 before after),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes after =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes before
@AspisRefine.Pool.VaultConfig.Token4.unsigned_configuration : ∀ {R : Type} (unsigned : AspisX2.InvocationPostState)
  (signed : AspisX2.SignedInvocationPostState)
  (row : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed) (r s : R)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (before : AspisX2.PhysicalAccountState) (source destination key : solana_pubkey.Pubkey)
  (instruction : AspisX2.transferChecked4 ix source destination)
  (vault : AspisX2.transferVault4 before source destination key)
  (success :
    AspisX2.solana_program.program.invoke ix infos = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes
      (AspisRefine.Pool.Faithful31.poolEffect unsigned signed before
        (AspisRefine.Pool.Logged28.CallRecord.invoke r s ix infos (Aeneas.Std.core.result.Result.Ok ())) key) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (before key)
@AspisRefine.Pool.VaultConfig.Token4.signed_configuration : ∀ {R : Type} (unsigned : AspisX2.InvocationPostState)
  (signed : AspisX2.SignedInvocationPostState)
  (row : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed) (r s : R)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))) (before : AspisX2.PhysicalAccountState)
  (source destination key : solana_pubkey.Pubkey) (instruction : AspisX2.transferChecked4 ix source destination)
  (vault : AspisX2.transferVault4 before source destination key)
  (success :
    AspisX2.solana_program.program.invoke_signed ix infos seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes
      (AspisRefine.Pool.Faithful31.poolEffect unsigned signed before
        (AspisRefine.Pool.Logged28.CallRecord.invoke_signed r s ix infos seeds (Aeneas.Std.core.result.Result.Ok ()))
        key) =
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes (before key)
AspisRefine.Pool.VaultConfig.Token4.satisfier : AspisContracts.RuntimeCpi.poolTokenTransferChecked
  AspisRefine.Pool.Faithful31.identityUnsigned AspisRefine.Pool.Faithful31.identitySigned
AspisRefine.Pool.VaultConfig.Token4.violator : ∀ (owner : solana_pubkey.Pubkey)
  (signed : AspisX2.SignedInvocationPostState) (ix : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (before : AspisX2.PhysicalAccountState)
  (source destination key : solana_pubkey.Pubkey) (instruction : AspisX2.transferChecked4 ix source destination)
  (vault : AspisX2.transferVault4 before source destination key)
  (success :
    AspisX2.solana_program.program.invoke ix infos = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()))
  (changed : owner ≠ (before key).copied_owner),
  ¬AspisContracts.RuntimeCpi.poolTokenTransferChecked (AspisRefine.Pool.VaultConfig.Token4.changedOwner owner) signed
'AspisRefine.Pool.VaultConfig.Token4.bytes_configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.Token4.unsigned_configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
'AspisRefine.Pool.VaultConfig.Token4.signed_configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
'AspisRefine.Pool.VaultConfig.Token4.satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
'AspisRefine.Pool.VaultConfig.Token4.violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array]
```
