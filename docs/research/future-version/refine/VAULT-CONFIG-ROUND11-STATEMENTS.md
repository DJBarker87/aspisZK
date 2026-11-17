# Round 11 complete statements, definitions and axiom audits

## docs/research/future-version/lean/refine/AspisVaultCustodyBytes11.lean

```lean
   1 import AspisVaultFreezeGap10
   2 import AspisVaultConfiguration
   3 
   4 /-! Round 11: explicit split of round 9, as ruled in the round-10 FINDING.
   5 The earlier configurationBytes and freeze counterexample are retained unchanged.
   6 
   7 Contracts below project the ADOPTED SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
   8 paragraphs quoted verbatim in AspisVaultFreezeGap10. They introduce no axioms.
   9 SPL's full transition semantics supplies the packing/authorization alternatives;
  10 runtime supplies writer ownership and PDA signature provenance. Deployment
  11 linkage of the Token decoder/image and complete trace remains a release input.
  12 
  13 IMPORTANT SCOPE: absence of Pool ANYWHERE in the invocation ancestry is stronger
  14 than a non-Pool top-level program. We prove the former and expose the remaining
  15 source/trace link for the latter. We do not install the false projection that a
  16 non-Pool top-level caller precludes a nested Pool invoke_signed.
  17 
  18 Freeze authorization includes legacy Token multisig validation: the authority
  19 account itself need not carry signer privilege in that branch. 'Signed by the
  20 mint freeze authority' must mean this authorization, not always is_signer=true.
  21 -/
  22 noncomputable section
  23 namespace AspisRefine.Pool.VaultConfig.Split11
  24 open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
  25 
  26 /-- Program owner and the serialized custody fields: mint [0,32), authority
  27 [32,64), delegate [72,108), is_native [109,121), delegated_amount [121,129),
  28 close_authority [129,165). Amount [64,72) and state byte 108 are excluded.
  29 Optional payloads as well as tags are retained, as in the earlier projection. -/
  30 def custodyConfigurationBytes (account : account_write.AccountCopyV1) :=
  31   (account.copied_owner, account.copied_data.deref.val.take 64 ++
  32     (account.copied_data.deref.val.drop 72).take 36 ++
  33     account.copied_data.deref.val.drop 109)
  34 
  35 def stateByte11 (account : account_write.AccountCopyV1) : Option U8 :=
  36   (account.copied_data.deref.val.drop 108).head?
  37 
  38 /-- Full symbolic legacy packing; every component is variable. -/
  39 def packed11 (head amount delegate : List U8) (state : U8) (tail : List U8) :=
  40   head ++ amount ++ delegate ++ [state] ++ tail
  41 
  42 /-- Pure byte fact, independent of Token/runtime trust and concrete numerals. -/
  43 theorem packed_custody11 (account : account_write.AccountCopyV1)
  44     (head amount delegate tail : List U8) (state : U8)
  45     (headLength : head.length = 64) (amountLength : amount.length = 8)
  46     (delegateLength : delegate.length = 36)
  47     (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
  48     custodyConfigurationBytes account = (account.copied_owner, head ++ delegate ++ tail) := by
  49   simp [custodyConfigurationBytes, bytes, packed11, List.take_append,
  50     List.drop_append, headLength, amountLength, delegateLength]
  51 
  52 theorem packed_state11 (account : account_write.AccountCopyV1)
  53     (head amount delegate tail : List U8) (state : U8)
  54     (headLength : head.length = 64) (amountLength : amount.length = 8)
  55     (delegateLength : delegate.length = 36)
  56     (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
  57     stateByte11 account = some state := by
  58   simp [stateByte11, bytes, packed11, List.drop_append,
  59     headLength, amountLength, delegateLength]
  60 
  61 /-- Raw amount/state packing effect. This permits independent amount and state
  62 changes; authorization and opcode restrictions are separate clauses. -/
  63 def PackedEffect11 (before after : account_write.AccountCopyV1) : Prop :=
  64   after.copied_owner = before.copied_owner ∧
  65   ∃ head oldAmount newAmount delegate tail oldState newState,
  66     head.length = 64 ∧ oldAmount.length = 8 ∧ newAmount.length = 8 ∧
  67     delegate.length = 36 ∧ tail.length = 56 ∧
  68     before.copied_data.deref.val = packed11 head oldAmount delegate oldState tail ∧
  69     after.copied_data.deref.val = packed11 head newAmount delegate newState tail
  70 
  71 theorem packed_effect_custody11 (before after : account_write.AccountCopyV1)
  72     (effect : PackedEffect11 before after) :
  73     custodyConfigurationBytes after = custodyConfigurationBytes before := by
  74   obtain ⟨owner,h,oa,na,d,t,os,ns,hl,ol,nl,dl,_,b,a⟩ := effect
  75   rw [packed_custody11 after h na d t ns hl nl dl a,
  76     packed_custody11 before h oa d t os hl ol dl b,owner]
  77 
  78 /-- Named round-1 initial domain, not an assumed preservation fact. Borrowed
  79 and copied images must still be linked to the physical initial image. -/
  80 def Initial11 (token mint pda : solana_pubkey.Pubkey)
  81     (initial : account_write.AccountCopyV1) : Prop :=
  82   initial.copied_owner = token ∧
  83   vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  84   ∃ parsed, vault.parse_legacy_token_account_v1 initial.copied_data.deref = .ok (.Ok parsed) ∧
  85     parsed.mint = mint ∧ parsed.authority = pda ∧ Clean parsed
  86 
  87 /-- The named canonical-address precondition of RUNTIME-CUSTODY21. -/
  88 def Canonical11 (program pda : solana_pubkey.Pubkey) : Prop :=
  89   ∃ pool bump, vault.pool_v1_vault_authority_address program pool = .ok (pda,bump)
  90 
  91 def Live11 (account : account_write.AccountCopyV1) : Prop :=
  92   stateByte11 account = some (1#u8) ∨ stateByte11 account = some (2#u8)
  93 
  94 /-- Observation carrier only. `ancestors` lists ALL caller program ids, not
  95 just the immediate caller. Mint freeze authority is read at THIS occurrence. -/
  96 structure Step11 where
  97   program : solana_pubkey.Pubkey
  98   ancestors : List solana_pubkey.Pubkey
  99   signers : List solana_pubkey.Pubkey
 100   opcode : U8
 101   -- Decoder observation: non-multisig, non-system/incinerator vault authority.
 102   ordinaryVaultAuthority : Bool
 103   mint : solana_pubkey.Pubkey
 104   freezeAccountAuthority : solana_pubkey.Pubkey
 105   freezeAuthority : Option solana_pubkey.Pubkey
 106   multisigMembers : List solana_pubkey.Pubkey
 107   threshold : Nat
 108   before : account_write.AccountCopyV1
 109   after : account_write.AccountCopyV1
 110 
 111 /-- Exact authorization alternatives needed here. In the multisig alternative,
 112 observed distinct configured members provide the threshold. Decoder/linkage
 113 must identify the Token-owned initialized multisig, its m/n and member list.
 114 No fact about the state byte is contained in this predicate. -/
 115 def FreezeAuthorization11 (e : Step11) : Prop :=
 116   ∃ authority, e.freezeAuthority = some authority ∧
 117     e.freezeAccountAuthority = authority ∧
 118     (authority ∈ e.signers ∨
 119       (0 < e.threshold ∧ e.threshold ≤ e.multisigMembers.length ∧
 120        e.multisigMembers.Nodup ∧ ∀ key ∈ e.multisigMembers, key ∈ e.signers))
 121 
 122 /-- Decoded FreezeAccount/ThawAccount, with matching vault mint supplied by the
 123 semantic projection. Opcodes 10/11 are the legacy Token discriminants. -/
 124 def FreezeInstruction11 (token mint : solana_pubkey.Pubkey) (e : Step11) : Prop :=
 125   e.program = token ∧ e.mint = mint ∧
 126   ((e.opcode = 10#u8 ∧ stateByte11 e.before = some (1#u8) ∧
 127       stateByte11 e.after = some (2#u8)) ∨
 128    (e.opcode = 11#u8 ∧ stateByte11 e.before = some (2#u8) ∧
 129       stateByte11 e.after = some (1#u8))) ∧ FreezeAuthorization11 e
 130 
 131 
 132 set_option pp.fullNames true
 133 set_option pp.piBinderNames true
 134 #check @packed_custody11
 135 #print axioms packed_custody11
 136 #check @packed_state11
 137 #print axioms packed_state11
 138 #check @packed_effect_custody11
 139 #print axioms packed_effect_custody11
 140 
 141 end AspisRefine.Pool.VaultConfig.Split11
 142 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
36d73ae8ed1f4ffbd1edeb9092a5d805a213796fb629459dc3737f94e6169bc4  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultCustodyBytes11.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultCustodyBytes11.lean:49:52: warning: This simp argument is unused:
  List.take_append

Hint: Omit it from the simp argument list.
  [apply] simp [custodyConfigurationBytes, bytes, packed11, List.drop_append, headLength, amountLength, delegateLength]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.Pool.VaultConfig.Split11.packed_custody11 : ∀ (account : AspisX2.account_write.AccountCopyV1)
  (head amount delegate tail : List Aeneas.Std.U8) (state : Aeneas.Std.U8) (headLength : head.length = 64)
  (amountLength : amount.length = 8) (delegateLength : delegate.length = 36)
  (bytes : ↑account.copied_data.deref = AspisRefine.Pool.VaultConfig.Split11.packed11 head amount delegate state tail),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes account =
    (account.copied_owner, head ++ delegate ++ tail)
'AspisRefine.Pool.VaultConfig.Split11.packed_custody11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.Pool.VaultConfig.Split11.packed_state11 : ∀ (account : AspisX2.account_write.AccountCopyV1)
  (head amount delegate tail : List Aeneas.Std.U8) (state : Aeneas.Std.U8) (headLength : head.length = 64)
  (amountLength : amount.length = 8) (delegateLength : delegate.length = 36)
  (bytes : ↑account.copied_data.deref = AspisRefine.Pool.VaultConfig.Split11.packed11 head amount delegate state tail),
  AspisRefine.Pool.VaultConfig.Split11.stateByte11 account = Option.some state
'AspisRefine.Pool.VaultConfig.Split11.packed_state11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
AspisRefine.Pool.VaultConfig.Split11.packed_effect_custody11 : ∀ (before after : AspisX2.account_write.AccountCopyV1)
  (effect : AspisRefine.Pool.VaultConfig.Split11.PackedEffect11 before after),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes after =
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes before
'AspisRefine.Pool.VaultConfig.Split11.packed_effect_custody11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]

```

## docs/research/future-version/lean/refine/AspisVaultCustodyProjections11.lean

```lean
   1 import AspisVaultCustodyBytes11
   2 
   3 noncomputable section
   4 namespace AspisX2
   5 open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
   6 /-- SPL-LEGACY-EXEC21 projection on an existing canonical, non-native, clean
   7 vault (possibly frozen): Token either packs only amount/state, with state
   8 changes restricted to freeze/thaw, or validates the vault owner signer for an
   9 authority/delegate/close/reinitialization effect. The base is deployment checked
  10 by round 1; the input's custody equality retains that domain through induction.
  11 This is a contract on decoded occurrences, NOT a proof of deployed execution. -/
  12 def _root_.AspisContracts.SPL_LEGACY_EXEC21.custodySplit11
  13     (token mint pda : solana_pubkey.Pubkey)
  14     (initial : account_write.AccountCopyV1) (events : List Step11) : Prop :=
  15   Initial11 token mint pda initial →
  16   ∀ e ∈ events, e.program = token → e.ordinaryVaultAuthority = true → Live11 e.before →
  17     custodyConfigurationBytes e.before = custodyConfigurationBytes initial →
  18     (PackedEffect11 e.before e.after ∧
  19       (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) ∨
  20     pda ∈ e.signers
  21 
  22 
  23 /-- RUNTIME-CUSTODY21 projection. Foreign programs cannot change a live
  24 Token-owned vault's owner/data. A canonical off-curve Pool PDA signer at a
  25 callee has a Pool ancestor; inherited/forwarded privilege is INCLUDED.
  26 No exclusion from the top-level program alone is asserted. -/
  27 def _root_.AspisContracts.RUNTIME_CUSTODY21.custodySplit11
  28     (token pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  29   Canonical11 pool pda →
  30   (∀ e ∈ events, e.before.copied_owner = token → e.program ≠ token →
  31     e.after.copied_owner = e.before.copied_owner ∧
  32     e.after.copied_data.deref.val = e.before.copied_data.deref.val) ∧
  33   (∀ e ∈ events, pda ∈ e.signers → pool ∈ e.ancestors)
  34 
  35 
  36 
  37 end AspisX2
  38 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
ae803b7bb6ea9c839010225194e640efe9ef756b4494e4492a30832c7c2033d1  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultCustodyProjections11.lean

```

## docs/research/future-version/lean/refine/AspisVaultCustodySplit11.lean

```lean
   1 import AspisVaultCustodyProjections11
   2 
   3 noncomputable section
   4 namespace AspisRefine.Pool.VaultConfig.Split11
   5 open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
   6 /-- A per-occurrence consequence, with the EXACT ancestry premise visible.
   7 The ancestry exclusion is an intermediate case, not a claim about all non-Pool
   8 roots. It is retained in the conclusion's implication to expose the open case. -/
   9 theorem occurrence_split11 (token mint pool pda : solana_pubkey.Pubkey)
  10     (initial : account_write.AccountCopyV1) (events : List Step11)
  11     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  12     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  13     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  14     (e : Step11) (member : e ∈ events)
  15     (ordinary : e.ordinaryVaultAuthority = true) (live : Live11 e.before)
  16     (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
  17     pool ∉ e.ancestors →
  18     custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
  19     (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e) := by
  20   intro absent
  21   have beforeOwner : e.before.copied_owner = token :=
  22     (congrArg Prod.fst entry).trans initialization.1
  23   by_cases isToken : e.program = token
  24   · rcases spl initialization e member isToken ordinary live entry with packed | signed
  25     · exact ⟨packed_effect_custody11 _ _ packed.1,packed.2⟩
  26     · exact False.elim (absent ((runtime canonical).2 e member signed))
  27   · obtain ⟨sameOwner,sameData⟩ := (runtime canonical).1 e member beforeOwner isToken
  28     exact ⟨Prod.ext sameOwner (by simp only [custodyConfigurationBytes,sameData]),
  29       Or.inl (by simp only [stateByte11,sameData])⟩
  30 
  31 /-- FREEZE / None case at the occurrence, independent of byte preservation.
  32 The authority is the mint's authority AT EXECUTION, not a stale observation. -/
  33 theorem freeze_none11 (token mint : solana_pubkey.Pubkey) (e : Step11)
  34     (none : e.freezeAuthority = none) : ¬ FreezeInstruction11 token mint e := by
  35   rintro ⟨_,_,_,authority,present,_,_⟩
  36   rw [none] at present
  37   cases present
  38 
  39 /-- Complete explicit split for one occurrence; this does not erase the open
  40 Pool-ancestor branch. There is no hypothesis assuming the requested equality. -/
  41 theorem occurrence_or_pool_ancestor11 (token mint pool pda : solana_pubkey.Pubkey)
  42     (initial : account_write.AccountCopyV1) (events : List Step11)
  43     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  44     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  45     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  46     (e : Step11) (member : e ∈ events)
  47     (ordinary : e.ordinaryVaultAuthority = true) (live : Live11 e.before)
  48     (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
  49     pool ∈ e.ancestors ∨
  50       (custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
  51        (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) := by
  52   classical
  53   by_cases h : pool ∈ e.ancestors
  54   · exact Or.inl h
  55   · exact Or.inr (occurrence_split11 token mint pool pda initial events spl runtime initialization canonical e member ordinary live entry h)
  56 
  57 /-- Physical-copy threading for the selected vault. Effects and signatures
  58 remain in the observation list, including nested calls; trace linkage is open. -/
  59 def Thread11 : List Step11 → account_write.AccountCopyV1 → account_write.AccountCopyV1 → Prop
  60   | [], before, after => before = after
  61   | e :: es, before, after => e.before = before ∧ Thread11 es e.after after
  62 
  63 /-- The strongest ancestry-free conclusion currently justified by the two
  64 projections. The Pool-ancestor exclusion is explicit in the implication; a
  65 non-Pool TOP-LEVEL program alone does not discharge it. No Pool handler
  66 configuration equality is used or claimed. -/
  67 theorem thread_custody11 (token mint pool pda : solana_pubkey.Pubkey)
  68     (initial : account_write.AccountCopyV1) (events : List Step11)
  69     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  70     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  71     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  72     (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
  73     (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
  74     (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
  75     (live : Live11 before) :
  76     (∀ e ∈ events, pool ∉ e.ancestors) →
  77       custodyConfigurationBytes after = custodyConfigurationBytes initial := by
  78   intro absent
  79   induction events generalizing before after with
  80   | nil =>
  81     change before = after at thread
  82     rw [← thread]
  83     exact entry
  84   | cons e es ih =>
  85     obtain ⟨first,tail⟩ := thread
  86     have split := occurrence_split11 token mint pool pda initial (e :: es)
  87       spl runtime initialization canonical e (List.mem_cons_self) (ordinary e List.mem_cons_self) (first ▸ live)
  88       (first ▸ entry) (absent e List.mem_cons_self)
  89     have nextLive : Live11 e.after := by
  90       rcases split.2 with same | freeze
  91       · unfold Live11
  92         rw [same,first]
  93         exact live
  94       · rcases freeze.2.2.1 with frozen | thawed
  95         · exact Or.inr frozen.2.2
  96         · exact Or.inl thawed.2.2
  97     apply ih
  98     · intro init x mem isToken regular alive same
  99       exact spl init x (List.mem_cons_of_mem _ mem) isToken regular alive same
 100     · intro can
 101       constructor
 102       · intro x mem
 103         exact (runtime can).1 x (List.mem_cons_of_mem _ mem)
 104       · intro x mem
 105         exact (runtime can).2 x (List.mem_cons_of_mem _ mem)
 106     · intro x mem
 107       exact ordinary x (List.mem_cons_of_mem _ mem)
 108     · exact tail
 109     · exact split.1.trans (first ▸ entry)
 110     · exact nextLive
 111     · intro x mem
 112       exact absent x (List.mem_cons_of_mem _ mem)
 113 
 114 /-- Per-occurrence FREEZE with None, conditional only on the visible ancestry
 115 case. Does not claim a deployment observation or persistence of a mint reading. -/
 116 theorem occurrence_none11 (token mint pool pda : solana_pubkey.Pubkey)
 117     (initial : account_write.AccountCopyV1) (events : List Step11)
 118     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
 119     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
 120     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 121     (e : Step11) (member : e ∈ events)
 122     (ordinary : e.ordinaryVaultAuthority = true) (live : Live11 e.before)
 123     (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial)
 124     (none : e.freezeAuthority = none) :
 125     pool ∉ e.ancestors → stateByte11 e.after = stateByte11 e.before := by
 126   intro absent
 127   rcases (occurrence_split11 token mint pool pda initial events spl runtime
 128     initialization canonical e member ordinary live entry absent).2 with same | freeze
 129   · exact same
 130   · exact False.elim (freeze_none11 token mint e none freeze)
 131 
 132 /-- Top-level program inequality does not imply the ancestry premise. This is
 133 an interface witness, not a custody counterexample or validator execution. -/
 134 theorem root_inequality_not_ancestry11 (root pool : solana_pubkey.Pubkey)
 135     (_different : root ≠ pool) :
 136     ∃ ancestors : List solana_pubkey.Pubkey,
 137       ancestors.head? = some root ∧ pool ∈ ancestors := by
 138   exact ⟨[root,pool],rfl,List.mem_cons_of_mem _ List.mem_cons_self⟩
 139 
 140 /-- The round-10 symbolic counterexample still changes the OLD projection;
 141 it preserves the NEW custody projection. This is an explicit split, not an
 142 alteration of the model, initial domain, old theorem, or counterexample. -/
 143 theorem freeze_preserves_custody11 (before after : account_write.AccountCopyV1)
 144     (head amount delegate tail : List U8)
 145     (hl : head.length = 64) (al : amount.length = 8) (dl : delegate.length = 36)
 146     (owner : after.copied_owner = before.copied_owner)
 147     (b : before.copied_data.deref.val = packed11 head amount delegate (1#u8) tail)
 148     (a : after.copied_data.deref.val = packed11 head amount delegate (2#u8) tail) :
 149     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
 150     configurationBytes after ≠ configurationBytes before := by
 151   constructor
 152   · rw [packed_custody11 after head amount delegate tail (2#u8) hl al dl a,
 153       packed_custody11 before head amount delegate tail (1#u8) hl al dl b,owner]
 154   · intro equal
 155     have length : (head ++ amount ++ delegate).length = 108 := by
 156       simp only [List.length_append,hl,al,dl]
 157     have bb : before.copied_data.deref.val = freezeData10 (head ++ amount ++ delegate) tail (1#u8) := by
 158       simpa only [packed11,freezeData10,List.append_assoc] using b
 159     have aa : after.copied_data.deref.val = freezeData10 (head ++ amount ++ delegate) tail (2#u8) := by
 160       simpa only [packed11,freezeData10,List.append_assoc] using a
 161     have observed := congrArg (fun c => (c.2.drop 100).head?) equal
 162     rw [state_visible10 after _ tail (2#u8) length aa,
 163       state_visible10 before _ tail (1#u8) length bb] at observed
 164     have scalar := congrArg (fun x : U8 => x.val) (Option.some.inj observed)
 165     contradiction
 166 
 167 set_option pp.fullNames true
 168 set_option pp.piBinderNames true
 169 #check @thread_custody11
 170 #print axioms thread_custody11
 171 #check @occurrence_none11
 172 #print axioms occurrence_none11
 173 #check @root_inequality_not_ancestry11
 174 #print axioms root_inequality_not_ancestry11
 175 #check @occurrence_split11
 176 #check @freeze_none11
 177 #check @occurrence_or_pool_ancestor11
 178 #check @freeze_preserves_custody11
 179 #print axioms occurrence_split11
 180 #print axioms freeze_none11
 181 #print axioms occurrence_or_pool_ancestor11
 182 #print axioms freeze_preserves_custody11
 183 end AspisRefine.Pool.VaultConfig.Split11
 184 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
0931d5d9a5dc716ce9b10b21729137de0214a3911b55b1acb473d639ff0a4729  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultCustodySplit11.lean
AspisRefine.Pool.VaultConfig.Split11.thread_custody11 : ∀ (token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
  (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = Bool.true) (before after : AspisX2.account_write.AccountCopyV1)
  (thread : AspisRefine.Pool.VaultConfig.Split11.Thread11 events before after)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 before),
  (∀ e ∈ events, pool ∉ e.ancestors) →
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes after =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial
'AspisRefine.Pool.VaultConfig.Split11.thread_custody11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
AspisRefine.Pool.VaultConfig.Split11.occurrence_none11 : ∀ (token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
  (e : AspisRefine.Pool.VaultConfig.Split11.Step11) (member : e ∈ events)
  (ordinary : e.ordinaryVaultAuthority = Bool.true) (live : AspisRefine.Pool.VaultConfig.Split11.Live11 e.before)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (none : e.freezeAuthority = Option.none),
  pool ∉ e.ancestors →
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.after = AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.before
'AspisRefine.Pool.VaultConfig.Split11.occurrence_none11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
AspisRefine.Pool.VaultConfig.Split11.root_inequality_not_ancestry11 : ∀ (root pool : solana_pubkey.Pubkey)
  (_different : root ≠ pool), ∃ ancestors, ancestors.head? = Option.some root ∧ pool ∈ ancestors
'AspisRefine.Pool.VaultConfig.Split11.root_inequality_not_ancestry11' depends on axioms: [solana_pubkey.Pubkey]
AspisRefine.Pool.VaultConfig.Split11.occurrence_split11 : ∀ (token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
  (e : AspisRefine.Pool.VaultConfig.Split11.Step11) (member : e ∈ events)
  (ordinary : e.ordinaryVaultAuthority = Bool.true) (live : AspisRefine.Pool.VaultConfig.Split11.Live11 e.before)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial),
  pool ∉ e.ancestors →
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.after =
        AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before ∧
      (AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.after =
          AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.before ∨
        AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e)
AspisRefine.Pool.VaultConfig.Split11.freeze_none11 : ∀ (token mint : solana_pubkey.Pubkey)
  (e : AspisRefine.Pool.VaultConfig.Split11.Step11) (none : e.freezeAuthority = Option.none),
  ¬AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e
AspisRefine.Pool.VaultConfig.Split11.occurrence_or_pool_ancestor11 : ∀ (token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
  (e : AspisRefine.Pool.VaultConfig.Split11.Step11) (member : e ∈ events)
  (ordinary : e.ordinaryVaultAuthority = Bool.true) (live : AspisRefine.Pool.VaultConfig.Split11.Live11 e.before)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial),
  pool ∈ e.ancestors ∨
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.after =
        AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before ∧
      (AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.after =
          AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.before ∨
        AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e)
AspisRefine.Pool.VaultConfig.Split11.freeze_preserves_custody11 : ∀ (before after : AspisX2.account_write.AccountCopyV1)
  (head amount delegate tail : List Aeneas.Std.U8) (hl : head.length = 64) (al : amount.length = 8)
  (dl : delegate.length = 36) (owner : after.copied_owner = before.copied_owner)
  (b : ↑before.copied_data.deref = AspisRefine.Pool.VaultConfig.Split11.packed11 head amount delegate 1#u8 tail)
  (a : ↑after.copied_data.deref = AspisRefine.Pool.VaultConfig.Split11.packed11 head amount delegate 2#u8 tail),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes after =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes before ∧
    AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes after ≠
      AspisRefine.Pool.VaultConfig.Primitive3.configurationBytes before
'AspisRefine.Pool.VaultConfig.Split11.occurrence_split11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
'AspisRefine.Pool.VaultConfig.Split11.freeze_none11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.Split11.occurrence_or_pool_ancestor11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref]
'AspisRefine.Pool.VaultConfig.Split11.freeze_preserves_custody11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]

```

## docs/research/future-version/lean/refine/contracts/SPL_LEGACY_EXEC21_custodySplit11.lean

```lean
   1 import AspisVaultCustodyProjections11
   2 
   3 -- Keyed facade: definition is in the top-level module to avoid X21 contracts-directory shadowing.
   4 #check AspisContracts.SPL_LEGACY_EXEC21.custodySplit11
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
af4151047372514ef4cb439a349c9da2bc878c59b058304be9840b647e378518  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/SPL_LEGACY_EXEC21_custodySplit11.lean
AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 (token mint pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11) : Prop

```

## docs/research/future-version/lean/refine/contracts/RUNTIME_CUSTODY21_custodySplit11.lean

```lean
   1 import AspisVaultCustodyProjections11
   2 
   3 -- Keyed facade: definition is in the top-level module to avoid X21 contracts-directory shadowing.
   4 #check AspisContracts.RUNTIME_CUSTODY21.custodySplit11
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
77dfebd4c80ca49b2e4a541c02ca6b497362a93bbbd79ca5fa269bc566a78a17  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RUNTIME_CUSTODY21_custodySplit11.lean
AspisContracts.RUNTIME_CUSTODY21.custodySplit11 (token pool pda : solana_pubkey.Pubkey)
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11) : Prop

```

## docs/research/future-version/lean/refine/AspisVaultNestedGate11.lean

```lean
   1 import AspisStateDispatcherLogs5
   2 
   3 /-! Source fact closing the nested-Pool possibility: the pinned dispatcher
   4 rejects a non-transaction-level invocation before any logged CPI or WRITE.
   5 Return-data clearing is retained; no assertion of physical whole-copy rollback.
   6 Stack-height observations must use RuntimeStackHeight (deployed syscall), not
   7 the translator's host-test fallback. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultConfig.Gate11
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.State.Log5
  11 open AspisRefine.Pool.Combined30
  12 
  13 theorem nested_no_calls11
  14     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  15     (data : Slice U8) (height top : Usize)
  16     (stack : processor.runtime_stack_height_v1 = .ok height)
  17     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  18     (nested : height ≠ top)
  19     (answer : core.result.Result Unit solana_program_error.ProgramError)
  20     (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
  21     (computed : processTrace5 program accounts data [] = .ok (answer,log)) : log = [] := by
  22   have neq : (height != top) = true := by simpa only [bne_iff_ne] using nested
  23   unfold processTrace5 processor.require_transaction_level_invocation_v1 at computed
  24   simp only [StateT.instMonad,Bind.bind,StateT.bind,StateT.pure,
  25     MonadLift.monadLift,liftM,MonadLiftT.monadLift,plain,
  26     stack,constant,Aeneas.Std.bind_ok,Aeneas.Std.lift,
  27     Aeneas.Std.uncurry,neq,↓reduceIte] at computed
  28   trace_steps computed
  29   all_goals
  30     have equal := Result.ok_injective computed
  31     cases equal
  32     rfl
  33 
  34 set_option pp.fullNames true
  35 set_option pp.piBinderNames true
  36 #check @nested_no_calls11
  37 #print axioms nested_no_calls11
  38 end AspisRefine.Pool.VaultConfig.Gate11
  39 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
8ba36db9dc700861b0516a3d5ca73881a229ffc67b80eb275ccbf76cfcb7f502  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultNestedGate11.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultNestedGate11.lean:24:13: warning: This simp argument is unused:
  StateT.instMonad

Hint: Omit it from the simp argument list.
  [apply] simp only [Bind.bind, StateT.bind, StateT.pure, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain,
    stack, constant, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.uncurry, neq, ↓reduceIte] at computed

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultNestedGate11.lean:24:52: warning: This simp argument is unused:
  StateT.pure

Hint: Omit it from the simp argument list.
  [apply] simp only [StateT.instMonad, Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain,
    stack, constant, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.uncurry, neq, ↓reduceIte] at computed

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultNestedGate11.lean:27:4: warning: This simp argument is unused:
  Aeneas.Std.uncurry

Hint: Omit it from the simp argument list.
  [apply] simp only [StateT.instMonad, Bind.bind, StateT.bind, StateT.pure, MonadLift.monadLift, liftM,
    MonadLiftT.monadLift, plain, stack, constant, Aeneas.Std.bind_ok, Aeneas.Std.lift, neq, ↓reduceIte] at computed

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
AspisRefine.Pool.VaultConfig.Gate11.nested_no_calls11 : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (height top : Aeneas.Std.Usize) (stack : AspisX2.processor.runtime_stack_height_v1 = Aeneas.Std.Result.ok height)
  (constant : AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = Aeneas.Std.Result.ok top)
  (nested : height ≠ top) (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (log : List (AspisRefine.Pool.Combined30.Entry AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (computed : AspisRefine.State.Log5.processTrace5 program accounts data [] = Aeneas.Std.Result.ok (answer, log)),
  log = []
'AspisRefine.Pool.VaultConfig.Gate11.nested_no_calls11' depends on axioms: [propext,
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

```

## docs/research/future-version/lean/refine/AspisVaultOriginProjection11.lean

```lean
   1 import AspisVaultCustodyBytes11
   2 import AspisStateDispatcherLogs5
   3 
   4 /-! The origin/trace PROJECTION of the adopted RUNTIME-CUSTODY21, applied to
   5 the pinned Pool processor, and the RuntimeStackHeight boundary row. No custody
   6 or state preservation conclusion occurs in these contracts. The instrumentation
   7 is the existing processTrace5_simulation; its log includes every Pool primitive
   8 CPI/WRITE. A PDA signer requires an actual Pool invoke_signed entry, so its
   9 origin log is nonempty. This projection forgets which signed entry it was.
  10 A non-Pool top-level root makes every such ancestor Pool invocation nested.
  11 It does NOT assert that a non-Pool root excludes attempted Pool invocations.
  12 
  13 RuntimeStackHeight trust-map row 66: runtime wrapper, stack-height wrapper.
  14 Pinned processor.rs:1243-1264 explicitly binds the deployed target to the
  15 get_stack_height syscall; the host fallback is NOT the deployed semantics.
  16 SdkConstant row 30 supplies TRANSACTION_LEVEL_STACK_HEIGHT. This contract
  17 needs only equality/inequality, not the numerical top-level height or word width.
  18 Occurrence/source identity and deployed runtime feature linkage remain release
  19 inputs of the existing complete/faithful trace row; no new source-preservation
  20 assumption is substituted for the gate theorem.
  21 -/
  22 noncomputable section
  23 namespace AspisX2
  24 open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
  25 open AspisRefine.State.Log5 AspisRefine.Pool.Combined30
  26 
  27 /-- Runtime observations at a nested Pool origin. All fields are data. -/
  28 structure PoolOrigin11 where
  29   accounts : Slice solana_account_info.AccountInfo
  30   data : Slice U8
  31   height : Usize
  32   top : Usize
  33   answer : core.result.Result Unit solana_program_error.ProgramError
  34   log : List (Entry processor.SolanaPoolCpiRuntimeV1)
  35 
  36 /-- Exact needed projection of RuntimeStackHeight + SdkConstant, at a nested
  37 occurrence. The source equation is supplied separately by the trace row. -/
  38 def _root_.AspisContracts.RuntimeStackHeight.nested11 (o : PoolOrigin11) : Prop :=
  39   processor.runtime_stack_height_v1 = .ok o.height ∧
  40   solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok o.top ∧ o.height ≠ o.top
  41 
  42 /-- An actual PDA signer below a non-Pool root has an originating nested Pool
  43 source invocation with a nonempty computed primitive log. This is occurrence
  44 identity/faithful trace plus signer-origin, not an endpoint constraint. It can
  45 be contradicted by source rejection; it does not assume rejection. -/
  46 def _root_.AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11
  47     (root pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  48   Canonical11 pool pda → root ≠ pool →
  49   ∀ e ∈ events, pda ∈ e.signers → ∃ origin : PoolOrigin11,
  50     AspisContracts.RuntimeStackHeight.nested11 origin ∧
  51     processTrace5 pool origin.accounts origin.data [] = .ok (origin.answer,origin.log) ∧
  52     origin.log ≠ []
  53 
  54 end AspisX2
  55 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
e581e78ddb668e4f10ffea955d4553bec881d2c6b259136c21bfb2f2923eb4fc  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultOriginProjection11.lean

```

## docs/research/future-version/lean/refine/AspisVaultNonPool11.lean

```lean
   1 import AspisVaultCustodySplit11
   2 import AspisVaultNestedGate11
   3 import AspisVaultOriginProjection11
   4 
   5 /-! Round 11 root-level closure of the custody/FREEZE split. Nested Pool calls
   6 are included: the actual source gate rejects before any CPI/WRITE, so none can
   7 originate PDA signer privilege. No AS8I/C/D endpoint equality is needed. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultConfig.NonPool11
  10 open Aeneas Aeneas.Std AspisX2 Primitive3 Split11 Gate11
  11 
  12 theorem nonPool_signer_absent11 (root pool pda : solana_pubkey.Pubkey)
  13     (events : List Step11)
  14     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  15     (canonical : Canonical11 pool pda) (nonPool : root ≠ pool) :
  16     ∀ e ∈ events, pda ∉ e.signers := by
  17   intro e member signed
  18   obtain ⟨origin,⟨stack,constant,nested⟩,computed,nonempty⟩ :=
  19     origins canonical nonPool e member signed
  20   exact nonempty (nested_no_calls11 pool origin.accounts origin.data origin.height origin.top
  21     stack constant nested origin.answer origin.log computed)
  22 
  23 theorem nonPool_occurrence_split11 (root token mint pool pda : solana_pubkey.Pubkey)
  24     (initial : account_write.AccountCopyV1) (events : List Step11)
  25     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  26     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  27     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  28     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  29     (nonPool : root ≠ pool) (e : Step11) (member : e ∈ events)
  30     (ordinary : e.ordinaryVaultAuthority = true) (live : Live11 e.before)
  31     (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
  32     custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
  33     (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e) := by
  34   by_cases isToken : e.program = token
  35   · rcases spl initialization e member isToken ordinary live entry with packed | signed
  36     · exact ⟨packed_effect_custody11 _ _ packed.1,packed.2⟩
  37     · exact False.elim (nonPool_signer_absent11 root pool pda events origins canonical nonPool e member signed)
  38   · have beforeOwner : e.before.copied_owner = token :=
  39       (congrArg Prod.fst entry).trans initialization.1
  40     obtain ⟨sameOwner,sameData⟩ := (runtime canonical).1 e member beforeOwner isToken
  41     exact ⟨Prod.ext sameOwner (by simp only [custodyConfigurationBytes,sameData]),
  42       Or.inl (by simp only [stateByte11,sameData])⟩
  43 
  44 /-- Both conclusions for a complete threaded non-Pool root, INCLUDING nested
  45 Pool attempts and arbitrary same-vault other-program effects. FREEZE identifies
  46 an actual observation in this root whenever the endpoint state byte differs. -/
  47 theorem nonPool_root_split11 (root token mint pool pda : solana_pubkey.Pubkey)
  48     (initial : account_write.AccountCopyV1) (events : List Step11)
  49     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  50     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  51     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  52     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  53     (nonPool : root ≠ pool) (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
  54     (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
  55     (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
  56     (live : Live11 before) :
  57     custodyConfigurationBytes after = custodyConfigurationBytes initial ∧
  58     Live11 after ∧
  59     (stateByte11 after = stateByte11 before ∨ ∃ e ∈ events, FreezeInstruction11 token mint e) := by
  60   induction events generalizing before after with
  61   | nil =>
  62     change before = after at thread
  63     cases thread
  64     exact ⟨entry,live,Or.inl rfl⟩
  65   | cons e es ih =>
  66     obtain ⟨first,tail⟩ := thread
  67     have split := nonPool_occurrence_split11 root token mint pool pda initial (e :: es)
  68       spl runtime origins initialization canonical nonPool e List.mem_cons_self
  69       (ordinary e List.mem_cons_self) (first ▸ live) (first ▸ entry)
  70     have nextLive : Live11 e.after := by
  71       rcases split.2 with same | freeze
  72       · unfold Live11
  73         rw [same,first]
  74         exact live
  75       · rcases freeze.2.2.1 with frozen | thawed
  76         · exact Or.inr frozen.2.2
  77         · exact Or.inl thawed.2.2
  78     have rest := ih
  79       (fun init x mem isToken regular alive same =>
  80         spl init x (List.mem_cons_of_mem _ mem) isToken regular alive same)
  81       (fun can => ⟨
  82         fun x mem => (runtime can).1 x (List.mem_cons_of_mem _ mem),
  83         fun x mem => (runtime can).2 x (List.mem_cons_of_mem _ mem)⟩)
  84       (fun can different x mem => origins can different x (List.mem_cons_of_mem _ mem))
  85       (fun x mem => ordinary x (List.mem_cons_of_mem _ mem))
  86       e.after after tail (split.1.trans (first ▸ entry)) nextLive
  87     refine ⟨rest.1,rest.2.1,?_⟩
  88     rcases rest.2.2 with same | ⟨later,member,freeze⟩
  89     · rcases split.2 with unchanged | freeze
  90       · exact Or.inl (same.trans (unchanged.trans (congrArg stateByte11 first)))
  91       · exact Or.inr ⟨e,List.mem_cons_self,freeze⟩
  92     · exact Or.inr ⟨later,List.mem_cons_of_mem _ member,freeze⟩
  93 
  94 /-- No freeze authority at every relevant occurrence: state is unchanged.
  95 The deployment observation is separate; None is NOT silently assumed. -/
  96 theorem nonPool_root_none11 (root token mint pool pda : solana_pubkey.Pubkey)
  97     (initial : account_write.AccountCopyV1) (events : List Step11)
  98     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  99     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
 100     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
 101     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 102     (nonPool : root ≠ pool) (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
 103     (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
 104     (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
 105     (live : Live11 before) (none : ∀ e ∈ events, e.freezeAuthority = none) :
 106     custodyConfigurationBytes after = custodyConfigurationBytes initial ∧
 107     stateByte11 after = stateByte11 before := by
 108   have split := nonPool_root_split11 root token mint pool pda initial events spl runtime origins
 109     initialization canonical nonPool ordinary before after thread entry live
 110   refine ⟨split.1,?_⟩
 111   rcases split.2.2 with same | ⟨e,member,freeze⟩
 112   · exact same
 113   · exact False.elim (freeze_none11 token mint e (none e member) freeze)
 114 
 115 set_option pp.fullNames true
 116 set_option pp.piBinderNames true
 117 #check @nonPool_signer_absent11
 118 #check @nonPool_occurrence_split11
 119 #check @nonPool_root_split11
 120 #check @nonPool_root_none11
 121 #print axioms nonPool_signer_absent11
 122 #print axioms nonPool_occurrence_split11
 123 #print axioms nonPool_root_split11
 124 #print axioms nonPool_root_none11
 125 end AspisRefine.Pool.VaultConfig.NonPool11
 126 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
534eff08c6fa1fa8e50c80f2031ab26d93c5cd0ba20f9ab91f80040b2d9e5d7e  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultNonPool11.lean
AspisRefine.Pool.VaultConfig.NonPool11.nonPool_signer_absent11 : ∀ (root pool pda : solana_pubkey.Pubkey)
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (nonPool : root ≠ pool),
  ∀ e ∈ events, pda ∉ e.signers
AspisRefine.Pool.VaultConfig.NonPool11.nonPool_occurrence_split11 : ∀ (root token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (nonPool : root ≠ pool)
  (e : AspisRefine.Pool.VaultConfig.Split11.Step11) (member : e ∈ events)
  (ordinary : e.ordinaryVaultAuthority = Bool.true) (live : AspisRefine.Pool.VaultConfig.Split11.Live11 e.before)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.after =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes e.before ∧
    (AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.after =
        AspisRefine.Pool.VaultConfig.Split11.stateByte11 e.before ∨
      AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e)
AspisRefine.Pool.VaultConfig.NonPool11.nonPool_root_split11 : ∀ (root token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (nonPool : root ≠ pool)
  (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = Bool.true) (before after : AspisX2.account_write.AccountCopyV1)
  (thread : AspisRefine.Pool.VaultConfig.Split11.Thread11 events before after)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 before),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes after =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.Live11 after ∧
      (AspisRefine.Pool.VaultConfig.Split11.stateByte11 after =
          AspisRefine.Pool.VaultConfig.Split11.stateByte11 before ∨
        ∃ e ∈ events, AspisRefine.Pool.VaultConfig.Split11.FreezeInstruction11 token mint e)
AspisRefine.Pool.VaultConfig.NonPool11.nonPool_root_none11 : ∀ (root token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (nonPool : root ≠ pool)
  (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = Bool.true) (before after : AspisX2.account_write.AccountCopyV1)
  (thread : AspisRefine.Pool.VaultConfig.Split11.Thread11 events before after)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 before) (none : ∀ e ∈ events, e.freezeAuthority = Option.none),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes after =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 after = AspisRefine.Pool.VaultConfig.Split11.stateByte11 before
'AspisRefine.Pool.VaultConfig.NonPool11.nonPool_signer_absent11' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.NonPool11.nonPool_occurrence_split11' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.NonPool11.nonPool_root_split11' depends on axioms: [propext,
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
'AspisRefine.Pool.VaultConfig.NonPool11.nonPool_root_none11' depends on axioms: [propext,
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

```

## docs/research/future-version/lean/refine/AspisVaultFreezeAuthority11.lean

```lean
   1 import AspisVaultNonPool11
   2 
   3 /-! Persistence of None for an existing initialized legacy mint. This is a
   4 second projection of SPL-LEGACY-EXEC21: SetAuthority(FreezeAccount) may replace
   5 Some with another authority or None, but None returns MintCannotFreeze and
   6 cannot be re-enabled. Other instructions do not install a freeze authority.
   7 This does not assume a deployment observation; the caller supplies its actual
   8 mint observation and threaded mint history, from the complete faithful trace.
   9 Reference processor.rs process_set_authority, AuthorityType::FreezeAccount.
  10 -/
  11 noncomputable section
  12 namespace AspisX2
  13 open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
  14 
  15 /-- Actual post-mint authority interpretation on the SAME occurrences. -/
  16 def _root_.AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11
  17     (events : List Step11) (mintAfter : Step11 → Option solana_pubkey.Pubkey) : Prop :=
  18   ∀ e ∈ events, e.freezeAuthority = none → mintAfter e = none
  19 
  20 end AspisX2
  21 namespace AspisRefine.Pool.VaultConfig.NonPool11
  22 open Aeneas Aeneas.Std AspisX2 Primitive3 Split11
  23 
  24 /-- Thread the matching mint's observed authority, separately from vault bytes.
  25 This is observation identity, not an assumption of authority persistence. -/
  26 def MintHistory11 (mintAfter : Step11 → Option solana_pubkey.Pubkey) :
  27     List Step11 → Option solana_pubkey.Pubkey → Prop
  28   | [], _ => True
  29   | e :: es, authority => e.freezeAuthority = authority ∧ MintHistory11 mintAfter es (mintAfter e)
  30 
  31 theorem mint_none_persists11 (events : List Step11)
  32     (mintAfter : Step11 → Option solana_pubkey.Pubkey)
  33     (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 events mintAfter)
  34     (history : MintHistory11 mintAfter events none) :
  35     ∀ e ∈ events, e.freezeAuthority = none := by
  36   induction events with
  37   | nil => simp
  38   | cons e es ih =>
  39     obtain ⟨first,tail⟩ := history
  40     have post := splMint e List.mem_cons_self first
  41     rw [post] at tail
  42     have rest := ih (fun x mem => splMint x (List.mem_cons_of_mem _ mem)) tail
  43     intro x member
  44     rcases List.mem_cons.mp member with same | later
  45     · simpa only [same] using first
  46     · exact rest x later
  47 
  48 /-- Initial None suffices; no 'None at every step' assumption is added.
  49 The deployment observation and matching mint history are supplied, not claimed
  50 measured here. Custody and FREEZE remain separate endpoint conclusions. -/
  51 theorem nonPool_root_initial_none11 (root token mint pool pda : solana_pubkey.Pubkey)
  52     (initial : account_write.AccountCopyV1) (events : List Step11)
  53     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  54     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  55     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  56     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  57     (nonPool : root ≠ pool) (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
  58     (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
  59     (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
  60     (live : Live11 before) (mintAfter : Step11 → Option solana_pubkey.Pubkey)
  61     (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 events mintAfter)
  62     (history : MintHistory11 mintAfter events none) :
  63     custodyConfigurationBytes after = custodyConfigurationBytes initial ∧
  64     stateByte11 after = stateByte11 before := by
  65   exact nonPool_root_none11 root token mint pool pda initial events spl runtime origins
  66     initialization canonical nonPool ordinary before after thread entry live
  67     (mint_none_persists11 events mintAfter splMint history)
  68 
  69 set_option pp.fullNames true
  70 set_option pp.piBinderNames true
  71 #check @mint_none_persists11
  72 #check @nonPool_root_initial_none11
  73 #print axioms mint_none_persists11
  74 #print axioms nonPool_root_initial_none11
  75 end AspisRefine.Pool.VaultConfig.NonPool11
  76 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
87629abdf9e7d1cc7432ad229fd8d628e29e521c8c30cd8f6d7a18b204c30341  /home/dombarker/project-offloads/future-version-20261111/p0/vault/AspisVaultFreezeAuthority11.lean
AspisRefine.Pool.VaultConfig.NonPool11.mint_none_persists11 : ∀
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (mintAfter : AspisRefine.Pool.VaultConfig.Split11.Step11 → Option solana_pubkey.Pubkey)
  (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 events mintAfter)
  (history : AspisRefine.Pool.VaultConfig.NonPool11.MintHistory11 mintAfter events Option.none),
  ∀ e ∈ events, e.freezeAuthority = Option.none
AspisRefine.Pool.VaultConfig.NonPool11.nonPool_root_initial_none11 : ∀ (root token mint pool pda : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
  (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
  (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda) (nonPool : root ≠ pool)
  (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = Bool.true) (before after : AspisX2.account_write.AccountCopyV1)
  (thread : AspisRefine.Pool.VaultConfig.Split11.Thread11 events before after)
  (entry :
    AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes before =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial)
  (live : AspisRefine.Pool.VaultConfig.Split11.Live11 before)
  (mintAfter : AspisRefine.Pool.VaultConfig.Split11.Step11 → Option solana_pubkey.Pubkey)
  (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 events mintAfter)
  (history : AspisRefine.Pool.VaultConfig.NonPool11.MintHistory11 mintAfter events Option.none),
  AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes after =
      AspisRefine.Pool.VaultConfig.Split11.custodyConfigurationBytes initial ∧
    AspisRefine.Pool.VaultConfig.Split11.stateByte11 after = AspisRefine.Pool.VaultConfig.Split11.stateByte11 before
'AspisRefine.Pool.VaultConfig.NonPool11.mint_none_persists11' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultConfig.NonPool11.nonPool_root_initial_none11' depends on axioms: [propext,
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

```

## docs/research/future-version/lean/refine/contracts/RUNTIME_CUSTODY21_nonPoolOrigins11.lean

```lean
   1 import AspisVaultOriginProjection11
   2 
   3 -- Keyed facade; top-level definition avoids earlier X21 contracts-directory shadowing.
   4 #check AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
0eec8674b27c25ae964ac02e03d0fdf2328ef75ced27416f9737bdba53c92110  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RUNTIME_CUSTODY21_nonPoolOrigins11.lean
AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 (root pool pda : solana_pubkey.Pubkey)
  (events : List AspisRefine.Pool.VaultConfig.Split11.Step11) : Prop

```

## docs/research/future-version/lean/refine/contracts/RuntimeStackHeight_nested11.lean

```lean
   1 import AspisVaultOriginProjection11
   2 
   3 -- Keyed facade; top-level definition avoids earlier X21 contracts-directory shadowing.
   4 #check AspisContracts.RuntimeStackHeight.nested11
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
463390ccd757ba01a25c2b2087d31d69212bf952259b3f19b266c26805932b1d  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/RuntimeStackHeight_nested11.lean
AspisContracts.RuntimeStackHeight.nested11 (o : AspisX2.PoolOrigin11) : Prop

```

## docs/research/future-version/lean/refine/contracts/SPL_LEGACY_EXEC21_freezeAuthorityNone11.lean

```lean
   1 import AspisVaultFreezeAuthority11
   2 
   3 -- Keyed facade; top-level definition avoids earlier X21 contracts-directory shadowing.
   4 #check AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11
```

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
8d6218cd176de88eeff1c80babbe47ea774f4925ff1e49d56d49fc06969b2d2e  /home/dombarker/project-offloads/future-version-20261111/p0/vault/contracts/SPL_LEGACY_EXEC21_freezeAuthorityNone11.lean
AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 (events : List AspisRefine.Pool.VaultConfig.Split11.Step11)
  (mintAfter : AspisRefine.Pool.VaultConfig.Split11.Step11 → Option solana_pubkey.Pubkey) : Prop

```
