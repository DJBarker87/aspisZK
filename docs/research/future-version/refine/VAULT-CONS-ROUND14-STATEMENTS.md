# Round 14 full declarations and audits

Status: target not yet established. These are a pending runtime row and local interface tests, not custody induction or exclusion.

## contracts/RuntimeCpiExact13.lean

SHA256 `ad80c58f5eb8df0ed31538aceeaa9062474d88fb3e0f7dfbf8b9aa4e388406bc`.

```text
   1 import AspisX2.Types
   2 
   3 /-! NAMED PENDING runtime row, NOT adopted.
   4 Agave c4b48df969a9e4f121e14a389bd7bec34c752507:
   5 program-runtime/src/cpi.rs:538-600 translates the Rust caller instruction.
   6 Verbatim fragments at 593, 598-599:
   7   accounts.push(account_meta.clone());
   8   data: data.to_vec(),
   9   program_id: ix.program_id,
  10 The C translation is at 676-742. The common invoke path at 796-808 passes
  11 that translated instruction to prepare_next_cpi_instruction; 839-842 executes
  12 it. invoke_context.rs:346-489 resolves the program/account indices and retains
  13 the instruction data. Rejection before child execution asserts no child.
  14 
  15 This row is about the Instruction requested at ONE actual invoke/invoke_signed
  16 boundary. Ordered metas include duplicates and both flags. It does not equate
  17 requested flags with effective AccountInfo privileges: invoke_context.rs:380-424
  18 unions privileges for duplicate keys; 440-453 checks inherited/origin privileges.
  19 The source-call/actual-boundary occurrence linkage is an instance obligation.
  20 No successful source execution, completeness, source-log identity, seeds,
  21 account-info equality, custody, safe-child or exclusion assertion is included.
  22 -/
  23 namespace AspisX2
  24 open Aeneas.Std
  25 
  26 /-- The actual caller argument and the actual translated child instruction.
  27 Neither parameter may be replaced by a chosen source-safe instruction. -/
  28 def _root_.AspisContracts.RuntimeCpiExact13
  29     (passed executed : solana_instruction.Instruction) : Prop :=
  30   executed.program_id = passed.program_id ∧
  31   executed.accounts = passed.accounts ∧ executed.data = passed.data
  32 end AspisX2
  33 
  34 namespace AspisContracts
  35 open AspisX2
  36 
  37 theorem RuntimeCpiExact13_satisfier (ix : solana_instruction.Instruction) :
  38     RuntimeCpiExact13 ix ix := ⟨rfl,rfl,rfl⟩
  39 
  40 theorem RuntimeCpiExact13_eq (passed executed : solana_instruction.Instruction)
  41     (exactChild : RuntimeCpiExact13 passed executed) : executed = passed := by
  42   rcases passed with ⟨p,m,d⟩
  43   rcases executed with ⟨p',m',d'⟩
  44   rcases exactChild with ⟨hp,hm,hd⟩
  45   cases hp; cases hm; cases hd
  46   rfl
  47 
  48 theorem RuntimeCpiExact13_program_violator
  49     (passed executed : solana_instruction.Instruction)
  50     (changed : executed.program_id ≠ passed.program_id) :
  51     ¬ RuntimeCpiExact13 passed executed := fun h => changed h.1
  52 
  53 theorem RuntimeCpiExact13_metas_violator
  54     (passed executed : solana_instruction.Instruction)
  55     (changed : executed.accounts ≠ passed.accounts) :
  56     ¬ RuntimeCpiExact13 passed executed := fun h => changed h.2.1
  57 
  58 theorem RuntimeCpiExact13_data_violator
  59     (passed executed : solana_instruction.Instruction)
  60     (changed : executed.data ≠ passed.data) :
  61     ¬ RuntimeCpiExact13 passed executed := fun h => changed h.2.2
  62 
  63 #print axioms RuntimeCpiExact13_satisfier
  64 #print axioms RuntimeCpiExact13_eq
  65 #print axioms RuntimeCpiExact13_program_violator
  66 #print axioms RuntimeCpiExact13_metas_violator
  67 #print axioms RuntimeCpiExact13_data_violator
  68 end AspisContracts
```

## AspisVaultCpiExactBoundary14.lean

SHA256 `4fd88c71ea817def750772776a1c54062f14cbddf862ba77ce52ae9f81a21e0f`.

```text
   1 import RuntimeCpiExact13
   2 import AspisVaultTraceComplete6
   3 import AspisVaultAmountClassification4
   4 
   5 /-! An interface countermodel, NOT an execution of the pinned Pool program.
   6 Exact CPI translation does not compute the caller's argument. In particular,
   7 it does not identify raw child occurrences with the computed source log.
   8 This module uses only raw-tree statements; it does not use a Root13 bridge.
   9 It does NOT refute exclusion for the actual pinned source or full semantics.
  10 -/
  11 noncomputable section
  12 namespace AspisRefine.Pool.VaultCons.CpiBoundary14
  13 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Trace6
  14 
  15 /-- Concrete legacy Burn(0) wire instruction, including source, mint and
  16 signer authority metas. It is data, not an assertion of actual Pool issuance. -/
  17 def burnZero14 (token key mint pda : solana_pubkey.Pubkey) :
  18     solana_instruction.Instruction :=
  19   { program_id := token
  20     accounts := alloc.vec.Vec.from
  21       [⟨key,false,true⟩,⟨mint,false,true⟩,⟨pda,true,false⟩] (by scalar_tac)
  22     data := alloc.vec.Vec.from
  23       [8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac) }
  24 
  25 theorem burn_decode14 (token key mint pda : solana_pubkey.Pubkey)
  26     (ancestors : List solana_pubkey.Pubkey) :
  27     instructionOp3 (burnZero14 token key mint pda,ancestors) = some (.burn key 0) := by
  28   simp [instructionOp3,decodedFlow1,fallbackOp3,burnZero14,metaKey1,littleEndian1,
  29     alloc.vec.Vec.from_val,alloc.vec.Vec.from,Slice.from_val]
  30 
  31 /-- A raw-complete identity-effect tree with an exact-translated Burn(0)
  32 child. All ancestry is retained. There is no claim that the Pool source
  33 computes this call, or that arbitrary identity exec is SPL semantics.
  34 The missing premise is source/actual-caller occurrence linkage; adding the
  35 pending translation row alone to Raw6 does not supply that premise. -/
  36 theorem raw_exact_burn14
  37     (rootIx : solana_instruction.Instruction)
  38     (infos : Slice solana_account_info.AccountInfo)
  39     (state : PhysicalAccountState)
  40     (token key mint pda : solana_pubkey.Pubkey) :
  41     let child := burnZero14 token key mint pda
  42     let e := Execution21.call rootIx infos [] state state true
  43       (.call child infos [pda] state state true (.atom state state))
  44     AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq (fun _ s => some s) e e ∧
  45     AspisContracts.RuntimeCpiExact13 child child ∧
  46     ∃ o ∈ vaultOccurrences6 key e,
  47       o.receipt = (child,[rootIx.program_id]) ∧
  48       instructionOp3 o.receipt = some (.burn key 0) ∧
  49       classOf4 rootIx.program_id key o.receipt (.burn key 0) = .unmatchedDebit := by
  50   dsimp only
  51   refine ⟨⟨rfl,?raw⟩,AspisContracts.RuntimeCpiExact13_satisfier _,?_⟩
  52   · exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  53   · refine ⟨⟨[0],(burnZero14 token key mint pda,[rootIx.program_id]),state,state⟩,
  54       ?_,rfl,burn_decode14 token key mint pda _,rfl⟩
  55     simp [vaultOccurrences6,occurrences6,touches6,burnZero14,
  56       alloc.vec.Vec.from_val]
  57 
  58 set_option pp.fullNames true
  59 set_option pp.piBinderNames true
  60 #check @burn_decode14
  61 #check @raw_exact_burn14
  62 #print axioms burn_decode14
  63 #print axioms raw_exact_burn14
  64 end AspisRefine.Pool.VaultCons.CpiBoundary14
  65 end
```

## Complete final axiom output

```text
'AspisContracts.RuntimeCpiExact13_satisfier' depends on axioms: [propext, solana_pubkey.Pubkey]
'AspisContracts.RuntimeCpiExact13_eq' depends on axioms: [propext, solana_pubkey.Pubkey]
'AspisContracts.RuntimeCpiExact13_program_violator' depends on axioms: [propext, solana_pubkey.Pubkey]
'AspisContracts.RuntimeCpiExact13_metas_violator' depends on axioms: [propext, solana_pubkey.Pubkey]
'AspisContracts.RuntimeCpiExact13_data_violator' depends on axioms: [propext, solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.CpiBoundary14.burn_decode14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey]
'AspisRefine.Pool.VaultCons.CpiBoundary14.raw_exact_burn14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
```
