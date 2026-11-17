import RuntimeCpiExact13
import AspisVaultTraceComplete6
import AspisVaultAmountClassification4

/-! An interface countermodel, NOT an execution of the pinned Pool program.
Exact CPI translation does not compute the caller's argument. In particular,
it does not identify raw child occurrences with the computed source log.
This module uses only raw-tree statements; it does not use a Root13 bridge.
It does NOT refute exclusion for the actual pinned source or full semantics.
-/
noncomputable section
namespace AspisRefine.Pool.VaultCons.CpiBoundary14
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Trace6

/-- Concrete legacy Burn(0) wire instruction, including source, mint and
signer authority metas. It is data, not an assertion of actual Pool issuance. -/
def burnZero14 (token key mint pda : solana_pubkey.Pubkey) :
    solana_instruction.Instruction :=
  { program_id := token
    accounts := alloc.vec.Vec.from
      [⟨key,false,true⟩,⟨mint,false,true⟩,⟨pda,true,false⟩] (by scalar_tac)
    data := alloc.vec.Vec.from
      [8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac) }

theorem burn_decode14 (token key mint pda : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) :
    instructionOp3 (burnZero14 token key mint pda,ancestors) = some (.burn key 0) := by
  simp [instructionOp3,decodedFlow1,fallbackOp3,burnZero14,metaKey1,littleEndian1,
    alloc.vec.Vec.from_val,alloc.vec.Vec.from,Slice.from_val]

/-- A raw-complete identity-effect tree with an exact-translated Burn(0)
child. All ancestry is retained. There is no claim that the Pool source
computes this call, or that arbitrary identity exec is SPL semantics.
The missing premise is source/actual-caller occurrence linkage; adding the
pending translation row alone to Raw6 does not supply that premise. -/
theorem raw_exact_burn14
    (rootIx : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (state : PhysicalAccountState)
    (token key mint pda : solana_pubkey.Pubkey) :
    let child := burnZero14 token key mint pda
    let e := Execution21.call rootIx infos [] state state true
      (.call child infos [pda] state state true (.atom state state))
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq (fun _ s => some s) e e ∧
    AspisContracts.RuntimeCpiExact13 child child ∧
    ∃ o ∈ vaultOccurrences6 key e,
      o.receipt = (child,[rootIx.program_id]) ∧
      instructionOp3 o.receipt = some (.burn key 0) ∧
      classOf4 rootIx.program_id key o.receipt (.burn key 0) = .unmatchedDebit := by
  dsimp only
  refine ⟨⟨rfl,?raw⟩,AspisContracts.RuntimeCpiExact13_satisfier _,?_⟩
  · exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  · refine ⟨⟨[0],(burnZero14 token key mint pda,[rootIx.program_id]),state,state⟩,
      ?_,rfl,burn_decode14 token key mint pda _,rfl⟩
    simp [vaultOccurrences6,occurrences6,touches6,burnZero14,
      alloc.vec.Vec.from_val]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @burn_decode14
#check @raw_exact_burn14
#print axioms burn_decode14
#print axioms raw_exact_burn14
end AspisRefine.Pool.VaultCons.CpiBoundary14
end
