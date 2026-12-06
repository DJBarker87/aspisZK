import AspisVaultTraceComplete6
import AspisStateRuntime6
import EntryOwnerX21

/-! STATE-RAW round 3: an interface counterinterpretation, not a validator
execution or a marker-safety counterexample. The explicit Pool/System parameter
inequality does not supply the missing raw/source outcome correspondence.
No new runtime contract is defined or assumed. -/
noncomputable section
namespace AspisRefine.State.RawOccurrenceGap3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultCons.Trace6

def emptyInfos3 : Slice solana_account_info.AccountInfo := Slice.from [] (by scalar_tac)
def emptyData3 : Slice U8 := Slice.from [] (by scalar_tac)

/-- The real emitted processor cannot accept a zero-byte instruction, whether
an earlier external aborts, the height gate rejects, or dispatch is reached. -/
theorem empty_source_rejected3 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) :
    processor.process_instruction pool accounts emptyData3 ≠ .ok (.Ok ()) := by
  intro success
  unfold processor.process_instruction at success
  trace_steps success

/-- Raw6 sees neither the account slice nor signer list at the call boundary.
Changing those fields retains its entire old body and all physical states. -/
theorem raw_accounts_unconstrained3 (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction)
    (accounts other : Slice solana_account_info.AccountInfo)
    (signers otherSigners : List solana_pubkey.Pubkey)
    (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21) :
    Raw6 writes exec (.call ix accounts signers before tentative success body) ↔
      Raw6 writes exec (.call ix other otherSigners before tentative success body) := Iff.rfl

/-- On the SAME raw call and its own exact program/accounts/data, completeness,
raw success and the adopted entry-owner/conditional endpoint formulas coexist
with emitted processor non-success. Eq writes and identity exec are explicitly
synthetic interpretations, not the physical runtime. Primitive post functions
are arbitrary: the endpoint formula is vacuous because no source log succeeds.
This does not assert Domain1 or joint validity of every adopted runtime row. -/
theorem same_frame_gap3 (pool system : solana_pubkey.Pubkey)
    (distinct : pool ≠ system) (state : PhysicalAccountState)
    (ix : solana_instruction.Instruction)
    (program : ix.program_id = pool) (data : ix.data.slice = emptyData3)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) :
    let root := Execution21.call ix emptyInfos3 [] state state true (.atom state state)
    pool ≠ system ∧
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq (fun _ b => some b) root root ∧
      root.RootSuccess ∧ AspisContracts.EntryOwner emptyInfos3 root ∧
      AspisContracts.RuntimeFaithfulPool6 ix.program_id emptyInfos3 ix.data.slice u s v w root ∧
      processor.process_instruction ix.program_id emptyInfos3 ix.data.slice ≠ .ok (.Ok ()) := by
  dsimp only
  have rejected := empty_source_rejected3 pool emptyInfos3
  rw [program, data]
  refine ⟨distinct, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, rejected⟩
  · intro i a passed
    simp [emptyInfos3, Slice.index_usize] at passed
  · intro _ log computed
    have projected := Log5.processTrace5_simulation pool emptyInfos3 emptyData3 []
    rw [computed] at projected
    have source : .ok (.Ok ()) = processor.process_instruction pool emptyInfos3 emptyData3 := by
      simpa only [Projects, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] using projected
    exact False.elim (rejected source.symm)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @empty_source_rejected3
#check @raw_accounts_unconstrained3
#check @same_frame_gap3
#print axioms empty_source_rejected3
#print axioms raw_accounts_unconstrained3
#print axioms same_frame_gap3
end AspisRefine.State.RawOccurrenceGap3
end
