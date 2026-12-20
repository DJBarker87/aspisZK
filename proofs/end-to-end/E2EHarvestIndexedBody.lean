import E2EHarvestInitBody
import E2EPortHG1MorningIndexedProducer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH


open AspisRefine.Pool.VaultConfig



open AspisRefine.BorrowFix1


open AspisE2E.PortH.L5.Sat


def RuntimeCopyAt (children : List Execution21) (i : Nat) (child : Execution21)
    (record : CallRecord RS) : Prop :=
  match record with
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds oi ai _ =>
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      children i ix infos seeds oi ai child
  | _ => False

/-- Direct execution evidence at a particular initializer. The atom
condition stops at the last CPI and does not constrain final data writes. -/
def indexedBodyRows (u : InvocationPostState) (s : SignedInvocationPostState)
    (before : PhysicalAccountState) (body : Execution21) (log : List (Entry Unit)) : Prop :=
  Thread21 (directSteps body) before body.post ∧
  priorAtomsUnchanged (directSteps body) ∧
  List.Forall₂ (initChild u s) (invokes log) (directCalls22 body) ∧
  ∀ earlier record later key copy child,
    log = (earlier : List (CallRecord RS)).map Entry.pool ++ Entry.pool record :: later →
    IndexedInitCopyRecord key copy record →
    ReachedCall (directCalls22 body) earlier.length record.instruction record.infos child →
    RuntimeCopyAt (directCalls22 body) earlier.length child record

theorem indexed_readback_of_body
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {before : PhysicalAccountState} {body : Execution21} {log : List (Entry Unit)}
    (observed : indexedBodyRows rows.unsigned rows.signed before body log) :
    ProducerReadbackFor IndexedInitCopyRecord rows before log := by
  obtain ⟨steps, neutral, matched, copies⟩ := observed
  obtain ⟨middle, thread⟩ := thread_of_prior_atoms steps neutral
  rw [directSteps_calls] at thread
  intro earlier record later key copy split source
  have ok : record.succeeded = true := by
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := source
    rfl
  rw [split] at matched
  obtain ⟨child, reached, post⟩ := reached_init_copy (v := rows.verifier) (w := rows.writePost)
    earlier record later thread matched ok
  have contract := copies earlier record later key copy child split source reached
  obtain ⟨b, a, instr, infos, seeds, owner, rfl, raw, _, account, index, eq⟩ := source
  change AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
    (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
    _ _ instr infos seeds 0#usize 1#usize child at contract
  have observed := contract reached owner copy account raw index
  rw [eq, post] at observed
  rw [← observed]
  exact ⟨rfl, rfl⟩

/-- Every previously supported body supplies the reduced requirements. -/
theorem indexed_body_of_original
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {before : PhysicalAccountState} {body : Execution21} {log : List (Entry Unit)}
    (previous : initBodyRows u s before body log) : indexedBodyRows u s before body log := by
  obtain ⟨steps, neutral, matched, copies⟩ := previous
  refine ⟨steps, neutral, matched, ?_⟩
  intro earlier record later key copy child split source reached
  have old := copies earlier record later key copy child split source.forget reached
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := source
  exact old.2

#print axioms indexed_readback_of_body
#print axioms indexed_body_of_original
end AspisE2E.PortH.L5
