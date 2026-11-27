import AspisStateSystemFundingGap10
import AspisStatePayerBoundary8

/-! Status: target not yet established.
The occurrence-local funding-owner row is ADOPTED, OWNER-DECISIONS-20261118
item 3. This file does not change its round-10 definition or historical gap
receipt. No marker signing-key property is used. The actual occurrence and
its physical predecessor are retained in every theorem. -/
noncomputable section
namespace AspisRefine.State.Funding11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 VaultConfig

/-- Works for seeded and unseeded addresses alike. The only local domain
condition is that the selected account is not System-owned at THIS occurrence.
It is not inferred from a root-entry owner observation. -/
theorem payer_exclusion11 {R : Type} (call : CallRecord R)
    (before : PhysicalAccountState)
    (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
    (system payer target key : solana_pubkey.Pubkey) (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (foreignOwner : (before key).copied_owner ≠ system) : payer ≠ key := by
  intro same
  have owner := fundingOwner system payer target config systemId built ok
  rw [same] at owner
  exact foreignOwner owner

/-- Precise marker specialization. Pool/System distinction is an explicit
selected-program observation, not a new runtime trust row or a PDA premise. -/
theorem seeded_marker_payer_exclusion11 {R : Type} (call : CallRecord R)
    (before : PhysicalAccountState)
    (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
    (program system payer target key : solana_pubkey.Pubkey) (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (programDistinct : program ≠ system)
    (marker : Fold8.ExistingMarker8 program before key) : payer ≠ key := by
  apply payer_exclusion11 call before fundingOwner system payer target key config systemId built ok
  rw [marker.1.1]
  exact programDistinct

/-- No distinction is silently assumed: without that selected-program
observation, aliasing forces exactly Pool = System. -/
theorem marker_alias_forces_system11 {R : Type} (call : CallRecord R)
    (before : PhysicalAccountState)
    (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
    (program system payer target key : solana_pubkey.Pubkey) (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call)
    (marker : Fold8.ExistingMarker8 program before key) (same : payer = key) :
    program = system := by
  have owner := fundingOwner system payer target config systemId built ok
  rw [same,marker.1.1] at owner
  exact owner

/-- At an actual System occurrence the marker's owner and complete data are
unchanged, even if it aliases the target. This reuses System5's exact
footprint; payer exclusion is required only for the stronger lamports claim. -/
theorem system_marker_fields11 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (call : CallRecord R) (before : PhysicalAccountState)
    (program system payer target key : solana_pubkey.Pubkey) (config debit : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config debit)
    (ok : System5.success call) (programDistinct : program ≠ system)
    (marker : Fold8.ExistingMarker8 program before key) :
    (poolEffect u s before call key).copied_owner = (before key).copied_owner ∧
    (poolEffect u s before call key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length ∧
    (poolEffect u s before call key).copied_data = (before key).copied_data := by
  have fields := System5.occurrence_fields u s systemRow call before system payer target
    config debit systemId built ok
  have foreignOwner : (before key).copied_owner ≠ system := by
    rw [marker.1.1]
    exact programDistinct
  have same := System5.fields_vault system payer target key config debit before _ fields foreignOwner
  have owner := congrArg Prod.fst same
  have data := congrArg Prod.snd same
  exact ⟨owner,congrArg (fun d => d.deref.val.length) data,data⟩

/-- With source-derived fresh-target exclusion, the adopted funding-owner
clause gives literal AccountCopy equality, including lamports. No footprint
or whole-root preservation assertion is supplied as a premise. -/
theorem system_funding_marker_unchanged11 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem u s)
    (call : CallRecord R) (before : PhysicalAccountState)
    (fundingOwner : AspisContracts.RuntimeCpi.poolSystemFundingOwner10 call before)
    (program system payer target key : solana_pubkey.Pubkey) (config : Bool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (built : systemCall5 (instruction call) payer target config true)
    (ok : System5.success call) (programDistinct : program ≠ system)
    (marker : Fold8.ExistingMarker8 program before key)
    (freshTarget : key ≠ target) : poolEffect u s before call key = before key := by
  have different := seeded_marker_payer_exclusion11 call before fundingOwner
    program system payer target key config systemId built ok programDistinct marker
  exact (System5.occurrence_fields u s systemRow call before system payer target
    config true systemId built ok).1 key freshTarget (Ne.symm different)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @payer_exclusion11
#check @seeded_marker_payer_exclusion11
#check @marker_alias_forces_system11
#check @system_marker_fields11
#check @system_funding_marker_unchanged11
#print axioms payer_exclusion11
#print axioms seeded_marker_payer_exclusion11
#print axioms marker_alias_forces_system11
#print axioms system_marker_fields11
#print axioms system_funding_marker_unchanged11
end AspisRefine.State.Funding11
end
