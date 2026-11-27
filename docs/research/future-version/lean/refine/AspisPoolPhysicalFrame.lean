import AspisPoolRuntimeWorld
import contracts.RuntimeCpi_poolFrame

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Interpret all addresses of a physical mutable-account state. -/
noncomputable def physicalWorld (state : PhysicalAccountState) :
    AspisPayout.World solana_pubkey.Pubkey :=
  worldOfData (fun key => (state key).copied_data.deref)

theorem worldOfData_at_eq (before after : solana_pubkey.Pubkey → Slice U8)
    (key : solana_pubkey.Pubkey) (h : after key = before key) :
    worldOfData after key = worldOfData before key := by
  classical
  by_cases hs : ∃ token, vault.parse_legacy_token_account_v1 (before key) = .ok (.Ok token)
  · obtain ⟨token,hparse⟩ := hs
    have hafter : vault.parse_legacy_token_account_v1 (after key) = .ok (.Ok token) := by
      rw [h]; exact hparse
    exact (worldOfData_parsed after key token hafter).trans
      (worldOfData_parsed before key token hparse).symm
  · have hn : ¬ ∃ token, vault.parse_legacy_token_account_v1 (after key) = .ok (.Ok token) := by
      simpa only [h] using hs
    simp only [worldOfData,dite_eq_right hn,dite_eq_right hs]

/-- AccountWriteBoundary gives a frame for the entire physical mutable state,
then its parsed World, at an individual successful checked write occurrence.
Caller range checks and the binding of occurrences to a handler remain explicit. -/
theorem write_data_physical_frame
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hstart : start.val ≤ stop.val) (hsize : stop.val - start.val = bytes.val.length)
    (hstop : stop.val ≤ (before account.key).copied_data.deref.val.length)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, key ≠ account.key →
      post account start stop bytes before key = before key ∧
      physicalWorld (post account start stop bytes before) key = physicalWorld before key := by
  intro key hkey
  have he := (boundary account start stop bytes before hstart hsize hstop h).2.2.2 key hkey
  refine ⟨he,?_⟩
  apply worldOfData_at_eq
  exact congrArg (fun a => a.copied_data.deref) he

/-- The runtime frame is transported to the parsed World without assuming
RowB or any token semantics. The caller must prove which metas are writable. -/
theorem cpi_physical_frame
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
    (instruction : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (v d : account_write.AccountCopyV1) (before : PhysicalAccountState)
    (h : execute instruction infos seeds first second = .ok (.Ok (v,d))) :
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key ∧
      physicalWorld (post instruction infos seeds before) key = physicalWorld before key := by
  intro key hkey
  have he := frame instruction infos seeds first second v d before h key hkey
  refine ⟨he,?_⟩
  apply worldOfData_at_eq
  exact congrArg (fun a => a.copied_data.deref) he

#print axioms worldOfData_at_eq
#print axioms write_data_physical_frame
#print axioms cpi_physical_frame
end AspisRefine.Pool
