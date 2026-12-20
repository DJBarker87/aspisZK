import E2EHarvestSnapshotIds
set_option autoImplicit false
noncomputable section
namespace AspisE2E.ReleaseIds
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisE2E.NativeJoin AspisE2E.PortH.G1 AspisBlitzRustConvW5

variable {dc : DataCells} {lc : LamportCells} {H : Oracle}
  {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}


variable {ret : InvocationReturnData}

theorem concrete_snapshot (h : ConcreteVerifierAccepts dc lc ix infos ret) :
    ∃ p r, Binds p r ∧ AtSnapshot dc lc infos p r := by
  obtain ⟨owned,slot,out,_,snap,run,_⟩ := h
  rw [← entry_emitted] at run
  obtain ⟨p,r,ids,auth⟩ := entry_authenticates _ _ _ _ _ _ run
  exact ⟨p,r,ids,owned,slot,snap,auth⟩

/-- No verifier digest contract or oracle success is required for this
physical anchor. The anchor can differ from every later observation. -/
theorem physical_and_oracle (h : ConcreteVerifierAccepts dc lc ix infos ret) :
    ∃ p r, Binds p r ∧ AtSnapshot dc lc infos p r ∧
    ∀ dc' lc' H' ix' infos', SnapshotAccepted dc' lc' H' ix' infos' →
      AtSnapshot dc' lc' infos' p r := by
  obtain ⟨p,r,x,first⟩ := concrete_snapshot h
  refine ⟨p,r,x,first,?_⟩
  intro dc' lc' H' ix' infos' accepted
  obtain ⟨p',r',y,second⟩ := accepted_snapshot accepted
  obtain ⟨rfl,rfl⟩ := unique x y
  exact second

theorem returned_iff_bound_of_physical (h : ConcreteVerifierAccepts dc lc ix infos ret) :
    ReturnedIds ↔ Binds poolId registryId := by
  refine ⟨?_,returned_of_total⟩
  intro pin
  obtain ⟨p,r,x,_⟩ := concrete_snapshot h
  obtain ⟨hp,hr⟩ := pin _ _ x
  exact hp ▸ hr ▸ x

#print axioms concrete_snapshot
#print axioms physical_and_oracle
#print axioms returned_iff_bound_of_physical
end AspisE2E.ReleaseIds
