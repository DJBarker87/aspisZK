import E2EHarvestAcceptedIds
set_option autoImplicit false
noncomputable section
namespace AspisE2E.ReleaseIds
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisE2E.NativeJoin AspisE2E.PortH.G1 AspisBlitzRustConvW5

-- Checked against both pinned verifier artifacts by check_verifier_ids.py.
def poolId : Id32 := Array.from [215#u8, 147#u8, 24#u8, 14#u8, 157#u8, 207#u8, 117#u8, 244#u8, 117#u8, 218#u8, 78#u8, 53#u8, 168#u8, 206#u8, 138#u8, 22#u8, 57#u8, 209#u8, 99#u8, 38#u8, 173#u8, 154#u8, 209#u8, 252#u8, 34#u8, 214#u8, 91#u8, 15#u8, 86#u8, 214#u8, 102#u8, 115#u8] (by simp)
def registryId : Id32 := Array.from [131#u8, 9#u8, 163#u8, 201#u8, 153#u8, 45#u8, 35#u8, 222#u8, 189#u8, 104#u8, 139#u8, 224#u8, 185#u8, 96#u8, 72#u8, 135#u8, 226#u8, 88#u8, 106#u8, 68#u8, 10#u8, 156#u8, 60#u8, 72#u8, 82#u8, 28#u8, 53#u8, 49#u8, 227#u8, 146#u8, 232#u8, 171#u8] (by simp)

variable {dc : DataCells} {lc : LamportCells} {H : Oracle}
  {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}

def AtSnapshot (dc : DataCells) (lc : LamportCells) (infos : Slice solana_account_info.AccountInfo)
    (p r : Id32) : Prop :=
  ∃ owned slot, paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned,slot) ∧
    Authenticated owned p r

theorem accepted_snapshot (h : SnapshotAccepted dc lc H ix infos) :
    ∃ p r, Binds p r ∧ AtSnapshot dc lc infos p r := by
  obtain ⟨owned,slot,out,snap,run⟩ := h
  obtain ⟨p,r,ids,auth⟩ := entry_authenticates _ _ _ _ _ _ run
  exact ⟨p,r,ids,owned,slot,snap,auth⟩

/-- Any two accepted snapshots agree on both IDs, even when the
oracle, borrowed accounts, instruction, and slot all differ. -/
theorem two_snapshots {dc' : DataCells} {lc' : LamportCells} {H' : Oracle}
    {ix' : solana_instruction.Instruction} {infos' : Slice solana_account_info.AccountInfo}
    (h : SnapshotAccepted dc lc H ix infos) (h' : SnapshotAccepted dc' lc' H' ix' infos') :
    ∃ p r, Binds p r ∧ AtSnapshot dc lc infos p r ∧ AtSnapshot dc' lc' infos' p r := by
  obtain ⟨p,r,x,first⟩ := accepted_snapshot h
  obtain ⟨p',r',y,second⟩ := accepted_snapshot h'
  obtain ⟨rfl,rfl⟩ := unique x y
  exact ⟨p,r,x,first,second⟩

/-- The external value correspondence need only concern returned values.
Successful calls supply existence. The binary audit alone cannot prove this row. -/
def ReturnedIds : Prop :=
  ∀ p r, Binds p r → p = poolId ∧ r = registryId

theorem pinned_snapshot (pin : ReturnedIds) (h : SnapshotAccepted dc lc H ix infos) :
    Binds poolId registryId ∧ AtSnapshot dc lc infos poolId registryId := by
  obtain ⟨p,r,x,a⟩ := accepted_snapshot h
  obtain ⟨hp,hr⟩ := pin _ _ x
  rw [← hp,← hr]
  exact ⟨x,a⟩

theorem returned_of_total (h : Binds poolId registryId) : ReturnedIds :=
  fun _ _ x => unique x h

#print axioms accepted_snapshot
#print axioms two_snapshots
#print axioms pinned_snapshot
#print axioms returned_of_total
end AspisE2E.ReleaseIds
