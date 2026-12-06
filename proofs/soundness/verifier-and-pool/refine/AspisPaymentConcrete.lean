import AspisPaymentSnapshot
import AspisPoolVerifierPredicate
import AspisAdapterRuntimeE1dS2Entry

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std

/-- Opaque Rc/RefCell carriers are program-local in X20. These are carrier
maps only; RuntimeCpi/S2TrustedSdkBorrow must identify the actual shared cells. -/
abbrev DataCells := AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)) →
  AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8))
abbrev LamportCells := AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell U64) →
  AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell U64)

def accountToVerifier (dc : DataCells) (lc : LamportCells)
    (a : AspisX2.solana_account_info.AccountInfo) : AspisX1.solana_account_info.AccountInfo :=
  { key := a.key, owner := a.owner, data := dc a.data, lamports := lc a.lamports,
    rent_epoch := a.rent_epoch, is_signer := a.is_signer,
    is_writable := a.is_writable, executable := a.executable }

def accountsToVerifier (dc : DataCells) (lc : LamportCells)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) :=
  Slice.from (accounts.val.map (accountToVerifier dc lc))
    (by simpa only [List.length_map] using accounts.property)

/-- All visible metadata and opaque cell references, in order. This does not
claim reconstruction from CPI metas or equality of the two borrow operations. -/
theorem accounts_transport (dc : DataCells) (lc : LamportCells)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) :
    (accountsToVerifier dc lc accounts).val = accounts.val.map (accountToVerifier dc lc) := by
  exact Slice.from_val _ _

theorem account_transport (dc : DataCells) (lc : LamportCells)
    (a : AspisX2.solana_account_info.AccountInfo) :
    (accountToVerifier dc lc a).key = a.key ∧
    (accountToVerifier dc lc a).owner = a.owner ∧
    (accountToVerifier dc lc a).is_signer = a.is_signer ∧
    (accountToVerifier dc lc a).is_writable = a.is_writable ∧
    (accountToVerifier dc lc a).executable = a.executable ∧
    (accountToVerifier dc lc a).rent_epoch = a.rent_epoch ∧
    (accountToVerifier dc lc a).data = dc a.data ∧
    (accountToVerifier dc lc a).lamports = lc a.lamports := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Pinned dispatch reconstruction candidate: seven readonly, non-signer metas
in infos[0..7), followed by the executable program at infos[7]. RuntimeCpi
must still establish this candidate is the actual callee entry (Round 16).
In particular the entire eight-element CPI infos slice is NOT an entry slice. -/
def paymentCpiEntry (dc : DataCells) (lc : LamportCells)
    (infos : Slice AspisX2.solana_account_info.AccountInfo) :
    Slice AspisX1.solana_account_info.AccountInfo :=
  Slice.from ((infos.val.take 7).map (fun a =>
    { accountToVerifier dc lc a with is_signer := false, is_writable := false }))
    (by simpa only [List.length_map, List.length_take] using
      Nat.le_trans (Nat.min_le_right 7 infos.val.length) infos.property)

/-- Exact order, cell mapping and privilege projection for the pinned call.
The correspondence to metas/runtime is an obligation, not this list identity. -/
theorem cpi_entry_projection (dc : DataCells) (lc : LamportCells)
    (infos : Slice AspisX2.solana_account_info.AccountInfo) :
    (paymentCpiEntry dc lc infos).val = (infos.val.take 7).map (fun a =>
      { accountToVerifier dc lc a with is_signer := false, is_writable := false }) := by
  exact Slice.from_val _ _

/-- Successful native execution graph on the SAME ordered account snapshot,
request bytes and result bytes. No model verdict or payment fact is assumed.
Form-5 source emission follows from returned_statement_result; the Runtime
ReturnData row must identify its write with the form-6 attributed buffer. -/
def ConcreteVerifierAccepts (dc : DataCells) (lc : LamportCells) :
    AspisRefine.Pool.VerifierAcceptance := fun instruction accounts returned =>
  ∃ owned slot, ∃ (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8),
    paymentOwnedEntry (paymentCpiEntry dc lc accounts) = .ok (owned,slot) ∧
    AspisX1.r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot =
      .ok (.Ok bytes) ∧
    AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc accounts)
      instruction.data.slice = .ok (.Ok (some bytes)) ∧
    AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc accounts)
      instruction.data.slice = .ok (.Ok ()) ∧
    returned = some (instruction.program_id,resultData) ∧ resultData.slice.val = bytes.val

/-- Derives the owned-stage conjunct from native process success, rather than
asking the runtime contract to supply a separately chosen successful snapshot.
Attribution/byte visibility are exactly the still-open form-5/form-6 join. -/
theorem concrete_of_execution (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (bytes : Array U8 792#usize) (resultData : alloc.vec.Vec U8)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc accounts)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc accounts)
      instruction.data.slice = .ok (.Ok ()))
    (visible : resultData.slice.val = bytes.val) :
    ConcreteVerifierAccepts dc lc instruction accounts (some (instruction.program_id,resultData)) := by
  obtain ⟨owned,slot,hs,ho⟩ := stage2_snapshot _ _ _ bytes
    (AspisRefine.Adapter.process_some_stage2 _ _ _ bytes hp)
  exact ⟨owned,slot,bytes,resultData,hs,ho,hp,h,rfl,visible⟩

/-- Exact emitted stage2 entry needed for the S2-ENTRY refinement instance. -/
theorem concrete_stage2 (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo) (returned : AspisX2.InvocationReturnData)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ bytes, AspisX1.r1_pool_adapter.owned.stage2 instruction.program_id
      (paymentCpiEntry dc lc accounts) instruction.data.slice = .ok (.Ok bytes) := by
  obtain ⟨owned,slot,bytes,resultData,hs,ho,hp,h,hr,hb⟩ := accepted
  exact ⟨bytes,AspisRefine.Adapter.process_some_stage2 _ _ _ bytes hp⟩

set_option pp.fullNames true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
#check @concrete_of_execution
#print axioms accounts_transport
#print axioms cpi_entry_projection
#print axioms account_transport
#print axioms concrete_of_execution
#print axioms concrete_stage2
end AspisRefine.Payment
