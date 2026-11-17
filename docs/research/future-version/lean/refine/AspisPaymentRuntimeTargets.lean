import AspisPaymentCodecDomain
import AspisPaymentCpiCall
import AspisPaymentReturnTrace
import AspisPaymentIdentity

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment.Targets
open Aeneas Aeneas.Std

/-! OPEN TARGET ROWS, not assumptions of the theorems in this round. These
are source/runtime/deployment obligations, not cryptographic assumptions.
Codec targets are Codecs.RequestCodecAgreement / ResultCodecAgreement.
No theorem consumes a bundle containing these desired conclusions. -/

/-- Pinned terminal-call domain: exact successful Pool request encoding,
byte-preserving Vec, seven readonly metas and eight infos. This deliberately
excludes arbitrary instructions passed through the form-6 helper. -/
def PaymentCall (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo) : Prop :=
  ∃ p m c l r0 r1 vc vp,
    ix.accounts = paymentMetas p m c l r0 r1 vc ∧
    infos = paymentInfos p m c l r0 r1 vc vp ∧
    ∃ (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
      (bytes : Array U8 320#usize),
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request =
        .ok (.Ok bytes) ∧ ix.data.slice.val = bytes.val

abbrev ValidatorEntry := AspisX2.solana_instruction.Instruction →
  Slice AspisX2.solana_account_info.AccountInfo →
  Result (solana_pubkey.Pubkey × Slice AspisX1.solana_account_info.AccountInfo × Slice U8)

/-- P1ACC-JOIN-CPI-ENTRY. `enter` is the actual validator entry observation.
The tuple records the selected program, ordered reconstructed accounts and
instruction bytes. The conversion includes dc/lc for the ACTUAL shared cells,
owner/executable/rent metadata and readonly/non-signer privileges. Key aliases
must denote the same underlying runtime cells; the source list identity does
not establish that. The existing RuntimeCpi refresh row does not by itself
prove this pre-entry reconstruction statement. OPEN validator proof target. -/
def EntryReconstruction (dc : DataCells) (lc : LamportCells)
    (enter : ValidatorEntry) : Prop :=
  ∀ ix infos returned, PaymentCall ix infos →
    AspisX2.account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok returned) →
    enter ix infos = .ok (ix.program_id,paymentCpiEntry dc lc infos,ix.data.slice)

/-- S2-ENTRY stays exact and distinct from O-BORROW. This is the deployment
entry-domain obligation for the actual projected entry, not fun _ => True. -/
def EntryBorrowDomain (dc : DataCells) (lc : LamportCells) : Prop :=
  ∀ ix infos, PaymentCall ix infos →
    ∀ i a, Slice.index_usize (paymentCpiEntry dc lc infos) i = .ok a →
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a

/-- P1ACC-JOIN-EXEC/RETURN-LAST: bind an actual successful pinned invocation
trace to its native source output and final form-5 write. Preceding writes
(including nested calls) are harmless only because this write is LAST.
This target is not inferred from successful set_return_data alone. -/
def ReturnLast (dc : DataCells) (lc : LamportCells)
    (selected : solana_pubkey.Pubkey) (writes : InvocationWrites) : Prop :=
  ∀ ix infos (bytes : Array U8 792#usize), PaymentCall ix infos → ix.program_id = selected →
    AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok (some bytes)) →
    AspisX1.process_r1_cost_probe_instruction ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok ()) →
    ∃ priorWrites data, data.slice.val = bytes.val ∧
      writes ix infos = .ok (.Ok (priorWrites ++ [(ix.program_id,data)]))

/-- P1ACC-JOIN-RETURN-SUFFIX: identify the real form-5 boundary as the final
runtime action. Form-5/form-6 contracts plus this target yield the operational
return and concrete graph by payment_runtime_from_forms. It is NOT supplied
by the source setter's pure .ok result. -/
def SetterSuffix (dc : DataCells) (lc : LamportCells)
    (selected : solana_pubkey.Pubkey) (writes : InvocationWrites)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites) : Prop :=
  ∀ ix infos (bytes : Array U8 792#usize), PaymentCall ix infos → ix.program_id = selected →
    AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok (some bytes)) →
    AspisX1.process_r1_cost_probe_instruction ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok ()) →
    ∃ priorWrites, writes ix infos = do
      let ws ← setWrites ix.program_id (Array.to_slice bytes)
      .ok (.Ok (priorWrites ++ ws))

/-- P1ACC-JOIN-ID-IMAGE. `imageHash` is a deployed-code measurement at the
execution slot. This is the DEPLOYABLE pin verifier hash, not the measurement
build and not either Pool ELF. A Pubkey/loader check does not prove this. -/
def VerifierImageAt (imageHash : solana_pubkey.Pubkey → U64 → String)
    (selected : solana_pubkey.Pubkey) (slot : U64) : Prop :=
  imageHash selected slot =
    "ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9"

abbrev ValidatorExecution := solana_pubkey.Pubkey →
  Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
  Result (core.result.Result Unit AspisX1.solana_program_error.ProgramError)

/-- P1ACC-JOIN-ID-EXECUTION: loader/ABI/compiler/source-to-ELF identification
on the reconstructed entry. `execute` denotes the actual selected runtime
program, not an arbitrarily chosen realisation. OPEN source-to-artifact target. -/
def PinnedExecution (selected : solana_pubkey.Pubkey)
    (execute : ValidatorExecution) : Prop :=
  ∀ accounts data, execute selected accounts data =
    AspisX1.process_r1_cost_probe_instruction selected accounts data

/-- VerifierUpgradeAuthority trust row: none, or a key in the owner's trusted
set, at every execution slot covered by the release. This alone does not prove
VerifierImageAt; the trusted-upgrade policy must maintain the manifest image.
The same condition remains separate for the Pool program id. -/
def VerifierUpgradeAuthority
    (authorityAt : solana_pubkey.Pubkey → U64 → Option solana_pubkey.Pubkey)
    (trusted : solana_pubkey.Pubkey → Bool) (selected : solana_pubkey.Pubkey) : Prop :=
  ∀ slot, authorityAt selected slot = none ∨
    ∃ key, authorityAt selected slot = some key ∧ trusted key = true

/-- Call-path-specific replacement target for Round 16's universal filtered
boundary premise. It must be DERIVED, not postulated as verifier acceptance.
The old universal premise is not discharged by a theorem about PaymentCall. -/
def FilteredBoundaryAt (dc : DataCells) (lc : LamportCells)
    (selected : solana_pubkey.Pubkey) (response : AspisX2.InvocationSemantics) : Prop :=
  ∀ ix infos, PaymentCall ix infos → ix.program_id = selected →
    AspisX2.account_write.invoke_for_return_data_v1 ix infos =
      AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response ix infos none

end AspisRefine.Payment.Targets
end
