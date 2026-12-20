import E2EHarvestMasterSequence
import E2EPortHG1MorningCarrierAccounts

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G3

open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.Assembly.DS.PortS AspisE2E.OracleRow
open AspisE2E.CheckpointRoots.PortS (ZRowS)
open AspisE2E.PortH.G2 AspisE2E.PortH.G4 AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortStoredExperimentC4

/-- One carried-data interpretation supplies the precise seven-index row
at the actual preparation log and verifier invocation of every root. -/
theorem rootCarrierFaithful_paired_cells (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (H : Bytes → State) (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (r : Execution21) : RootCarrierFaithful dc lc cellBytes1 (cellBytes1 ∘ dc) H env pool r := by
  cases r <;> simp [RootCarrierFaithful, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.carrierFaithfulAt]

/-- In the paired-cell instance the sequence's frame facts require only
zero-assignment facts for the selected existing environment. -/
theorem frameFacts_of_paired_cells
    {dc : DataCells} {lc : LamportCells} {H : Bytes → State}
    {pool token system : solana_pubkey.Pubkey} {cellLamports : PoolCellLamports}
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (r : Execution21)
    (evidence : (∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool (cellBytes1 ∘ dc)
      cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r) →
      ∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool (cellBytes1 ∘ dc)
        cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r ∧
        ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r) :
    frameFacts cellBytes1 rows r := by
  intro h
  obtain ⟨env, root, zero⟩ := evidence h
  exact ⟨env, root, rootCarrierFaithful_paired_cells dc lc cellBytes1 H env pool r, zero⟩

/-- The compatible root entrypoint already supplies the Pool-side entry
bytes. If projected verifier cells have the same entry interpretation,
the exact source CPI accounts supply the remaining carrier field. -/
theorem frameFacts_of_entry_data
    {dc : DataCells} {lc : LamportCells} {H : Bytes → State}
    {pool token system : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (r : Execution21)
    (projected : ∀ ix infos sig before after success body,
      r = .call ix infos sig before after success body →
      AspisContracts.EntryData (cellBytes1 ∘ dc) infos r)
    (evidence : (∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool cellBytes
      cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r) →
      ∃ env, PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool cellBytes
        cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r ∧
        ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r) :
    frameFacts cellBytes1 rows r := by
  intro source
  obtain ⟨env, entry, zero⟩ := evidence source
  refine ⟨env, entry, ?_, zero⟩
  cases entry with
  | mk ix infos sig before after success body observed _ _ _ _ _ entryData _ =>
    cases observed
    have verifiedData := projected ix infos sig before after success body rfl
    have compat := AspisE2E.PortH.G1.CarrierAccounts.entry_compatibility_of_entry_data
      dc cellBytes1 cellBytes infos _ entryData verifiedData
    exact AspisE2E.PortH.G1.CarrierAccounts.rootCarrierFaithful_of_entry_compatibility
      dc lc H cellBytes1 cellBytes metas clone env pool ix infos sig before after success body compat

#print axioms frameFacts_of_entry_data

#print axioms rootCarrierFaithful_paired_cells
#print axioms frameFacts_of_paired_cells
end AspisE2E.PortH.G3
