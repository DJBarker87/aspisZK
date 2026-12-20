import E2EHarvestProducedInit
import E2EPortHG1MorningIndexedTraceProducers
import E2EHarvestIndexedBody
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

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


theorem init_copy_from_indexed_readback
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {ac : Slice solana_account_info.AccountInfo} {data : Slice U8} {rent : solana_rent.Rent}
    {log : List (Entry Unit)} {root : Execution21}
    (ho : EntryOwner8 ac root.pre) (hd : AspisContracts.EntryData cells ac root)
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (hok : ∀ e ∈ log, EntryCpiOk e)
    (read : ProducerReadbackFor IndexedInitCopyRecord rows root.pre log) :
    InitializeCreatedCopyFaithful pool rows.unsigned rows.signed rows.verifier rows.writePost
      ac data rent () () log root.pre := by
  intro hsrc
  refine init_copy_from_produced_trace (data := data) (rent := rent) rows ho hd hz hok read ?_ hsrc
  intro cpi wr hs hc hw
  obtain ⟨_, pay, cr, A, T, _, hcp, hdone, produced, checked⟩ :=
    initialize_slots_indexed rows.clone pool rows.eqRow rows.builders rows.systemId ac data rent () () log hsrc hs hc hw
  exact ⟨cr, A ++ T, hcp, hdone.length_eq, checked, produced⟩

#print axioms init_copy_from_indexed_readback
end AspisE2E.PortH.L5
