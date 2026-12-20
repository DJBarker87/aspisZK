import E2EHarvestProducerReadback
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


theorem init_copy_from_produced_trace {producer : ProducerRelation}
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {ac : Slice solana_account_info.AccountInfo} {data : Slice U8} {rent : solana_rent.Rent}
    {log : List (Entry Unit)} {root : Execution21}
    (ho : EntryOwner8 ac root.pre) (hd : AspisContracts.EntryData cells ac root)
    (hz : ZeroAssignCpiLog pool rows.unsigned rows.signed rows.verifier rows.writePost root.pre log)
    (hok : ∀ e ∈ log, EntryCpiOk e)
    (read : ProducerReadbackFor producer rows root.pre log)
    (produces : ∀ cpi wr : List (Entry Unit), log = cpi ++ wr →
      (∀ e ∈ cpi, ∃ c, e = .pool c) →
      (∀ e ∈ wr, ∃ account start stop bytes answer, e = .WRITE account start stop bytes answer) →
      ∃ (cr : pair_forest.InitializeCreatedV1) (calls : List (CallRecord RS)),
        cpi = calls.map Entry.pool ∧ cr.created.val.length = slots9.length ∧
        pair_forest.require_initialize_accounts_zeroed_v1 pool ac cr rent = .ok (.Ok ()) ∧
        (∀ (i : Usize) copy, cr.created.val[i.val]? = some (some copy) →
          ∃ account earlier record later, Slice.index_usize ac i = .ok account ∧
            calls = earlier ++ record :: later ∧ producer account.key copy record)) :
    InitializeCreatedCopyFaithful pool rows.unsigned rows.signed rows.verifier rows.writePost
      ac data rent () () log root.pre := by
  intro hsrc
  refine init_copy_from_checked_witness (data := data) (rent := rent) rows ho hd hz hok ?_ hsrc
  intro cpi wr hs hc hw
  obtain ⟨cr, calls, eq, size, checked, produced⟩ := produces cpi wr hs hc hw
  subst cpi
  have foreign := (initialize_cpis_foreign rows.builders pool token rows.hPoolNeSys rows.hPoolNeTok
    rows.tokenId solana ac data rent () () log hsrc).1
  rw [hs] at hz hok foreign read
  have zeroCpis := ((zeroAssignCpiLog_append pool rows.unsigned rows.signed rows.verifier rows.writePost
    root.pre _ wr).mp hz).1
  exact ⟨cr, size, checked, created_readback_from_producers rows root.pre calls zeroCpis
    (fun e he => hok e (List.mem_append_left _ he))
    (fun c hc => foreign c (List.mem_append_left _ hc)) wr read checked produced⟩

#print axioms init_copy_from_produced_trace
end AspisE2E.PortH.L5
