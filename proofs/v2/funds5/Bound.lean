import funds4.TheoremA5V2Pin2V4
import funds5.Terminal
import funds5.Deposit
import funds5.Creation
import funds5.Frame
import funds5.Sentinel
import funds5.Custody

set_option autoImplicit false
namespace V2.Funds5
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost2.Security V2.Cost3 V2.Cost3.Security
open V2.Refine.Rev
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AirToSpend24 V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24
open V2.Funds4.AdaptiveCpiBridge24 V2.Funds4.Cost3Soundness24 V2.Funds4.NativePoolHandlers24


open V2.Funds4.TheoremA5V2Pin2V4

structure ImageRun (program_id system masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) (cellLamports : PoolCellLamports24)
    (rent : solana_rent.Rent) where
  hNvMem : nv ∈ natives
  hDistinctVaultKeys : ∀ nv' ∈ natives, nv' ≠ nv → nv'.vaultKey ≠ nv.vaultKey
  sInit : PhysicalAccountState24
  sAfter : PhysicalAccountState24
  nfToBytes : Digest24 → Array U8 40#usize
  hNfToBytesInj : Function.Injective nfToBytes
  txs : List (RefinedProcessorTx24 program_id system masterKey natives nv nfToBytes
    cellBytes refBytes cellLamports rent)
  hThread : Sequence (·.pre) (·.post) txs sInit sAfter
  hVaultInitSafe : AllNativeVaultsSafe24 program_id natives sInit
  images : ImageTrace (genesisForestSnapshot24 poseidon24Ops) [] (refinedTraceForestSteps txs)

def ImageRun.refine
    {p sys master vs nv cb rb cl rent}
    (r : ImageRun p sys master vs nv cb rb cl rent) :
    RefinedProcessorTrace24 p sys master vs nv cb rb cl rent :=
  ⟨r.hNvMem,r.hDistinctVaultKeys,r.sInit,r.sAfter,r.nfToBytes,r.hNfToBytesInj,r.txs,
    r.hThread,r.hVaultInitSafe,physical_forest r.images⟩

-- The verifier and collision hypotheses are those of pass four.
-- No equivalence of the two verifier extractions is assumed here.
theorem conditional_funds_Q96
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (alloc : VerifierAllocations)
    (u : Exchange.User)
    (trs : Exchange.Words (2 ^ 96) →
      ImageRun program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (refinedTraceEvents24 (trs y).refine).length ≤ 2 ^ 20)
    (hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y).refine) ≤ 2 ^ 20)
    (hCpi : ∀ (y : Exchange.Words (2 ^ 96)) (i : Nat) (hi : i < (refinedTraceEvents24 (trs y).refine).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (refinedTraceEvents24 (trs y).refine)[i]'hi = .terminal laneId pub →
      ∃ pay : Payment.Public, Nonempty (RecordedAsq2CpiRecord24 (Exchange.byteRun u (2 ^ 96) [] y) pay pub))
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20) + 5912 * 2 ^ 96 + 99014419355 * 2 ^ 20)
      (f1CollisionAllowance24 (2 ^ 20))
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y).refine)
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y).refine)))) :
    let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y).refine
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y).refine)
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
  exact theoremA5_V2_pin2_v4_concrete_Q96 sdk hRentRow hRentZeroPos alloc u
    (fun y => (trs y).refine) hLen hTermLeK hCpi hColl

#print axioms conditional_funds_Q96
end V2.Funds5
