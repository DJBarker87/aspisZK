import E2EHarvestRecordedRoot
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.NativeSol AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.VaultCons.Trace6
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4 AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1.RootOrder AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G1.ZeroRecovery (PermState QueryProgram)
open AspisE2E.Interactive
open AspisE2E.CheckpointRoots.PortS (ZRowS)
open AspisE2E.FaithfulJoin AspisE2E.FaithfulJoin.PortS
open AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.OracleRow AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.UtxoConservation AspisE2E.CampaignConservation
open AspisE2E.CostK
open AspisR1 OraclePortStoredExperimentC4 AspisBlitzRustCampW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleFiniteSupport

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
attribute [local instance] Classical.propDecidable


variable {pool system : solana_pubkey.Pubkey} {ts : List ObservedTransaction13}
    {stream : List VisibleCall} {index : Execution21 → Nat}
    {dc : DataCells} {lc : LamportCells} {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}

def recordTx (pool : solana_pubkey.Pubkey) (stream : List VisibleCall)
    (index : Execution21 → Nat) (t : ObservedTransaction13) : ObservedTransaction13 :=
  if t.1.committed then
    ({t.1 with instructions := t.1.instructions.map (recordRoot pool stream index)},t.2)
  else t

theorem failed_unchanged (t : ObservedTransaction13) (failed : t.1.committed = false) :
    recordTx pool stream index t = t := by simp [recordTx,failed]

theorem committed_root_success
    (source : ∀ t ∈ ts, ConcreteTx dc lc pool system bytes lamports natives create u s v w lp t)
    {e : Execution21} (mem : e ∈ committedTerminals pool ts) : e.RootSuccess := by
  obtain ⟨t,ht,root⟩ := List.mem_flatMap.mp mem
  split at root
  · rename_i hc
    obtain ⟨he,tag⟩ := List.mem_filter.mp root
    have h := source t ht
    unfold ConcreteTx at h
    rw [if_pos hc] at h
    have term : terminalRoot pool e := of_decide_eq_true tag
    cases h.2.2 e he with
    | poolRoot _ _ ok _ _ _ _ _ => exact ok
    | nonPoolRoot _ _ _ _ _ _ _ ne _ _ _ _ _ => exact False.elim (ne term.1)
  · contradiction

theorem recorded_coverage
    (source : ∀ t ∈ ts.map (recordTx pool stream index),
      ConcreteTx dc lc pool system bytes lamports natives create u s v w lp t) :
    receiptCoverage pool (ts.map (recordTx pool stream index)) stream := by
  apply (receiptCoverage_iff _ _).mpr
  intro e he
  have ok := committed_root_success source he
  obtain ⟨t,ht,root⟩ := List.mem_flatMap.mp he
  obtain ⟨orig,_,rfl⟩ := List.mem_map.mp ht
  cases hc : orig.1.committed with
  | false => simp [recordTx,hc] at root
  | true =>
    simp only [recordTx,hc,ite_true] at root
    obtain ⟨mem,tag⟩ := List.mem_filter.mp root
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp mem
    exact delivered_of_recordRoot index (of_decide_eq_true tag) ok

#print axioms failed_unchanged
#print axioms committed_root_success
#print axioms recorded_coverage

end AspisE2E.PortH.RuntimeNP
