import E2EHarvestRecordedTx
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


theorem recordRoot_eq {e : Execution21} (term : terminalRoot pool e) (ok : e.RootSuccess)
    (ev : VisibleCall) (hit : stream[index e]? = some ev) (returned : delivered pool e ev) :
    recordRoot pool stream index e = e := by
  have good : abiStatus (rootKey pool e) stream[index e]? = true := by
    rw [hit]
    exact (abiStatus_delivery term).mpr returned
  unfold recordRoot
  rw [if_pos term]
  cases e with
  | call ix infos sg b a flag body =>
    change flag = true at ok
    simp only [good,← ok]
  | _ => contradiction

theorem recorded_exact
    (source : ∀ t ∈ ts, ConcreteTx dc lc pool system bytes lamports natives create u s v w lp t) :
    receiptCoverage pool ts stream ↔
      ∃ pick : Execution21 → Nat, ts.map (recordTx pool stream pick) = ts := by
  constructor
  · intro coverage
    have locate : ∀ e : Execution21, ∃ i : Nat, e ∈ committedTerminals pool ts →
        ∃ ev, stream[i]? = some ev ∧ delivered pool e ev := by
      intro e
      by_cases mem : e ∈ committedTerminals pool ts
      · obtain ⟨ev,h,ret⟩ := (receiptCoverage_iff _ _).mp coverage e mem
        obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
        exact ⟨i,fun _ => ⟨ev,(List.getElem?_eq_getElem hi).trans (congrArg some eq),ret⟩⟩
      · exact ⟨0,fun h => False.elim (mem h)⟩
    choose pick found using locate
    refine ⟨pick,?_⟩
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro t ht
    unfold recordTx
    split
    · rename_i hc
      have same : t.1.instructions.map (recordRoot pool stream pick) = t.1.instructions := by
        apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
        intro e he
        by_cases term : terminalRoot pool e
        · have mem : e ∈ committedTerminals pool ts := by
            apply List.mem_flatMap.mpr
            refine ⟨t,ht,?_⟩
            rw [if_pos hc]
            exact List.mem_filter.mpr ⟨he,decide_eq_true term⟩
          obtain ⟨ev,hit,ret⟩ := found e mem
          exact recordRoot_eq term (committed_root_success source mem) ev hit ret
        · simp [recordRoot,term]
      rw [same]
      rfl
    · rfl
  · rintro ⟨pick,fixed⟩
    have h := recorded_coverage (stream := stream) (index := pick) (ts := ts)
      (dc := dc) (lc := lc) (pool := pool) (system := system) (bytes := bytes)
      (lamports := lamports) (natives := natives) (create := create) (u := u) (s := s)
      (v := v) (w := w) (lp := lp)
    rw [fixed] at h
    exact h source

#print axioms recordRoot_eq
#print axioms recorded_exact

end AspisE2E.PortH.RuntimeNP
