import E2EHarvestReceiptCoverage
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {H : Bytes → State} {pool : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {env : InvocationSyscalls7} {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
  {runs : List (Submission Bytes State EntryContext Bool)}

open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Combined30 AspisE2E.PortH.Night.Sha

open AspisE2E.CostK
open AspisE2E.DriverReplay (project)
open AspisV8R19.OracleProgramOps



open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.Night.AttemptedCalls
attribute [local instance] Classical.propDecidable

open AspisE2E.F16BoundCorollary.PortS (answer answer_eq answer_ok)



/-- A successful visible record for the same call suffices. An ordered
injection of root positions is unnecessary for this relation. -/
theorem receiptCoverage_iff (ts : List ObservedTransaction13) (stream : List VisibleCall) :
    receiptCoverage pool ts stream ↔
      ∀ e ∈ committedTerminals pool ts, ∃ ev ∈ stream, delivered pool e ev := by
  constructor
  · intro h e he
    have term : terminalRoot pool e := by
      obtain ⟨t,_,mem⟩ := List.mem_flatMap.mp he
      split at mem
      · exact of_decide_eq_true (List.mem_filter.mp mem).2
      · contradiction
    obtain ⟨ev,mem,eq⟩ := List.mem_map.mp (h (List.mem_map.mpr ⟨e,he,rfl⟩))
    exact ⟨ev,mem,delivery_of_key term eq.symm⟩
  · intro h k hk
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
    obtain ⟨ev,mem,matched⟩ := h e he
    exact List.mem_map.mpr ⟨ev,mem,(key_of_delivery matched).symm⟩

/-- A check on the observation predicates only. This is not asserted
to be an executable trace of two identical successful spends. -/
theorem coverage_without_order (tx : ObservedTransaction13) (e : Execution21)
    (ev : VisibleCall) (h : committedTerminals pool [tx] = [e,e])
    (ok : delivered pool e ev) :
    receiptCoverage pool [tx] [ev] ∧ ¬ receiptOrder pool [tx] [ev] := by
  constructor
  · apply (receiptCoverage_iff _ _).mpr
    rw [h]
    intro root mem
    have same : root = e := by simpa using mem
    subst root
    exact ⟨ev,List.mem_singleton_self _,ok⟩
  · intro ordered
    have le := List.Sublist.length_le ordered
    simp [h] at le

#print axioms receiptCoverage_iff
#print axioms coverage_without_order
end AspisE2E.PortH.RuntimeNP
