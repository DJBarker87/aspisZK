import E2EHarvestReceiptKeys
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

def receiptOrder (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (stream : List VisibleCall) : Prop :=
  ((committedTerminals pool ts).map (rootKey pool)).Sublist (stream.map returnKey)

private theorem split_head {X : Type} {x y : X} {xs ys : List X}
    (h : List.Sublist (x::xs) (y::ys)) :
    (x = y ∧ xs.Sublist ys) ∨ List.Sublist (x::xs) ys := by
  cases h with
  | cons _ sub => exact .inr sub
  | cons_cons _ sub => exact .inl ⟨rfl,sub⟩

private theorem lift_keys {es : List Execution21} {stream : List VisibleCall}
    (terms : ∀ e ∈ es, terminalRoot pool e)
    (sub : (es.map (rootKey pool)).Sublist (stream.map returnKey)) :
    ∃ picked, List.Sublist picked stream ∧ List.Forall₂ (delivered pool) es picked := by
  induction stream generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨[],.slnil,.nil⟩
    | cons => cases sub
  | cons x xs ih =>
    cases es with
    | nil => exact ⟨[],List.nil_sublist _,.nil⟩
    | cons e es =>
      simp only [List.map_cons] at sub
      rcases split_head sub with ⟨eq,tail⟩ | skip
      · obtain ⟨ys,le,paired⟩ := ih (fun v hv => terms v (List.mem_cons_of_mem _ hv)) tail
        exact ⟨x::ys,le.cons_cons _,.cons (delivery_of_key (terms _ List.mem_cons_self) eq) paired⟩
      · obtain ⟨ys,le,paired⟩ := ih terms skip
        exact ⟨ys,le.cons _,paired⟩

theorem receiptOrder_iff (ts : List ObservedTransaction13) (stream : List VisibleCall) :
    receiptOrder pool ts stream ↔ orderedDelivery pool ts stream := by
  constructor
  · apply lift_keys
    intro e he
    obtain ⟨t,_,mem⟩ := List.mem_flatMap.mp he
    split at mem
    · exact of_decide_eq_true (List.mem_filter.mp mem).2
    · contradiction
  rintro ⟨picked,sub,paired⟩
  have keys : ∀ {es : List Execution21} {cs : List VisibleCall}, List.Forall₂ (delivered pool) es cs →
      es.map (rootKey pool) = cs.map returnKey := by
    intro es cs h
    induction h with
    | nil => rfl
    | cons hd _ ih => simp only [List.map_cons,key_of_delivery hd,ih]
  unfold receiptOrder
  rw [keys paired]
  exact sub.map _

theorem receipt_of_segments {system : solana_pubkey.Pubkey} {ts : List ObservedTransaction13}
    {segments : List (List VisibleCall)} (h : List.Forall₂ (segmentOK system pool) ts segments) :
    receiptOrder pool ts segments.flatten ∧
      ∀ key t, t ∈ ts → t.1.committed = true → balanceFootprint system key t := by
  obtain ⟨fees,deliv,_⟩ := segment_history h
  exact ⟨(receiptOrder_iff _ _).mpr deliv,fun key t ht hc => footprint_of_feeImage key (fees t ht hc)⟩

#print axioms receiptOrder_iff
#print axioms receipt_of_segments
end AspisE2E.PortH.RuntimeNP
