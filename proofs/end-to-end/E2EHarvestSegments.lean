import E2EHarvestVisibleCampaign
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

/-- Failed transactions keep their visible segment and physical attempts. -/
def segmentOK (system pool : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (segment : List VisibleCall) : Prop :=
  t.1.committed = true →
    (∃ payer balance nonce, (t.1.before payer).copied_owner = system ∧
      t.1.entry = FeeRollback43 t.1.before payer balance nonce) ∧
    ∃ perRoot : List (List VisibleCall), perRoot.flatten = segment ∧
      List.Forall₂ (fun e calls => terminalRoot pool e → ∃ c ∈ calls, delivered pool e c)
        t.1.instructions perRoot

private theorem select_success {roots : List Execution21} {segments : List (List VisibleCall)}
    (h : List.Forall₂ (fun e calls => terminalRoot pool e → ∃ c ∈ calls, delivered pool e c)
      roots segments) :
    ∃ picked, List.Sublist picked segments.flatten ∧
      List.Forall₂ (delivered pool) (roots.filter (fun e => decide (terminalRoot pool e))) picked := by
  induction h with
  | nil => exact ⟨[], List.Sublist.slnil, .nil⟩
  | @cons x y xs ys head tail ih =>
    obtain ⟨picked, sub, matched⟩ := ih
    rw [List.flatten_cons, List.filter_cons]
    split
    · rename_i yes
      obtain ⟨event, hm, he⟩ := head (of_decide_eq_true yes)
      have one : List.Sublist [event] y := List.singleton_sublist.mpr hm
      exact ⟨event :: picked, one.append sub, .cons he matched⟩
    · exact ⟨picked, (List.nil_sublist y).append sub, matched⟩

private theorem pair_append {a b : List Execution21} {x y : List VisibleCall}
    (ab : List.Forall₂ (delivered pool) a x) (cd : List.Forall₂ (delivered pool) b y) :
    List.Forall₂ (delivered pool) (a ++ b) (x ++ y) := by
  induction ab with
  | nil => exact cd
  | cons h _ ih => exact .cons h ih

theorem segment_history {system : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {segments : List (List VisibleCall)}
    (h : List.Forall₂ (segmentOK system pool) ts segments) :
    (∀ t ∈ ts, t.1.committed = true → feeImage system t) ∧
    orderedDelivery pool ts segments.flatten ∧
    (observedPoolAttempts pool ts).length =
      (ts.map (fun t => (verifierAttempts pool t.1).length)).sum := by
  induction h with
  | nil => exact ⟨by simp, ⟨[], .slnil, .nil⟩, rfl⟩
  | @cons t segment ts segments head tail ih =>
    obtain ⟨fees, ⟨rest, sub, matched⟩, count⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro tx member hc
      rcases List.mem_cons.mp member with rfl | hm
      · obtain ⟨payer, balance, nonce, owner, update⟩ := (head hc).1
        exact feeImage_of_update payer balance nonce owner update
      · exact fees _ hm hc
    · unfold committedTerminals at matched
      unfold orderedDelivery committedTerminals
      simp only [List.flatMap_cons, List.flatten_cons]
      split
      · rename_i hc
        obtain ⟨perRoot, eq, paired⟩ := (head hc).2
        obtain ⟨picked, before, done⟩ := select_success paired
        rw [eq] at before
        exact ⟨picked ++ rest, before.append sub, pair_append done matched⟩
      · exact ⟨rest, (List.nil_sublist segment).append sub, matched⟩
    · simp only [observedPoolAttempts, List.flatMap_cons, List.length_append, List.map_cons,
        List.sum_cons, verifierAttempts] at count ⊢
      rw [count]

#print axioms segment_history
end AspisE2E.PortH.RuntimeNP
