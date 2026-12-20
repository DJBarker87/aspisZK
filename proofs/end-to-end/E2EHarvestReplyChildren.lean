import E2EHarvestReplyProcess
import E2EPortHL5NightThread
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


open AspisE2E.PortH.G1 AspisE2E.PortH

open AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.InvocationEnv7.PortS



/-- One post-clear return-write history per immediate child. -/
structure ChildHistory where
  call : Execution21
  writes : ReturnWrites

def verifierEvent : Entry32 Unit → Option (VerifierRecord Unit)
  | .verifier c => some c
  | _ => none

def readsChild : VerifierRecord Unit → ChildHistory → Prop
  | .invoke_for_return_data _ _ ix infos answer, child =>
    ∃ signers before after body,
      child.call = .call ix infos signers before after
        (match answer with | .Ok _ => true | .Err _ => false) body ∧
      ∀ ret, answer = .Ok ret → observeWrites child.writes = ret

/-- Match verifier occurrences in order, leaving other children alone.
An error does not assert success of any setter. -/
def orderedReturns (dc : DataCells) (lc : LamportCells) (setter : Setter)
    (body : Execution21) (log : List (Entry32 Unit)) : Prop :=
  ∃ journal selected : List ChildHistory,
    journal.map ChildHistory.call = directCalls22 body ∧ List.Sublist selected journal ∧
    List.Forall₂ readsChild (log.filterMap verifierEvent) selected ∧
    ∀ (i : Nat) c, journal[i]? = some c → c ∈ selected →
      (directCalls22 body)[i]? = some c.call → ∀ ix infos sg b a nested,
      c.call = .call ix infos sg b a true nested →
      ∃ prior, wrapperWrites setter prior ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice =
        .ok (.Ok c.writes)

private theorem paired_history {events : List (VerifierRecord Unit)} {selected : List ChildHistory}
    {e : VerifierRecord Unit} (pairs : List.Forall₂ readsChild events selected) (member : e ∈ events) :
    ∃ c ∈ selected, readsChild e c := by
  induction pairs with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self .., head⟩
    obtain ⟨child, h, matched⟩ := ih later
    exact ⟨child, List.mem_cons_of_mem _ h, matched⟩

theorem observations_of_ordered_returns {setter : Setter} {body : Execution21}
    {log : List (Entry32 Unit)} (ordered : orderedReturns dc lc setter body log) :
    OnReplies log (ReplyObservation dc lc setter) := by
  obtain ⟨journal, selected, calls, sub, matchesLog, source⟩ := ordered
  intro ix infos ret member _
  have event : VerifierRecord.invoke_for_return_data () () ix infos (.Ok ret) ∈
      log.filterMap verifierEvent := List.mem_filterMap.mpr ⟨_, member, rfl⟩
  obtain ⟨child, hc, called⟩ := paired_history matchesLog event
  obtain ⟨sg,b,a,nested,eq,read⟩ := called
  obtain ⟨i, hi, hchild⟩ := List.mem_iff_getElem.mp (sub.subset hc)
  have atIndex := List.getElem?_eq_some_iff.mpr ⟨hi, hchild⟩
  have reached : (directCalls22 body)[i]? = some child.call := by
    rw [← calls, List.getElem?_map, atIndex]
    rfl
  obtain ⟨prior, wrapper⟩ := source i child atIndex hc reached ix infos sg b a nested eq
  exact ⟨prior, child.writes, wrapper, read ret rfl⟩

#print axioms observations_of_ordered_returns
end AspisE2E.PortH.RuntimeNP
