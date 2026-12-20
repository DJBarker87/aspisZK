import E2EHarvestNativeSelected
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


open AspisE2E.F16BoundCorollary.PortS (answer answer_ok)
variable {pool : solana_pubkey.Pubkey} {e : Execution21} {stream : List VisibleCall}

/-- Read the outcome of a designated ABI event, including failure. The
request check uses neither the outcome nor any private syscall history. -/
def abiStatus (key : Option ReceiptKey) : Option VisibleCall → Bool
  | none => false
  | some ⟨.direct _ _,_⟩ => false
  | some ⟨.terminal c,r,_⟩ =>
    if key = some (c.inst,c.pool,c.accounts,c.data,c.initial) then
      match answer r with
      | some ((.Ok (),_,_),_) => true
      | _ => false
    else false

/-- Preserve the invocation tree. Supply the terminal's status bit from
the selected public event. No change to other instructions. -/
def recordRoot (pool : solana_pubkey.Pubkey) (stream : List VisibleCall)
    (index : Execution21 → Nat) (e : Execution21) : Execution21 :=
  if terminalRoot pool e then
    match e with
    | .call ix infos sg b a _ body =>
      .call ix infos sg b a (abiStatus (rootKey pool e) stream[index e]?) body
    | _ => e
  else e

theorem abiStatus_delivery (term : terminalRoot pool e) {ev : VisibleCall} :
    abiStatus (rootKey pool e) (some ev) = true ↔ delivered pool e ev := by
  constructor
  · intro ok
    apply delivery_of_key term
    rcases ev with ⟨c,r,own⟩
    cases c with
    | direct => contradiction
    | terminal c =>
      simp only [abiStatus] at ok
      split at ok
      · rename_i key
        simp only [returnKey]
        split at ok
        · rename_i out h
          rw [h]
          exact key
        · contradiction
      · contradiction
  · intro h
    cases e with
    | call ix infos sg b a ok body =>
      obtain ⟨slot,rent,out,own,rfl⟩ := h
      simp only [abiStatus,rootKey,terminalInput,ite_true,answer_ok]
    | _ => contradiction

theorem recordRoot_term (index : Execution21 → Nat) :
    terminalRoot pool (recordRoot pool stream index e) ↔ terminalRoot pool e := by
  unfold recordRoot
  split
  · cases e <;> exact Iff.rfl
  · exact Iff.rfl

theorem delivered_of_recordRoot (index : Execution21 → Nat)
    (term : terminalRoot pool (recordRoot pool stream index e))
    (ok : (recordRoot pool stream index e).RootSuccess) :
    ∃ ev ∈ stream, delivered pool (recordRoot pool stream index e) ev := by
  have tag := (recordRoot_term index).mp term
  unfold recordRoot at ok ⊢
  rw [if_pos tag] at ok ⊢
  cases e with
  | call ix infos sg b a flag body =>
    change abiStatus (rootKey pool (.call ix infos sg b a flag body)) stream[index (.call ix infos sg b a flag body)]? = true at ok
    cases h : stream[index (.call ix infos sg b a flag body)]? with
    | none => rw [h] at ok; contradiction
    | some ev =>
      rw [h] at ok
      exact ⟨ev,List.mem_of_getElem? h,(abiStatus_delivery tag).mp ok⟩
  | _ => contradiction

#print axioms abiStatus_delivery
#print axioms recordRoot_term
#print axioms delivered_of_recordRoot

end AspisE2E.PortH.RuntimeNP
