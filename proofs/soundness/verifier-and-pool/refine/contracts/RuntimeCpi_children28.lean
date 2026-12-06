import AspisPoolTerminalLog28
import AspisValidatorAttributionGap24

/- Proposed owner contract only. NOT adopted. The Pool runtime log does not
include the separate verifier-host CPI; equality to ALL immediate children
therefore requires extending the instrumentation before real-runtime adoption.
No per-CPI physical effect is asserted by this file. -/
namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

def CallRecord.instruction {R : Type} : CallRecord R → solana_instruction.Instruction
  | .invoke _ _ ix _ _ => ix
  | .invoke_signed _ _ ix _ _ _ => ix
  | .invoke_copy_v1 _ _ ix _ _ _ => ix
  | .invoke_copy_two_v1 _ _ ix _ _ _ _ => ix
  | .invoke_signed_copy_v1 _ _ ix _ _ _ _ => ix
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix _ _ _ _ _ => ix
  | .invoke_signed_copy_two_v1 _ _ ix _ _ _ _ _ => ix

def CallRecord.infos {R : Type} : CallRecord R → Slice solana_account_info.AccountInfo
  | .invoke _ _ _ infos _ => infos
  | .invoke_signed _ _ _ infos _ _ => infos
  | .invoke_copy_v1 _ _ _ infos _ _ => infos
  | .invoke_copy_two_v1 _ _ _ infos _ _ _ => infos
  | .invoke_signed_copy_v1 _ _ _ infos _ _ _ => infos
  | .invoke_signed_copy_owner_and_account_v1 _ _ _ infos _ _ _ _ => infos
  | .invoke_signed_copy_two_v1 _ _ _ infos _ _ _ _ => infos

def CallRecord.succeeded {R : Type} : CallRecord R → Bool
  | .invoke _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false
  | .invoke_signed _ _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false
  | .invoke_copy_v1 _ _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false
  | .invoke_copy_two_v1 _ _ _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false
  | .invoke_signed_copy_v1 _ _ _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false
  | .invoke_signed_copy_owner_and_account_v1 _ _ _ _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false
  | .invoke_signed_copy_two_v1 _ _ _ _ _ _ _ answer => match answer with | .Ok _ => true | .Err _ => false

/-- Supplied per-invocation frame DATA. This carries no assertion of validity,
physical effects, endpoint threading, seed-derived privilege or log equality. -/
structure FrameData where
  signers : List solana_pubkey.Pubkey
  before : PhysicalAccountState
  after : PhysicalAccountState
  body : Execution21

def frameCall {R : Type} (frames : CallRecord R → FrameData) (c : CallRecord R) : Execution21 :=
  let f := frames c
  .call c.instruction c.infos f.signers f.before f.after c.succeeded f.body

def bodyOfLog {R : Type} (empty : PhysicalAccountState) (frames : CallRecord R → FrameData) :
    List (CallRecord R) → Execution21
  | [] => .atom empty empty
  | c :: cs => .seq (frameCall frames c) (bodyOfLog empty frames cs)

theorem bodyOfLog_children {R : Type} (empty : PhysicalAccountState)
    (frames : CallRecord R → FrameData) (log : List (CallRecord R)) :
    directCalls22 (bodyOfLog empty frames log) = log.map (frameCall frames) := by
  induction log with
  | nil => rfl
  | cons c cs ih => simp only [bodyOfLog,directCalls22,frameCall,ih,List.map_cons,List.singleton_append]

def rootChildren : Execution21 → List Execution21
  | .call _ _ _ _ _ _ body => directCalls22 body
  | _ => []

end AspisRefine.Pool.Logged28
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.Logged28 AspisRefine.Payment

/-- ONE proposed runtime row with the source run as an argument. On each
returned source evaluation the validator root's immediate children equal the
computed Pool runtime log's framed invoke records, in order. Frames are data
from the separately adopted per-call boundaries. NOT a claim that this row is
true of the current incomplete (Pool-only) instrumentation. -/
def _root_.AspisContracts.RuntimeCpi.children28 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (frames : CallRecord R → FrameData) (root : Execution21) : Prop :=
  ∀ answer after log,
    pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (runtime,[]) = .ok (answer,(after,log)) →
    rootChildren root = log.map (frameCall frames)

end AspisX2
namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- A synthetic satisfier, not a validator-validity claim. -/
theorem children28_satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (frames : CallRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (answer,(s,log))) :
    AspisContracts.RuntimeCpi.children28 inst program accounts data slot rent r frames
      (.call ix accounts signers empty empty true (bodyOfLog empty frames log)) := by
  intro answer' after' log' h'
  have he := Result.ok_injective (h.symm.trans h')
  have hl := congrArg (fun x => x.2.2) he
  dsimp only at hl
  subst log'
  exact bodyOfLog_children empty frames log

/-- The exact erased root of realised_without_cpi24 is a violator whenever
the computed log is nonempty. No occurrence25 hypothesis is used. -/
theorem children28_erased_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (frames : CallRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (answer,(s,log))) (nonempty : log ≠ []) :
    ¬ AspisContracts.RuntimeCpi.children28 inst program accounts data slot rent r frames
      (erasedRoot24 ix accounts signers empty) := by
  intro row
  have he := row answer s log h
  have hl := congrArg List.length he
  simp only [rootChildren,erasedRoot24,directCalls22,List.length_nil,List.length_map] at hl
  exact nonempty (List.length_eq_zero_iff.mp hl.symm)

/-- Present settlement plans make the computed final log nonempty; absence is
handled separately by settlement_none and is not silently ruled out. -/
theorem present_settlement_nonempty {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (h : SettlementLog inst initial final (some (.Spl plan))) : final.2 ≠ [] := by
  obtain ⟨infos,bytes,v,d,_,hl⟩ := h
  rw [hl]
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

#print axioms bodyOfLog_children
#print axioms AspisContracts.RuntimeCpi.children28
#print axioms children28_satisfier
#print axioms children28_erased_violator
#print axioms present_settlement_nonempty
end AspisRefine.Pool.Logged28
