import AspisCombinedLog30
import contracts.RuntimeCpi_children28

/- Restatement of proposed row RuntimeCpi_children28 against the complete
computed log. NOT adopted. Direct WRITE entries do not consume a CPI child.
No physical effects, persistence bridge or validity of supplied frames follows. -/
namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Logged28

abbrev InvokeRecord (R : Type) := Sum (CallRecord R) (VerifierRecord Unit)

def Entry.invocation {R : Type} : Entry R → Option (InvokeRecord R)
  | .pool c => some (.inl c)
  | .verifier c => some (.inr c)
  | .WRITE _ _ _ _ _ => none

def invokes {R : Type} (log : List (Entry R)) : List (InvokeRecord R) := log.filterMap Entry.invocation

def frameInvoke {R : Type} (frames : InvokeRecord R → FrameData) (c : InvokeRecord R) : Execution21 :=
  let f := frames c
  match c with
  | .inl p => .call p.instruction p.infos f.signers f.before f.after p.succeeded f.body
  | .inr (.invoke_for_return_data _ _ ix infos answer) =>
    .call ix infos f.signers f.before f.after
      (match answer with | .Ok _ => true | .Err _ => false) f.body

def invokeBody {R : Type} (empty : PhysicalAccountState) (frames : InvokeRecord R → FrameData) :
    List (InvokeRecord R) → Execution21
  | [] => .atom empty empty
  | c :: cs => .seq (frameInvoke frames c) (invokeBody empty frames cs)

theorem invokeBody_children {R : Type} (empty : PhysicalAccountState)
    (frames : InvokeRecord R → FrameData) (calls : List (InvokeRecord R)) :
    directCalls22 (invokeBody empty frames calls) = calls.map (frameInvoke frames) := by
  induction calls with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | inl p => simp only [invokeBody,directCalls22,frameInvoke,ih,List.map_cons,List.singleton_append]
    | inr v => cases v; simp only [invokeBody,directCalls22,frameInvoke,ih,List.map_cons,List.singleton_append]

end AspisRefine.Pool.Combined30
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.Combined30 AspisRefine.Pool.Logged28 AspisRefine.Payment

/-- RuntimeCpi_children28, restated over the combined computed log. An owner
proposal only; frames are independently supplied data, with no assumed validity. -/
def _root_.AspisContracts.RuntimeCpi.children28Combined30 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (frames : InvokeRecord R → FrameData) (root : Execution21) : Prop :=
  ∀ answer after log,
    run inst program accounts data slot rent runtime [] = .ok ((answer,after),log) →
    rootChildren root = (invokes log).map (frameInvoke frames)

end AspisX2
namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Logged28

theorem combined_children_satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (Entry R))
    (frames : InvokeRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((answer,s),log)) :
    AspisContracts.RuntimeCpi.children28Combined30 inst program accounts data slot rent r frames
      (.call ix accounts signers empty empty true (invokeBody empty frames (invokes log))) := by
  intro a' s' log' h'
  have he := Result.ok_injective (h.symm.trans h')
  have hl := congrArg Prod.snd he
  dsimp only at hl
  subst log'
  exact invokeBody_children empty frames (invokes log)

/-- Every successful branch, including a private transfer, has a verifier CPI. -/
theorem successful_invokes_nonempty {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) : invokes log ≠ [] := by
  obtain ⟨pre,post,ix,infos,p,d,writes,_,hl,_⟩ := combined_log_exact inst program accounts data slot rent r s log h
  rw [hl]
  simp only [invokes,List.filterMap_append,List.filterMap_cons,Entry.invocation,
    List.filterMap_nil,Option.map_some]
  apply List.append_ne_nil_of_left_ne_nil
  apply List.append_ne_nil_of_left_ne_nil
  apply List.append_ne_nil_of_right_ne_nil
  exact List.cons_ne_nil _ _

theorem successful_erased_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry R))
    (frames : InvokeRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    ¬ AspisContracts.RuntimeCpi.children28Combined30 inst program accounts data slot rent r frames
      (erasedRoot24 ix accounts signers empty) := by
  intro row
  have he := row (.Ok ()) s log h
  have hl := congrArg List.length he
  simp only [rootChildren,erasedRoot24,directCalls22,List.length_nil,List.length_map] at hl
  exact successful_invokes_nonempty inst program accounts data slot rent r s log h
    (List.length_eq_zero_iff.mp hl.symm)

#print axioms invokeBody_children
#print axioms AspisContracts.RuntimeCpi.children28Combined30
#print axioms combined_children_satisfier
#print axioms successful_invokes_nonempty
#print axioms successful_erased_violator
end AspisRefine.Pool.Combined30
