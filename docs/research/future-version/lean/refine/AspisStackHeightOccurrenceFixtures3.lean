import contracts.RuntimeStackHeight_stackHeightAt
import AspisStackHeightOccurrenceCheck3

namespace AspisRefine.BorrowFix3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisContracts.RuntimeStackHeight

/-- Structural tree fixture: the outer successful invocation catches a failed
nested Pool attempt. No opaque processor success or compiler fidelity assumed. -/
theorem top_nested_satisfier3
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (state : PhysicalAccountState) (top nested : Usize) (different : top ≠ nested) :
    let child := Execution21.call ix infos [] state state false (.atom state state)
    let root := Execution21.call ix infos [] state state true child
    let calls := [root,child]
    let observe := fun n => Result.ok (if n = 0 then top else nested)
    ReachedInvocation calls 0 ix infos root ∧
      ReachedInvocation calls 1 ix infos child ∧ root.RootSuccess ∧
      child.post = child.pre ∧
      stackHeightAt observe calls 0 ix infos root top ∧
      stackHeightAt observe calls 1 ix infos child nested ∧ observe 0 ≠ observe 1 := by
  refine ⟨⟨rfl,⟨[],state,state,true,_,rfl⟩⟩,
    ⟨rfl,⟨[],state,state,false,_,rfl⟩⟩,rfl,rfl,?_,?_,?_⟩
  · intro _; rfl
  · intro _; rfl
  · simpa using different

theorem height_violator3
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (state : PhysicalAccountState) (top nested : Usize) (different : top ≠ nested) :
    let root := Execution21.call ix infos [] state state false (.atom state state)
    ¬ stackHeightAt (fun _ => .ok top) [root] 0 ix infos root nested := by
  dsimp only
  intro row
  exact different (Result.ok_injective (row ⟨rfl,⟨[],state,state,false,_,rfl⟩⟩))

/-- Caller/source obligation; NOT the runtime height row. Applying this to
both top and nested observations of one pure emission is impossible. -/
def EmittedHeightAt3 (observe : Nat → Result Usize) (n : Nat) : Prop :=
  observe n = processor.runtime_stack_height_v1

theorem equal_pure_heights3 (observe : Nat → Result Usize) (n m : Nat)
    (first : EmittedHeightAt3 observe n) (second : EmittedHeightAt3 observe m) :
    observe n = observe m := first.trans second.symm

theorem height_pure_link_stop3 (observe : Nat → Result Usize)
    (calls : List Execution21) (n m : Nat) (a b : Execution21)
    (ix iy : solana_instruction.Instruction)
    (infos others : Slice solana_account_info.AccountInfo) (top nested : Usize)
    (different : top ≠ nested)
    (first : stackHeightAt observe calls n ix infos a top)
    (second : stackHeightAt observe calls m iy others b nested)
    (reachFirst : ReachedInvocation calls n ix infos a)
    (reachSecond : ReachedInvocation calls m iy others b)
    (linkFirst : EmittedHeightAt3 observe n) (linkSecond : EmittedHeightAt3 observe m) : False := by
  exact different (Result.ok_injective
    ((first reachFirst).symm.trans ((equal_pure_heights3 observe n m linkFirst linkSecond).trans
      (second reachSecond))))

#print axioms top_nested_satisfier3
#print axioms height_violator3
#print axioms equal_pure_heights3
#print axioms height_pure_link_stop3
end AspisRefine.BorrowFix3
