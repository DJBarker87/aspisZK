import AspisRolloverWitness30
import AspisRolloverStatement30

/-! Round 30. The only decomposition of the witness root whose prefix has the
shape of System calls is the single System call: the entry body is the System
call, the Token call and two writes, and the Token call is not a System call
(`system ≠ token`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix14 AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

theorem tokenCall_program30 (c : Ctx30) : (Plan14 c.token c.V).instruction.program_id = c.token := rfl

theorem sys_eq30 (system : solana_pubkey.Pubkey) (c : Ctx30) (systemToken : system ≠ c.token)
    (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState) (sys : List Execution21)
    (tok rest : Execution21)
    (hroot : RolloverRoot30 c = .call entryIx (Entry26 (layout26 .rollover) c.a) [] b w2 true (Body26 sys tok rest))
    (hshape : PrefixShape26 system (c.a 9) (c.a 3) (SystemInfos26 (layout26 .rollover) c.a)
      .CreateOrAllocateSystemOwned sys) :
    sys = [sysCall30 c] := by
  unfold RolloverRoot30 at hroot
  have hbody := (Execution21.call.inj hroot).2.2.2.2.2.2
  unfold Body26 at hbody
  clear hroot
  revert hbody hshape
  induction sys using List.rec with
  | nil =>
    intro hshape hbody
    exfalso
    have := hshape.1
    simp at this
  | cons p ps _ =>
    intro hshape hbody
    cases ps with
    | nil =>
      simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at hbody
      have hp := hbody.1
      simp [← hp]
    | cons p2 ps2 =>
      exfalso
      simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at hbody
      have hp2 := hbody.2.1
      obtain ⟨-,all⟩ := hshape
      obtain ⟨ix,signers,b0,c0,body0,hq,program,-⟩ := all p2 (by simp)
      rw [← hp2] at hq
      simp only [tokenCall30,Execution21.call.injEq] at hq
      obtain ⟨hix,-⟩ := hq
      rw [← hix,tokenCall_program30] at program
      exact systemToken program.symm

#print axioms sys_eq30
end AspisRefine.BorrowFix30
end
