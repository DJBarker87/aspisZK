import AspisDepositLayer1Statement26

/-! Round 26. Compiled counterexample, CONTINUE rule. The adopted
RuntimeCpi METAS-form unpassed-account clause at a System call (the pre and
post state of the whole call) does NOT imply the physical clause Frames4 for
the vault, because Frames4 descends into the body of a successful non-Token
call and requires every direct write there to preserve the vault data. A
System call whose body writes the vault and then restores it satisfies the
adopted clause and violates Frames4. The candidate row S (SystemBodies26)
excludes exactly this tree. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix26
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable

def emptyInfos26 : Slice solana_account_info.AccountInfo := Slice.from [] (by scalar_tac)

def noMetaCall26 (program : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  { program_id := program, accounts := ⟨Slice.from [] (by scalar_tac)⟩, data := ⟨Slice.from [] (by scalar_tac)⟩ }

/-- Entry call (Pool) containing one successful System child whose body writes
the vault data away and back. -/
def gapTree26 (pool system : solana_pubkey.Pubkey) (b b' : PhysicalAccountState) : Execution21 :=
  .call (noMetaCall26 pool) emptyInfos26 [] b b true
    (.call (noMetaCall26 system) emptyInfos26 [] b b true (.seq (.atom b b') (.atom b' b)))

theorem metas_clause_not_frames26 (pool token system vault : solana_pubkey.Pubkey)
    (b b' : PhysicalAccountState)
    (hpt : pool ≠ token) (hst : system ≠ token) (hsp : system ≠ pool)
    (changes : (b' vault).copied_data ≠ (b vault).copied_data) :
    CpiFrames26 (gapTree26 pool system b b') ∧ ¬ Frames4 pool token vault [] (gapTree26 pool system b b') := by
  constructor
  · intro reached key unpassed
    simp [Execution21.post, Execution21.pre]
  · intro frames
    dsimp only [gapTree26] at frames
    unfold Frames4 at frames
    have h1 := frames rfl hpt (fun _ => rfl)
    have h2 := h1 rfl hst (fun h => absurd h hsp)
    exact changes h2.1

/-- With the candidate row S the same tree is excluded. -/
theorem gap_tree_violates_S26 (pool token system vault : solana_pubkey.Pubkey)
    (b b' : PhysicalAccountState)
    (changes : (b' vault).copied_data ≠ (b vault).copied_data) :
    ¬ SystemBodies26 system (gapTree26 pool system b b') := by
  intro s
  simp only [gapTree26, SystemBodies26, SysBodies26] at s
  have atomsFrame := (s rfl trivial).2.2
  have first := atomsFrame.1 vault (by
      intro m hm
      have e : (noMetaCall26 system).accounts.val = [] := rfl
      rw [e] at hm
      exact absurd hm List.not_mem_nil)
  exact changes (congrArg (fun x => x.copied_data) first)

#print axioms metas_clause_not_frames26
#print axioms gap_tree_violates_S26
end AspisRefine.BorrowFix26
end
