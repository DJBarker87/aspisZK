import AspisSettlementPayout22

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.AttemptedCalls

open AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- Preorder of reached calls including the descendants of a failed call.
Commit and success bits specify account effects, while reachability comes
from the invocation tree. -/
def inOrder : Execution21 → List Execution21
  | .atom _ _ => []
  | .seq first second => inOrder first ++ inOrder second
  | call@(.call _ _ _ _ _ _ body) => call :: inOrder body

def atProgram (program : solana_pubkey.Pubkey) : Execution21 → Bool
  | .call ix _ _ _ _ _ _ => decide (ix.program_id = program)
  | _ => false

def verifierAttempts (program : solana_pubkey.Pubkey) (tx : Transaction21) : List Execution21 :=
  (tx.instructions.flatMap inOrder).filter (atProgram program)

theorem direct_sublist (body : Execution21) : (directCalls22 body).Sublist (inOrder body) := by
  induction body with
  | atom => exact List.Sublist.slnil
  | seq _ _ first second => exact first.append second
  | call _ _ _ _ _ _ _ _ => exact (List.nil_sublist _).cons_cons _

private theorem root_sublist {roots : List Execution21} (root : Execution21) (member : root ∈ roots) :
    (inOrder root).Sublist (roots.flatMap inOrder) := by
  induction roots with
  | nil => simp at member
  | cons head rest ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp member with rfl | elsewhere
    · exact List.sublist_append_left _ _
    · exact (ih elsewhere).trans (List.sublist_append_right _ _)

/-- Every immediate verifier occurrence in a failed root remains in the
transaction's preorder of reached verifier calls. Sublist preserves order
and multiplicity, even when two children have equal observations. -/
theorem failed_root_keeps_verifier_children (program : solana_pubkey.Pubkey)
    (tx : Transaction21)
    (ix : solana_instruction.Instruction) (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (entry tentative : PhysicalAccountState)
    (body : Execution21)
    (member : Execution21.call ix infos signers entry tentative false body ∈ tx.instructions) :
    (Execution21.call ix infos signers entry tentative false body).post = entry ∧
    ((directCalls22 body).filter (atProgram program)).Sublist (verifierAttempts program tx) := by
  refine ⟨rfl, ?_⟩
  have raw := (direct_sublist body).trans
    ((List.sublist_cons_self _ _).trans (root_sublist _ member))
  exact raw.filter _

/-- A scoped failed root with two equal verifier child occurrences has a
two-call allowance. Rollback restores the supplied entry snapshot while
the full attempted call list remains available for accounting. -/
theorem failed_duplicate_verifier_fixture
    (outer verifier : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (entry tentative : PhysicalAccountState) (distinct : outer.program_id ≠ verifier.program_id) :
    let child := Execution21.call verifier infos [] entry entry false (.atom entry entry)
    let root := Execution21.call outer infos [] entry tentative false (.seq child child)
    let tx : Transaction21 := ⟨[root], entry, entry, entry, entry, false⟩
    tx.after = entry ∧ verifierAttempts verifier.program_id tx = [child, child] ∧
      1585 * (verifierAttempts verifier.program_id tx).length = 3170 := by
  dsimp only
  simp [Transaction21.after, verifierAttempts, inOrder, atProgram, distinct]

#print axioms direct_sublist
#print axioms failed_root_keeps_verifier_children
#print axioms failed_duplicate_verifier_fixture

end AspisE2E.PortH.Night.AttemptedCalls
