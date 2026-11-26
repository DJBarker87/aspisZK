import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open AspisRR.Fixed
open PTOP.ComposeWidths35P
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The list endpoint is its literal last row. This uses the standard list
split and the already compiled append theorem, with no transcript induction. -/
theorem row_end_last70 (state : State) (rows : List Row4) (nonempty_added : rows ≠ []) :
    ∃ z, rows[rows.length-1]? = some z ∧ rowEnd35 state rows = z.advanced := by
  rcases List.eq_nil_or_concat rows with empty | ⟨before,z,eq⟩
  · exact False.elim (nonempty_added empty)
  · rw [List.concat_eq_append] at eq
    subst rows
    refine ⟨z,?_,?_⟩
    · simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
      rw [List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self,List.getElem?_cons_zero]
    · rw [rowEnd_append35]
      rfl

/-- The symbolic endpoint preimage retains the original indexed last row
and domain/answer attachments supplied by the existing row-chain theorem. -/
theorem row_chain_end_preimage70 (x : AspisRR.Public) (H : Hash) (domain : Set Bytes)
    (row : Nat) (state : State) (rows : List Row4)
    (chain_added : RowChain35 x H row state rows)
    (domain_added : RowDomain35 x domain rows) (nonempty_added : rows ≠ []) :
    ∃ z, rows[rows.length-1]? = some z ∧
      advanceInput z.absorbed ∈ domain ∧ rowEnd35 state rows = H (advanceInput z.absorbed) := by
  obtain ⟨z,slot,last⟩ := row_end_last70 state rows nonempty_added
  have member := List.mem_of_getElem? slot
  have answer := row_chain_answers35 x H row state rows chain_added z member
  exact ⟨z,slot,(domain_added z member).2,last.trans answer.2.2⟩

#print axioms row_end_last70
#print axioms row_chain_end_preimage70
end PTOP.AspisPrivacyCertificate62
