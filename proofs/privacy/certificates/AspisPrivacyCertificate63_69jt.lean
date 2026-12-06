import AspisPrivacyCertificate63_69iz
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Symbolic provenance at the first original arithmetic row. -/
theorem row_chain_head_before69 (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State)
    (rows : List Row4) (chain_added : RowChain35 x H row state rows) (z : Row4)
    (read_added : rows[0]? = some z) : z.before = state := by
  cases chain_added with
  | nil => simp at read_added
  | cons row state tag payload tail next =>
    have same_added := Option.some.inj read_added
    subst z
    rfl

/-- Symbolic provenance between consecutive original arithmetic rows,
including early cut prefixes. No hash injectivity or execution success is
required, and no concrete recurrence is normalized. -/
theorem row_chain_next_before69 (x : AspisRR.Public) (H : Hash) (row : Nat) (state : State)
    (rows : List Row4) (chain_added : RowChain35 x H row state rows) (n : Nat) (z : Row4)
    (read_added : rows[n+1]? = some z) :
    ∃ w, rows[n]? = some w ∧ z.before = w.advanced := by
  induction chain_added generalizing n with
  | nil => simp at read_added
  | cons row state tag payload tail next ih =>
    cases n with
    | zero =>
      refine ⟨_,rfl,?_⟩
      exact row_chain_head_before69 x H (row+1) _ tail next z read_added
    | succ n =>
      obtain ⟨w,read_w_added,before_added⟩ := ih n (by
        simpa only [List.getElem?_cons_succ] using read_added)
      exact ⟨w,by simpa only [List.getElem?_cons_succ] using read_w_added,before_added⟩
#print axioms row_chain_head_before69
#print axioms row_chain_next_before69
end PTOP.AspisPrivacyCertificate62
