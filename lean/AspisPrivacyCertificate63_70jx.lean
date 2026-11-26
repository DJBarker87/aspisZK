import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70jq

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

/-- A symbolic row advance can feed only its original successor. The
abstract first-state exclusion is explicit and is owed at the native call site.
Only existing symbolic row-chain suppliers are used; no new induction. -/
theorem row_chain_advance_successor70 (x : AspisRR.Public) (H : Hash) (domain : Set Bytes)
    (injective_added : Set.InjOn H domain) (row : Nat) (sa sb : State) (a b : List Row4)
    (cha : RowChain35 x H row sa a) (chb : RowChain35 x H row sb b)
    (da : RowDomain35 x domain a) (db : RowDomain35 x domain b)
    (i j : Nat) (z w : Row4) (zi : a[i]? = some z) (wj : b[j]? = some w)
    (zb : z.row < 27) (bounds_added : ∀ q ∈ b, q.row < 27)
    (first_added : z.advanced ≠ sb) (equal_added : z.advanced = w.before) :
    sa = sb ∧ j = i+1 := by
  rcases row_chain_previousX x H row sb b chb j w wj with ⟨zero,first⟩ | ⟨prev,positive,slot,before⟩
  · exact False.elim (first_added (equal_added.trans first))
  · have memberA := List.mem_of_getElem? zi
    have memberB := List.mem_of_getElem? slot
    have az := row_chain_answers35 x H row sa a cha z memberA
    have bw := row_chain_answers35 x H row sb b chb prev memberB
    have phases := injective_added (da z memberA).2 (db prev memberB).2
      (az.2.2.symm.trans (equal_added.trans (before.trans bw.2.2)))
    have keys := row_chain_phase_keys35 x H domain injective_added row sa sb a b cha chb da db
      i (j-1) z prev zi slot zb (bounds_added prev memberB) true true phases
    exact ⟨keys.1,by omega⟩

/-- A symbolic row advance reaching a nonempty row-list endpoint identifies
its original last index and initial state. No concrete arithmetic is reduced. -/
theorem row_chain_advance_endpoint70 (x : AspisRR.Public) (H : Hash) (domain : Set Bytes)
    (injective_added : Set.InjOn H domain) (row : Nat) (sa sb : State) (a b : List Row4)
    (cha : RowChain35 x H row sa a) (chb : RowChain35 x H row sb b)
    (da : RowDomain35 x domain a) (db : RowDomain35 x domain b)
    (i : Nat) (z : Row4) (zi : a[i]? = some z) (zb : z.row < 27)
    (bounds_added : ∀ q ∈ b, q.row < 27) (nonempty_added : b ≠ [])
    (equal_added : z.advanced = rowEnd35 sb b) : sa = sb ∧ i+1 = b.length := by
  obtain ⟨w,slot,last⟩ := row_end_last70 sb b nonempty_added
  have memberA := List.mem_of_getElem? zi
  have memberB := List.mem_of_getElem? slot
  have az := row_chain_answers35 x H row sa a cha z memberA
  have bw := row_chain_answers35 x H row sb b chb w memberB
  have phases := injective_added (da z memberA).2 (db w memberB).2
    (az.2.2.symm.trans (equal_added.trans (last.trans bw.2.2)))
  have keys := row_chain_phase_keys35 x H domain injective_added row sa sb a b cha chb da db
    i (b.length-1) z w zi slot zb (bounds_added w memberB) true true phases
  have positive : 0 < b.length := List.length_pos_iff.mpr nonempty_added
  exact ⟨keys.1,by omega⟩

#print axioms row_chain_advance_successor70
#print axioms row_chain_advance_endpoint70
end PTOP.AspisPrivacyCertificate62
