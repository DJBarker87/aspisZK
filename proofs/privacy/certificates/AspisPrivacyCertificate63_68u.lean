import AspisPrivacyCertificate63_68t

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Pure constructor inversion: only the statement block has this site. -/
theorem statement_block68 (b : Block33) (i : Nat)
    (statement_added : site33 b i = .statement) : b = .statement := by
  cases b <;> simp only [site33,prefixSite33,openingSite33,saltSite33,treeSite33] at statement_added
  all_goals (repeat' split_ifs at statement_added) <;> simp_all

/-- A cache hit from the empty cache has an earlier chronological producer.
No freshness or collision assumption is involved. -/
theorem cached_earlier68 (rs : List (Bytes × State)) (i : Nat) (a : Bytes)
    (cached_added : cacheAfter67 (fun _ => none) (rs.take i) a ≠ none) :
    ∃ j b, j < i ∧ rs[j]? = some b ∧ b.1 = a := by
  rcases (cached_read_iff67 (fun _ => none) (rs.take i) a).1 cached_added with
      impossible_added | ⟨b,member_added,address_added⟩
  · exact False.elim (impossible_added rfl)
  · obtain ⟨j,bound_added,slot_added⟩ := List.mem_iff_getElem.mp member_added
    have bound_full_added : j < rs.length := by
      have h := bound_added
      simp only [List.length_take] at h
      omega
    have before_added : j < i := by
      have h := bound_added
      simp only [List.length_take] at h
      omega
    refine ⟨j,b,before_added,?_,address_added⟩
    rw [List.getElem?_eq_getElem bound_full_added]
    exact congrArg some (by simpa only [List.getElem_take] using slot_added)

#print axioms statement_block68
#print axioms cached_earlier68
end PTOP.AspisPrivacyCertificate62
