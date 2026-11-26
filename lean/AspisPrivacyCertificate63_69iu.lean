import AspisPrivacyCertificate63_69ih
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Pure recognition of the original leaf/internal labels. -/
def ForestLabel69 : Site33 → Prop
  | .leaf _ _ | .internal _ _ => True
  | _ => False

theorem forest_site_label69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    ForestLabel69 (forestPointSite36s p).2 := by
  simp only [forestPointSite36s,treeSite33]
  split_ifs <;> trivial

/-- Every actual forest-labelled native read has its exact original
forest point. All family and domain attachments are supplied internally. -/
theorem native_forest_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (forest_added : ForestLabel69 (callSite36s e.1.1).2) :
    ∃ p : ForestPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma),
      forestPointSite36s p = callSite36s e.1.1 ∧ forestPointAddress36s p = e.1.2 := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,ps,_⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    rw [← ps] at forest_added
    cases p <;> exact False.elim forest_added
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,ps,pa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      rw [← ps] at forest_added
      cases p with
      | forest p => exact ⟨p,ps,pa⟩
      | start p => exact False.elim forest_added
      | row p i ib phase => exact False.elim forest_added
    · obtain ⟨p,ps,_⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      rw [← ps] at forest_added
      exact False.elim forest_added
    · obtain ⟨p,ps,pa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      rw [← ps] at forest_added
      cases p with
      | tree p => exact ⟨p,ps,pa⟩
      | start p => exact False.elim forest_added
      | salt p => cases p <;> exact False.elim forest_added
      | tail p =>
        cases p with
        | row p => exact False.elim forest_added
        | rho p => exact False.elim forest_added
        | query p => cases p <;> exact False.elim forest_added
#print axioms forest_site_label69
#print axioms native_forest_point69
end PTOP.AspisPrivacyCertificate62
