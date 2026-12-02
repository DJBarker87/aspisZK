import AspisPrivacyCertificate63_69ja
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
/-- Pure recognition of original prefix semantic labels. -/
def PrefixSemanticLabel69 : Site33 → Prop
  | .semantic row _ => row < 15
  | _ => False

/-- The original prefix row bound recognizes its semantic label. -/
theorem prefix_semantic_site_label69 (attempt row : Nat) (phase : Fin 3) (prefix_added : row < 15) :
    PrefixSemanticLabel69 (attempt,Site33.semantic row phase.val).2 := prefix_added

/-- Every actual prefix-semantic-labelled native read has its exact original
prefix semantic row point. All family and domain attachments are supplied internally. -/
theorem native_prefix_semantic_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (row_added : PrefixSemanticLabel69 (callSite36s e.1.1).2) :
    ∃ p : SemanticRail36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma),
      ∃ row, ∃ (rb : row < p.cap), ∃ phase : Fin 3,
      row < 15 ∧ (p.attempt,Site33.semantic row phase.val) = callSite36s e.1.1 ∧
      rawPhase36s (sourceHash35 s store cut tape sigma) (semanticAbsorb36s p row) phase = e.1.2 := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,ps,_⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    rw [← ps] at row_added
    cases p <;> exact False.elim row_added
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,ps,pa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      rw [← ps] at row_added
      cases p with
      | forest p =>
          simp only [prefixPointSite36s,openingSlotSite36s,forestPointSite36s,treeSite33] at row_added
          split_ifs at row_added <;> exact False.elim row_added
      | start p => exact False.elim row_added
      | row p i ib phase => exact ⟨p,i,ib,phase,row_added,ps,pa⟩
    · obtain ⟨p,ps,_⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      rw [← ps] at row_added
      change 15+p.row < 15 at row_added
      omega
    · obtain ⟨p,ps,pa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      rw [← ps] at row_added
      cases p with
      | tree p =>
          simp only [prefixPointSite36s,openingSlotSite36s,forestPointSite36s,treeSite33] at row_added
          split_ifs at row_added <;> exact False.elim row_added
      | start p => exact False.elim row_added
      | salt p => cases p <;> exact False.elim row_added
      | tail p =>
        cases p with
        | row p => exact False.elim row_added
        | rho p => exact False.elim row_added
        | query p => cases p <;> exact False.elim row_added
#print axioms prefix_semantic_site_label69
#print axioms native_prefix_semantic_point69
end PTOP.AspisPrivacyCertificate62
