import AspisPrivacyCertificate63_70gi
import AspisPrivacyCertificate63_70fo

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35




/-- An original start answer cannot equal a positive rail state. This
assembles the accepted kind exclusion without reducing a predecessor rail. -/
theorem start_positive_rail_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (root : Bytes) (A : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root A cap)
    (j : Nat) (positive_added : 0 < j) (bound_added : j ≤ cap) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠
      railBefore35 (sourceHash35 s store cut u sigma) root A j := by
  cases j with
  | zero => omega
  | succ j =>
    apply transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (domain_added.2 j (by omega)).2 .advance _ (advance_shape35 _ _)
    rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> decide

/-- Every scanner state is a whole answer of kind open31 or advance;
original start answers are excluded at every scanner position. -/
theorem start_scanner_orbit_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (j : Nat) (bound_added : j ≤ 8) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠
      advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store q)) j := by
  have domain_added := source_scanner_orbit_domain36s s store cut u sigma precheck_added q
  cases j with
  | zero =>
    apply transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _ domain_added.1
      .open31 _ (scanner_root_shape36s _ s store q)
    rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> decide
  | succ j =>
    apply transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (domain_added.2 j (by omega)) .advance _ (advance_shape35 _ _)
    rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> decide
theorem start_semantic_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (semanticRoot36s q) := by
  let H := sourceHash35 s store cut u sigma
  let rootForest := sourceC1Forest36s s store cut u sigma guard_added precheck_added
    q.attempt q.target q.reached q.ready q.source q.accepted
  let rootPoint : ForestPoint36s H s store (sourceWhole35 s store cut u sigma) :=
    ⟨rootForest,18,le_rfl,0,by simp [PModel.width]⟩
  have rootWindow : windows56 s.publicInput.pubBytes.length (semanticRoot36s q) =
      [H (forestPointAddress36s rootPoint)] := by
    change windows56 s.publicInput.pubBytes.length
      (semanticStartAddress s.publicInput (H (forestPointAddress36s rootPoint))) = _
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1
      (semantic_start_shape35 s.publicInput _)]
    simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil,semantic_root_read56]
  rw [rootWindow,List.mem_singleton]
  exact transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _
    (rootForest.reads.2 18 le_rfl 0 (by simp [PModel.width]))
    (forestPointKind36s rootPoint) (by
      rcases start_added with kind_added | kind_added <;> rw [kind_added] <;>
        unfold forestPointKind36s treeKind36s <;> split_ifs <;> cases rootPoint.source.tree <;> decide)
    (forest_point_shape36s H s store _ rootPoint)



/-- Arithmetic reads exclude original start answers, including every
nonzero phase. All initial-state obligations are supplied internally. -/
theorem start_arith_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (arithPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have member_added := List.mem_of_getElem? q.seen
  have chain_added := arithmetic_rows_chain35 H s q.attempt q.target q.pre
  have answers_added := row_chain_answers35 s.publicInput H 15 _ _ chain_added q.z member_added
  have shape_added := arith_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  unfold arithPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_semanticKind56 _ _) q.phase]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton]
  by_cases zero_added : q.phase.val = 0
  · have exclude_added := (transcript_start_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added
      q.attempt q.target q.reached q.pre).1 q.z member_added
    simpa only [arithPointAddress36s,rowSlotRead36s,if_pos zero_added,semantic_state_read56] using exclude_added
  · have bounds_added := arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z member_added
    have width_added := arithmetic_rows_width36s H s q.attempt q.target q.pre q.z member_added
    have exclude_added := transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (source_arithmetic_rows_domain35 s store cut u sigma precheck_added q.attempt q.target q.reached q.pre q.z member_added).1
      (semanticKind35 q.z.row) (by
        rcases start_added with kind_added | kind_added <;> rw [kind_added] <;>
          unfold semanticKind35 <;> split_ifs <;> decide)
      (semantic_shape35 _ _ _ _ _ bounds_added.2 width_added)
    unfold arithPointAddress36s rowSlotRead36s
    rw [if_neg zero_added]
    by_cases one_added : q.phase.val = 1
    · simpa only [if_pos one_added,answers_added.1,squeeze_state_read56] using exclude_added
    · simpa only [if_neg one_added,answers_added.1,advance_state_read56] using exclude_added

#print axioms start_positive_rail_ne70
#print axioms start_scanner_orbit_ne70
#print axioms start_semantic_start_not_window70
#print axioms start_arith_not_window70
end PTOP.AspisPrivacyCertificate62
