import AspisPrivacyCertificate63_68ca
import AspisPrivacyCertificate63_68bz

noncomputable section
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
attribute [local irreducible] sourceHash35 guarded33

/-- Shared reads of the actual native history are exactly statement sites.
No Good, collision, freshness, producer or paired-run assumption is needed. -/
theorem native_shared_iff68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s).encodeC2 r hs i).length = 128)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1) :
    a.1.2 = s.publicInput.pubBytes ↔ (callSite36s a.1.1).2 = .statement := by
  let H := sourceHash35 s store cut tape sigma
  constructor
  · intro shared_added
    obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a read_added
    rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
    rcases attempt_added with prelude_added | after_added
    · obtain ⟨p,site_added,address_added⟩ := labelled_prelude_point36s H s store _ target reached_added a prelude_added
      have kind_added := shared_only_statement35 s.publicInput guard_added _ _
        (prelude_point_shape36s H s store guard_added p) (address_added.trans shared_added)
      rw [← site_added]
      exact prelude_statement_kind68 p kind_added
    · rcases labelled_after_block36s H s _ target a after_added with prefix_added | arith_added | opening_added
      · obtain ⟨p,site_added,address_added⟩ := labelled_after_prefix_point36s s store cut tape sigma
          guard_added precheck_added c2width_added _ target reached_added a after_added prefix_added
        have kind_added := shared_only_statement35 s.publicInput guard_added _ _
          (prefix_point_shape36s H s store _ p) (address_added.trans shared_added)
        exact False.elim (prefix_not_statement68 p kind_added)
      · obtain ⟨p,site_added,address_added⟩ := labelled_after_arith_point36s s store cut tape sigma
          _ target reached_added a after_added arith_added
        have kind_added := shared_only_statement35 s.publicInput guard_added _ _
          (arith_point_shape36s H s store p) (address_added.trans shared_added)
        exact False.elim (arith_not_statement68 p kind_added)
      · obtain ⟨p,site_added,address_added⟩ := labelled_after_opening_point36s s store cut tape sigma
          guard_added precheck_added _ target reached_added a after_added opening_added
        have kind_added := shared_only_statement35 s.publicInput guard_added _ _
          (opening_slot_shape36s H s store _ guard_added p) (address_added.trans shared_added)
        rw [← site_added]
        exact opening_statement_kind68 p kind_added
  · exact native_statement_address68 H s store a read_added

/-- A native occurrence identifies a unique log entry, without a Good-set
assumption. This uses occurrence linearity, not address uniqueness. -/
theorem native_occurrence_unique68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (H : Hash) (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1)
    (right_read_added : b ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1)
    (same_added : a.1.1 = b.1.1) : a = b := by
  obtain ⟨i,hi,ai⟩ := List.mem_iff_getElem.mp left_read_added
  obtain ⟨j,hj,bj⟩ := List.mem_iff_getElem.mp right_read_added
  have left_index_added : ((eval (nativeLabelHash36s H) (guarded33 s store)).1.map
      (fun e => e.1.1))[i]? = some a.1.1 := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,ai]
  have right_index_added : ((eval (nativeLabelHash36s H) (guarded33 s store)).1.map
      (fun e => e.1.1))[j]? = some a.1.1 := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,bj,same_added]
  have indices_added := whole_occurrence_injective33 s store (nativeLabelHash36s H)
    i j a.1.1 left_index_added right_index_added
  subst j
  exact ai.symm.trans bj

#print axioms native_shared_iff68
#print axioms native_occurrence_unique68
end PTOP.AspisPrivacyCertificate62
