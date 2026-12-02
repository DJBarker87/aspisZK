import AspisPrivacyCertificate63_70du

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


/-- All original semantic absorb kinds are disjoint from every binding kind. -/
theorem semantic_kind_ne_binding70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : BindingPoint70 H s store domain) (row : Nat) : semanticKind35 row ≠ p.kind := by
  unfold semanticKind35
  split_ifs <;> apply binding_kind_ne70 p <;> decide

/-- No phase of any native semantic rail row can use a binding answer as its
designated operand, off the ORIGINAL charged source event. Original rail
shapes, domain and running-state readers are supplied internally. ADDED facts
are public validity, source safety and the literal source points/row bound. -/
theorem binding_semantic_row_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∉ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) := by
  have shape_added := prefix_point_shape36s (sourceHash35 s store cut u sigma) s store _ (.row q row bound_added phase)
  change Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 row) phase)
    (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) at shape_added
  have not_operand_added := binding_rail_operand_ne70 s store cut u sigma guard_added safe_added p
    (semanticRoot36s q) (semanticRail35 q.messages) q.cap q.reads (semantic_hstate56 q.messages)
    .semanticStart (by apply binding_kind_ne70 p <;> decide)
    (semantic_start_shape35 s.publicInput _) semanticKind35
    (fun i _ => semantic_kind_ne_binding70 p i)
    (fun i ib state => semantic_shape35 s.publicInput.pubBytes.length state i (q.messages i).1 (q.messages i).2
      (by have := q.capBound; omega) (q.payloadWidth i ib)) row bound_added phase
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (winOff_semanticKind56 _ row) phase]
  simpa only [semanticAbsorb36s,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] using not_operand_added

#print axioms semantic_kind_ne_binding70
#print axioms binding_semantic_row_not_window70
theorem opening_kind_ne_binding70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : BindingPoint70 H s store domain) (row : Nat) : openingKind35 row ≠ p.kind := by
  unfold openingKind35
  split_ifs <;> apply binding_kind_ne70 p <;> decide

#print axioms opening_kind_ne_binding70

/-- No original opening-rail row consumes a binding answer as its designated
operand. Root, absorb and predecessor advance shapes are discharged from the
native rail, with only original public validity and source safety retained. -/
theorem binding_opening_row_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (openingPointAddress36s q) := by
  have shape_added := opening_point_shape36s (sourceHash35 s store cut u sigma) s store _ q
  have not_operand_added := binding_rail_operand_ne70 s store cut u sigma guard_added safe_added p
    (OpeningFrame5.start s.variant q.rail.source.semanticState).address
    (openingRail35 q.rail.messages) q.rail.cap q.rail.reads (opening_hstate56 q.rail.messages)
    .openingStart (by apply binding_kind_ne70 p <;> decide)
    (opening_start_shape35 s.publicInput.pubBytes.length _ _) (fun i => openingKind35 (27+i))
    (fun i _ => opening_kind_ne_binding70 p (27+i))
    (fun i ib state => source_opening_shape35 s.publicInput.pubBytes.length state (27+i) (q.rail.messages i)
      (by omega) (by have := q.rail.capBound; omega) (q.rail.payloadWidth i ib)) q.row q.bound q.phase
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  unfold openingPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_openingKind56 _ _) q.phase]
  simpa only [openingPointAddress36s,openingAbsorb36s,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] using not_operand_added

#print axioms opening_kind_ne_binding70
#print axioms binding_opening_row_not_window70

/-- The semantic start consumes an original C1 root, never a binding answer.
The root forest and all whole-domain attachments are supplied internally. -/
theorem binding_semantic_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∉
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
  exact binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _
    (rootForest.reads.2 18 le_rfl 0 (by simp [PModel.width]))
    (forestPointKind36s rootPoint) (by
      apply binding_kind_ne70 p
      all_goals unfold forestPointKind36s; split_ifs <;> cases rootPoint.source.tree <;> decide)
    (forest_point_shape36s H s store _ rootPoint)

#print axioms binding_semantic_start_not_window70
end PTOP.AspisPrivacyCertificate62
