import AspisPrivacyCertificate63_70eh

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


/-- The two phase consumers determined by an absorb answer itself. -/
def PhaseAddress70 (w : State) (a : Bytes) : Prop := a = challengeInput w ∨ a = advanceInput w

/-- Every semantic consumer of an original absorb answer is one of its
literal squeeze/advance addresses. The absorb phase is excluded internally. -/
theorem absorb_semantic_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3)
    (window_added : sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∈ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase)) :
    PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p))
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) := by
  by_cases zero_added : phase.val = 0
  · have exclude_added := absorb_rail_zero_not_window70 s store cut u sigma guard_added safe_added p
      (semanticRoot36s q) (semanticRail35 q.messages) q.cap q.reads (semantic_hstate56 q.messages)
      .semanticStart (by simp only [AbsorbKind70,not_false_eq_true]) (semantic_start_shape35 s.publicInput _) row bound_added
    have shape_added := prefix_point_shape36s (sourceHash35 s store cut u sigma) s store _ (.row q row bound_added phase)
    change Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 row) phase)
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) at shape_added
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
      winOff_rawPhase56 _ _ (winOff_semanticKind56 _ row) phase] at window_added
    exact False.elim (exclude_added (by simpa only [semanticAbsorb36s,rawPhase36s,if_pos zero_added,
      Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] using window_added))
  · exact raw_phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ phase zero_added _ window_added

/-- The same reverse-use statement for every original opening rail row. -/
theorem absorb_opening_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (window_added : sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (openingPointAddress36s q)) :
    PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) (openingPointAddress36s q) := by
  by_cases zero_added : q.phase.val = 0
  · have exclude_added := absorb_rail_zero_not_window70 s store cut u sigma guard_added safe_added p
      (OpeningFrame5.start s.variant q.rail.source.semanticState).address
      (openingRail35 q.rail.messages) q.rail.cap q.rail.reads (opening_hstate56 q.rail.messages)
      .openingStart (by simp only [AbsorbKind70,not_false_eq_true]) (opening_start_shape35 _ _ _) q.row q.bound
    have shape_added := opening_point_shape36s (sourceHash35 s store cut u sigma) s store _ q
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added] at window_added
    unfold openingPointKind36s at window_added
    rw [winOff_rawPhase56 _ _ (winOff_openingKind56 _ _) q.phase] at window_added
    exact False.elim (exclude_added (by simpa only [openingPointAddress36s,openingAbsorb36s,rawPhase36s,if_pos zero_added,
      Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] using window_added))
  · exact raw_phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ q.phase zero_added _ window_added

/-- The semantic start consumes an original C1 root, never a binding answer.
The root forest and all whole-domain attachments are supplied internally. -/
theorem absorb_semantic_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∉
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
  exact absorb_other_answer_ne70 s store cut u sigma guard_added safe_added p _
    (rootForest.reads.2 18 le_rfl 0 (by simp [PModel.width]))
    (forestPointKind36s rootPoint) (by
      apply absorb_kind_ne70 p
      all_goals unfold forestPointKind36s; split_ifs <;> cases rootPoint.source.tree <;> simp only [AbsorbKind70,treeKind36s,not_false_eq_true])
    (forest_point_shape36s H s store _ rootPoint)

#print axioms absorb_semantic_consumer70
#print axioms absorb_opening_consumer70
#print axioms absorb_semantic_start_not_window70
end PTOP.AspisPrivacyCertificate62
