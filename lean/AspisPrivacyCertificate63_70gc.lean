import AspisPrivacyCertificate63_70gb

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



theorem semantic_kind_ne_open3270 (row : Nat) : semanticKind35 row ≠ .open32 := by
  unfold semanticKind35
  split_ifs <;> decide

theorem opening_kind_ne_open3270 (row : Nat) (bound_added : row < 4) : openingKind35 (27+row) ≠ .open32 := by
  unfold openingKind35
  split_ifs <;> first | decide | omega

theorem rho_end_semantic_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) := by
  by_cases zero_added : phase.val = 0
  · intro window_added
    have value_added := semantic_zero_window70 _ s store _ guard_added q row bound_added phase zero_added _ window_added
    exact (rho_end_rail_before_ne70 s store cut u sigma guard_added safe_added p _ _ q.cap q.reads
      .semanticStart (by decide) (semantic_start_shape35 s.publicInput _) semanticKind35
      (fun j _ => semantic_kind_ne_open3270 j)
      (fun j jb state => semantic_shape35 _ state j (q.messages j).1 (q.messages j).2
        (by have := q.capBound; omega) (q.payloadWidth j jb)) row (by omega)) value_added
  · exact transcript_semantic_nonzero_not_window70 s store cut u sigma guard_added safe_added
      (rhoEndTranscriptPoint70 p) (by simp only [rhoEndTranscriptPoint70,AbsorbKind70,not_false_eq_true])
      q row bound_added phase zero_added

theorem rho_end_opening_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉ windows56 s.publicInput.pubBytes.length (openingPointAddress36s q) := by
  by_cases zero_added : q.phase.val = 0
  · intro window_added
    have value_added := opening_zero_window70 _ s store _ guard_added q.rail q.row q.bound q.phase zero_added _ window_added
    exact (rho_end_rail_before_ne70 s store cut u sigma guard_added safe_added p _ _ q.rail.cap q.rail.reads
      .openingStart (by decide) (opening_start_shape35 _ _ _) (fun j => openingKind35 (27+j))
      (fun j jb => opening_kind_ne_open3270 j (by have := q.rail.capBound; omega))
      (fun j jb state => source_opening_shape35 _ state (27+j) (q.rail.messages j)
        (by omega) (by have := q.rail.capBound; omega) (q.rail.payloadWidth j jb)) q.row (by have := q.bound; omega)) value_added
  · exact transcript_opening_nonzero_not_window70 s store cut u sigma guard_added safe_added
      (rhoEndTranscriptPoint70 p) (by simp only [rhoEndTranscriptPoint70,AbsorbKind70,not_false_eq_true]) q zero_added

theorem rho_end_semantic_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉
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
  exact rho_end_other_answer_ne70 s store cut u sigma guard_added safe_added p _
    (rootForest.reads.2 18 le_rfl 0 (by simp [PModel.width]))
    (forestPointKind36s rootPoint) (by unfold forestPointKind36s treeKind36s; split_ifs <;> cases rootPoint.source.tree <;> decide)
    (forest_point_shape36s H s store _ rootPoint)


theorem rho_end_row_chain_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    ∀ (row : Nat) (state : State) (rows : List Row4),
      RowChain35 s.publicInput (sourceHash35 s store cut u sigma) row state rows →
      RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) rows →
      (∀ z ∈ rows, Shape35 s.publicInput.pubBytes.length (semanticKind35 z.row) (AspisRR.Repaired.frameAddress s.publicInput (.semantic z.before z.row z.tag z.payload))) →
      (sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠ state) →
      (∀ z ∈ rows, sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠ z.before) ∧
      sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠ rowEnd35 state rows := by
  intro row state rows chain
  induction chain with
  | nil row state =>
    intro _ _ first_added
    exact ⟨by simp,first_added⟩
  | cons row state tag payload tail next ih =>
    intro domain_added shapes_added first_added
    have head_domain := domain_added _ List.mem_cons_self
    have advance_ne := rho_end_advance_answer_ne70 s store cut u sigma guard_added safe_added p _
      head_domain.1 head_domain.2 (semanticKind35 row) (semantic_kind_ne_open3270 row)
      (shapes_added _ List.mem_cons_self)
    have rest := ih (fun z member => domain_added z (List.mem_cons_of_mem _ member))
      (fun z member => shapes_added z (List.mem_cons_of_mem _ member)) advance_ne
    constructor
    · intro z member
      rcases List.mem_cons.mp member with rfl | later
      · exact first_added
      · exact rest.1 z later
    · exact rest.2

theorem rho_end_arith_first_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠ q.material.semantic.state := by
  obtain ⟨ready,sem,accepted,success,material⟩ := arithmetic_material_data35 (sourceHash35 s store cut u sigma) s a target q
  obtain ⟨source⟩ := prelude_source35 (sourceHash35 s store cut u sigma) _ s.publicInput ready accepted
  have states : q.material.semantic.state = sem.state := congrArg (fun m : Material4 => m.semantic.state) material
  have domain_added := source_fixed_semantic_domain35 s store cut u sigma precheck_added
    a target reached_added ready source accepted sem success
  rw [states,domain_added.2]
  exact rho_end_advance_answer_ne70 s store cut u sigma guard_added safe_added p _
    (domain_added.1.2 14 (by omega)).1 (domain_added.1.2 14 (by omega)).2 (semanticKind35 14)
    (semantic_kind_ne_open3270 14)
    (semantic_shape35 _ _ 14 _ _ (by omega) (semantic_prefix_payload_width35 sem.c2 _ 14 (by omega)))


theorem rho_end_arith_states_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    (∀ z ∈ arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q,
      sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠ z.before) ∧
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ≠
      rowEnd35 q.material.semantic.state (arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q) :=
by
  apply rho_end_row_chain_ne70 s store cut u sigma guard_added precheck_added safe_added p _ _ _
    (arithmetic_rows_chain35 _ s a target q)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck_added a target reached_added q)
  · intro z member_added
    exact semantic_shape35 _ _ _ _ _ (arithmetic_rows_bounds35 _ s a target q z member_added).2
      (arithmetic_rows_width36s _ s a target q z member_added)
  · exact rho_end_arith_first_ne70 s store cut u sigma guard_added precheck_added safe_added p a target reached_added q


theorem rho_end_arith_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉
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
  · have exclude_added := (rho_end_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p
      q.attempt q.target q.reached q.pre).1 q.z member_added
    simpa only [arithPointAddress36s,rowSlotRead36s,if_pos zero_added,semantic_state_read56] using exclude_added
  · have bounds_added := arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z member_added
    have width_added := arithmetic_rows_width36s H s q.attempt q.target q.pre q.z member_added
    have exclude_added := rho_end_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (source_arithmetic_rows_domain35 s store cut u sigma precheck_added q.attempt q.target q.reached q.pre q.z member_added).1
      (semanticKind35 q.z.row) (by unfold semanticKind35; split_ifs <;> decide)
      (semantic_shape35 _ _ _ _ _ bounds_added.2 width_added)
    unfold arithPointAddress36s rowSlotRead36s
    rw [if_neg zero_added]
    by_cases one_added : q.phase.val = 1
    · simpa only [if_pos one_added,answers_added.1,squeeze_state_read56] using exclude_added
    · simpa only [if_neg one_added,answers_added.1,advance_state_read56] using exclude_added

#print axioms rho_end_arith_states_ne70
#print axioms rho_end_arith_not_window70
/-- The opening-start operand is the original complete arithmetic end
state, so it cannot consume any salt answer. -/
theorem rho_end_opening_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : RhoEndPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (rhoEndAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨pre,complete,state_added⟩ := opening_arithmetic_state35 H s q.attempt q.target
    q.material q.context q.seed q.semanticState q.opened
  have exclude_added := (rho_end_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p
    q.attempt q.target q.reached pre).2
  rw [arithmetic_rows_complete_end35 H s q.attempt q.target pre complete] at exclude_added
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)]
  simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56,state_added] using exclude_added

#print axioms rho_end_opening_start_not_window70


#print axioms semantic_kind_ne_open3270
#print axioms opening_kind_ne_open3270
#print axioms rho_end_semantic_not_window70
#print axioms rho_end_opening_not_window70
#print axioms rho_end_semantic_start_not_window70
#print axioms rho_end_row_chain_ne70
#print axioms rho_end_arith_first_ne70
end PTOP.AspisPrivacyCertificate62
