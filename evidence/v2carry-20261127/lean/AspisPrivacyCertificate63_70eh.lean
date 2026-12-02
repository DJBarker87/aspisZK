import AspisPrivacyCertificate63_70ee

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


/-- Either phase address is determined by its designated operand. -/
theorem phase_window_address70 (P : Nat) (width_added : P % 4 = 0)
    (state w : State) (phase : Bool)
    (window_added : w ∈ windows56 P (phaseInput35 state phase)) :
    phaseInput35 state phase = phaseInput35 w phase := by
  have value_added : w = state := by
    cases phase
    · simp only [phaseInput35,Bool.false_eq_true,if_false] at window_added
      rw [windows_of_kind56 _ _ .squeeze width_added (squeeze_shape35 P state)] at window_added
      simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,squeeze_state_read56] using window_added
    · simp only [phaseInput35,if_true] at window_added
      rw [windows_of_kind56 _ _ .advance width_added (advance_shape35 P state)] at window_added
      simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,advance_state_read56] using window_added
  rw [value_added]

/-- A nonzero raw phase has the address fixed by any designated window value. -/
theorem raw_phase_window_address70 (P : Nat) (width_added : P % 4 = 0)
    (H : Hash) (address : Bytes) (phase : Fin 3) (nonzero_added : phase.val ≠ 0)
    (w : State) (window_added : w ∈ windows56 P (rawPhase36s H address phase)) :
    rawPhase36s H address phase = challengeInput w ∨ rawPhase36s H address phase = advanceInput w := by
  rw [rawPhase36s,if_neg nonzero_added] at window_added ⊢
  have same_added := phase_window_address70 P width_added (H address) w (decide (phase.val = 2)) window_added
  by_cases two_added : phase.val = 2
  · exact Or.inr (by simpa only [two_added,decide_true,phaseInput35,if_true] using same_added)
  · exact Or.inl (by simpa only [two_added,decide_false,phaseInput35,Bool.false_eq_true,if_false] using same_added)

/-- A positive rail endpoint is the last advance answer. ADDED domain and
positive-cap inputs are local rail facts; no stability premise occurs. -/
theorem absorb_rail_end_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (absorb : Nat → State → Bytes) (n : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root absorb (n+1)) :
    sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠
      railBefore35 (sourceHash35 s store cut u sigma) root absorb (n+1) := by
  apply absorb_other_answer_ne70 s store cut u sigma guard_added safe_added p
    _ (domain_added.2 n (by omega)).2 .advance
  · exact absorb_kind_ne70 p .advance (by simp only [AbsorbKind70,not_false_eq_true])
  · exact advance_shape35 _ _

/-- Original arithmetic chains preserve exclusion of binding answers at every
received state and their end state. ADDED first_added is isolated here and
will be supplied by the original semantic rail endpoint. -/
theorem absorb_row_chain_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    ∀ (row : Nat) (state : State) (rows : List Row4),
      RowChain35 s.publicInput (sourceHash35 s store cut u sigma) row state rows →
      RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) rows →
      (sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠ state) →
      (∀ z ∈ rows, sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠ z.before) ∧
      sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠ rowEnd35 state rows := by
  intro row state rows chain
  induction chain with
  | nil row state =>
    intro _ first_added
    exact ⟨by simp,first_added⟩
  | cons row state tag payload tail next ih =>
    intro domain_added first_added
    have head_domain := domain_added _ List.mem_cons_self
    have advance_ne := absorb_other_answer_ne70 s store cut u sigma guard_added safe_added p _ head_domain.2
      .advance (by apply absorb_kind_ne70 p <;> simp only [AbsorbKind70,not_false_eq_true])
      (advance_shape35 _ _)
    have rest := ih (fun z member => domain_added z (List.mem_cons_of_mem _ member)) advance_ne
    constructor
    · intro z member
      rcases List.mem_cons.mp member with rfl | later
      · exact first_added
      · exact rest.1 z later
    · exact rest.2

#print axioms absorb_row_chain_ne70

/-- The operand of an absorb phase is its root or a prior advance answer.
An original absorb producer can equal neither under the displayed root-kind attachment. -/
theorem absorb_rail_zero_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root absorb cap)
    (state_added : ∀ row state, stateAt56 (absorb row state) 0 = state)
    (root_kind : Kind35) (root_kind_added : ¬AbsorbKind70 root_kind)
    (root_shape_added : Shape35 s.publicInput.pubBytes.length root_kind root)
    (row : Nat) (bound_added : row < cap) :
    sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠
      stateAt56 (absorb row (railBefore35 (sourceHash35 s store cut u sigma) root absorb row)) 0 := by
  rw [state_added]
  cases row with
  | zero =>
    exact absorb_other_answer_ne70 s store cut u sigma guard_added safe_added p root domain_added.1
      root_kind (absorb_kind_ne70 p root_kind root_kind_added) root_shape_added
  | succ n =>
    exact absorb_rail_end_ne70 s store cut u sigma guard_added safe_added p root absorb n
      ⟨domain_added.1,fun i bound => domain_added.2 i (by omega)⟩

/-- A scanner selects an advance after at least one original pair. -/
theorem scanner_selected_positive70 (H : Hash) (cap : Nat) (seed : State)
    (qs positions : List Nat) (state : State)
    (accepted_added : scanPairs5 (pairsAnswers5 H (cap+1) seed) qs seed = .accepted positions state) :
    ∃ i, 0 < i ∧ i ≤ cap+1 ∧ state = advanceOrbit35 H seed i := by
  simp only [pairsAnswers5,scanPairs5] at accepted_added
  split at accepted_added
  · cases accepted_added
    exact ⟨1,by omega,by omega,rfl⟩
  · obtain ⟨i,bound_added,state_added⟩ := scanner_selected_orbit36s H cap
      (H (OpeningFrame5.advance seed).address) _ positions state accepted_added
    exact ⟨i+1,by omega,by omega,state_added.trans (orbit_shift35 H seed i)⟩

#print axioms absorb_rail_end_ne70
#print axioms phase_window_address70
#print axioms raw_phase_window_address70
#print axioms absorb_rail_zero_not_window70
#print axioms scanner_selected_positive70
end PTOP.AspisPrivacyCertificate62
