import AspisPrivacyCertificate63_70dt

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


theorem binding_rail_operand_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root absorb cap)
    (state_added : ∀ row state, stateAt56 (absorb row state) 0 = state)
    (root_kind : Kind35) (root_kind_added : root_kind ≠ p.kind)
    (root_shape_added : Shape35 s.publicInput.pubBytes.length root_kind root)
    (absorb_kind : Nat → Kind35)
    (absorb_kind_added : ∀ row < cap, absorb_kind row ≠ p.kind)
    (absorb_shape_added : ∀ row < cap, ∀ state, Shape35 s.publicInput.pubBytes.length (absorb_kind row) (absorb row state))
    (row : Nat) (bound_added : row < cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠
      stateAt56 (rawPhase36s (sourceHash35 s store cut u sigma)
        (absorb row (railBefore35 (sourceHash35 s store cut u sigma) root absorb row)) phase) 0 := by
  let H := sourceHash35 s store cut u sigma
  have operand_added := rail_operand70 H _ root absorb cap domain_added state_added row bound_added phase
  rw [operand_added.2]
  have reject (kind : Kind35) (different_added : kind ≠ p.kind)
      (shape_added : Shape35 s.publicInput.pubBytes.length kind (railOperandAddress70 H root absorb row phase)) :=
    binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _ operand_added.1 kind different_added shape_added
  by_cases zero_added : phase.val = 0
  · cases row with
    | zero =>
      apply reject root_kind root_kind_added
      simpa only [railOperandAddress70,if_pos zero_added] using root_shape_added
    | succ n =>
      apply reject .advance
      · exact binding_kind_ne70 p _ (by decide) (by decide)
      · simpa only [railOperandAddress70,if_pos zero_added] using
          advance_shape35 s.publicInput.pubBytes.length (H (absorb n (railBefore35 H root absorb n)))
  · apply reject (absorb_kind row) (absorb_kind_added row bound_added)
    simpa only [railOperandAddress70,if_neg zero_added] using
      absorb_shape_added row bound_added (railBefore35 H root absorb row)


#print axioms binding_rail_operand_ne70
/-- A positive rail endpoint is the last advance answer. ADDED domain and
positive-cap inputs are local rail facts; no stability premise occurs. -/
theorem binding_rail_end_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (absorb : Nat → State → Bytes) (n : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root absorb (n+1)) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠
      railBefore35 (sourceHash35 s store cut u sigma) root absorb (n+1) := by
  apply binding_other_answer_ne70 s store cut u sigma guard_added safe_added p
    _ (domain_added.2 n (by omega)).2 .advance
  · exact binding_kind_ne70 p _ (by decide) (by decide)
  · exact advance_shape35 _ _

/-- An orbit state comes from its root or a previous advance. The root's
non-tree shape is ADDED explicitly; it will be supplied for native queries. -/
theorem binding_orbit_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (cap : Nat)
    (domain_added : OrbitDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root cap)
    (kind : Kind35) (kind_added : kind ≠ p.kind)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind root)
    (i : Nat) (bound_added : i ≤ cap) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠
      advanceOrbit35 (sourceHash35 s store cut u sigma) (sourceHash35 s store cut u sigma root) i := by
  cases i with
  | zero => exact binding_other_answer_ne70 s store cut u sigma guard_added safe_added p root domain_added.1 kind kind_added shape_added
  | succ n =>
    apply binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _ (domain_added.2 n (by omega)) .advance
    · exact binding_kind_ne70 p _ (by decide) (by decide)
    · exact advance_shape35 _ _

#print axioms binding_rail_end_ne70
#print axioms binding_orbit_ne70
/-- Original arithmetic chains preserve exclusion of binding answers at every
received state and their end state. ADDED first_added is isolated here and
will be supplied by the original semantic rail endpoint. -/
theorem binding_row_chain_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    ∀ (row : Nat) (state : State) (rows : List Row4),
      RowChain35 s.publicInput (sourceHash35 s store cut u sigma) row state rows →
      RowDomain35 s.publicInput (sourceWhole35 s store cut u sigma) rows →
      (sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠ state) →
      (∀ z ∈ rows, sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠ z.before) ∧
      sourceHash35 s store cut u sigma (bindingPointAddress70 p) ≠ rowEnd35 state rows := by
  intro row state rows chain
  induction chain with
  | nil row state =>
    intro _ first_added
    exact ⟨by simp,first_added⟩
  | cons row state tag payload tail next ih =>
    intro domain_added first_added
    have head_domain := domain_added _ List.mem_cons_self
    have advance_ne := binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _ head_domain.2
      .advance (by apply binding_kind_ne70 p <;> decide)
      (advance_shape35 _ _)
    have rest := ih (fun z member => domain_added z (List.mem_cons_of_mem _ member)) advance_ne
    constructor
    · intro z member
      rcases List.mem_cons.mp member with rfl | later
      · exact first_added
      · exact rest.1 z later
    · exact rest.2

#print axioms binding_row_chain_ne70

end PTOP.AspisPrivacyCertificate62
