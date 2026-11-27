import AspisPrivacyCertificate63_69ig
import AspisPrivacyCertificate63_69it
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
/-- Any inhabited original prelude window is a nonstatement read.
The actual point and its byte-layout window supply this fact internally. -/
theorem native_prelude_window_nonstatement69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ nativeHistory68 s0 store x u)
    (prelude_added : PreludeBlock50 e.1.1.2.1) (w : State)
    (window_added : w ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length e.1.2) :
    (callSite36s e.1.1).2 ≠ .statement := by
  obtain ⟨p,site_added,address_added⟩ := native_prelude_point69 s0 store x u e read_added prelude_added
  rw [← address_added] at window_added
  rw [windows56_frame s0.publicInput guard_added _
    (prelude_point_operands36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store p)] at window_added
  rw [← site_added]
  cases p <;> try exact Site33.noConfusion
  cases window_added

/-- COMPLETE hidden prelude-use comparison on the original nonpublishing
branch. Right-endpoint nonpublication, actual hiddenness, consumer existence
and all operand/label comparisons are supplied internally. The sole ADDED
branch antecedent is left native nonpublication. -/
theorem native_prelude_nonpublished_use_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p)
    (i : Fin 28427056)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (∃ a ∈ nativeHistory68 s0 store x u, PreludeBlock50 a.1.1.2.1 ∧
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 ∧
      siteCoin69 (callSite36s a.1.1).2 = none ∧
      u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.1.2) ↔
    (∃ b ∈ nativeHistory68 s0 store x v, PreludeBlock50 b.1.1.2.1 ∧
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) v) b.1.2 ∧
      siteCoin69 (callSite36s b.1.1).2 = none ∧
      v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length b.1.2) := by
  have shape_added := (native_shape_class69 s0 store x u).trans
    ((congrArg (guardedShape69 s0) class_added).trans (native_shape_class69 s0 store x v).symm)
  have right_nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x v)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome ≠ .published k p := by
    intro k p right_added
    have left_shape_added := shape_added
    rw [right_added] at left_shape_added
    obtain ⟨q,left_added⟩ := (callShape_published69 _ k).mp left_shape_added
    exact nonpublished_added k q left_added
  have window_pair_added := native_prelude_window_use_pair69 s0 store publish0 x u v guard_added precheck_added
    c2width_added left_good_added right_good_added class_added overlap_added i producer_added
  constructor
  · rintro ⟨e,read_added,semantic_added,_,free_added,window_added⟩
    obtain ⟨f,right_read_added,right_semantic_added,right_free_added,right_window_added⟩ :=
      window_pair_added.mp ⟨e,read_added,semantic_added,free_added,window_added⟩
    exact ⟨f,right_read_added,right_semantic_added,
      (native_nonpublished_hidden69 s0 store publish0 x v guard_added precheck_added c2width_added
        right_nonpublished_added f right_read_added).mpr (native_prelude_window_nonstatement69 s0 store x v guard_added f right_read_added right_semantic_added _ right_window_added),
      right_free_added,right_window_added⟩
  · rintro ⟨f,read_added,semantic_added,_,free_added,window_added⟩
    obtain ⟨e,left_read_added,left_semantic_added,left_free_added,left_window_added⟩ :=
      window_pair_added.mpr ⟨f,read_added,semantic_added,free_added,window_added⟩
    exact ⟨e,left_read_added,left_semantic_added,
      (native_nonpublished_hidden69 s0 store publish0 x u guard_added precheck_added c2width_added
        nonpublished_added e left_read_added).mpr (native_prelude_window_nonstatement69 s0 store x u guard_added e left_read_added left_semantic_added _ left_window_added),
      left_free_added,left_window_added⟩
#print axioms native_prelude_window_nonstatement69
#print axioms native_prelude_nonpublished_use_pair69
end PTOP.AspisPrivacyCertificate62
