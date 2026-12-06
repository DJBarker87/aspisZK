import AspisPrivacyCertificate63_68w

noncomputable section
open Classical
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

abbrev nativeHash68 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Hash :=
  sourceHash35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))

abbrev nativeHistory68 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) : List ((Occurrence33 × Bytes) × State) :=
  (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).1

theorem sim_native_history68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
      (nativeHistory68 s0 store x u).map unlabelRead36s := by
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64,labelled_guarded_native36s] at log_added
  exact log_added

/-- Exhaustive distinct-Good census with the shared-statement alternative
DISCHARGED for a non-shared address. Both reads have the same constructor
and identical canonical operand terms, uniformly over oracle/input points. -/
theorem distinct_nonshared_repeat68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ nativeHistory68 s0 store x u)
    (right_read_added : b ∈ nativeHistory68 s0 store x u)
    (address_equal_added : a.1.2 = b.1.2)
    (occurrence_different_added : a.1.1 ≠ b.1.1)
    (nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes) :
    (callSite36s a.1.1).2 = .poolBinding ∧
    (callSite36s b.1.1).2 = .poolBinding ∧ a.1.1.1 = b.1.1.1 ∧
    a.1.2 = (canonicalBindingFrame68 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) a.1.1.1).address ∧
    b.1.2 = (canonicalBindingFrame68 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) b.1.1.1).address ∧
    ∀ (H : Hash) (s : CallInputs21 C D),
      canonicalBindingFrame68 H s a.1.1.1 = canonicalBindingFrame68 H s b.1.1.1 := by
  rcases distinct_repeat_site68 s0 store publish0 x u guard_added precheck_added c2width_added
      good_added a b left_read_added right_read_added address_equal_added occurrence_different_added with
      binding_added | statement_added
  · refine ⟨binding_added.1,binding_added.2.1,binding_added.2.2,?_,?_,?_⟩
    · exact native_binding_address68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
        guard_added precheck_added c2width_added a left_read_added binding_added.1
    · exact native_binding_address68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
        guard_added precheck_added c2width_added b right_read_added binding_added.2.1
    · intro H s
      exact congrArg (canonicalBindingFrame68 H s) binding_added.2.2
  · exact False.elim (nonshared_added (native_statement_address68 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) store a left_read_added statement_added.1))

#print axioms sim_native_history68
#print axioms distinct_nonshared_repeat68
end PTOP.AspisPrivacyCertificate62
