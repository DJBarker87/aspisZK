import AspisPrivacyCertificate63_68bx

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

/-- The equality pattern of two DIFFERENT native occurrences is determined
by their source labels on the exact Good/distinct set. Both directions are
proved; no cross-run equality of hidden addresses is required. -/
theorem native_repeat_iff68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ nativeHistory68 s0 store x u)
    (right_read_added : b ∈ nativeHistory68 s0 store x u)
    (different_added : a.1.1 ≠ b.1.1) :
    a.1.2 = b.1.2 ↔
      ((callSite36s a.1.1).2 = .poolBinding ∧
        (callSite36s b.1.1).2 = .poolBinding ∧ a.1.1.1 = b.1.1.1) ∨
      ((callSite36s a.1.1).2 = .statement ∧
        (callSite36s b.1.1).2 = .statement) := by
  constructor
  · exact fun equal_added => distinct_repeat_site68 s0 store publish0 x u guard_added
      precheck_added c2width_added good_added a b left_read_added right_read_added equal_added different_added
  · intro pattern_added
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    rcases pattern_added with binding_added | statement_added
    · have left_added := native_binding_address68 s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
        guard_added precheck_added c2width_added a left_read_added binding_added.1
      have right_added := native_binding_address68 s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
        guard_added precheck_added c2width_added b right_read_added binding_added.2.1
      rw [left_added,right_added,binding_added.2.2]
    · exact (native_statement_address68 H s store a left_read_added statement_added.1).trans
        (native_statement_address68 H s store b right_read_added statement_added.2).symm

#print axioms native_repeat_iff68
end PTOP.AspisPrivacyCertificate62
