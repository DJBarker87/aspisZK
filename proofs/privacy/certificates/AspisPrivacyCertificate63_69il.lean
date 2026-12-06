import AspisPrivacyCertificate63_69ih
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
/-- Exact local remaining exposure factor. On matched ACTUAL native
reads, hiddenness transport is precisely original outputReads nonexposure
transport whenever the matched site is nonstatement. This is a reduction,
not an exposure supplier and not publication equality. -/
theorem native_hidden_pair_iff_exposure69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (e f : (Occurrence33 × Bytes) × State)
    (left_read_added : e ∈ nativeHistory68 s0 store x u)
    (right_read_added : f ∈ nativeHistory68 s0 store x v)
    (label_added : callSite36s e.1.1 = callSite36s f.1.1) :
    (hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ↔
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) v) f.1.2) ↔
    ((callSite36s e.1.1).2 ≠ .statement →
      ((match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔
       (match (sim62 s0 store publish0 (sharedHash62 s0 store x) v).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ f.1.2))) := by
  rw [native_hidden_iff_unexposed69 s0 store publish0 x u guard_added precheck_added c2width_added e left_read_added,
    native_hidden_iff_unexposed69 s0 store publish0 x v guard_added precheck_added c2width_added f right_read_added,
    ← label_added]
  tauto
#print axioms native_hidden_pair_iff_exposure69
end PTOP.AspisPrivacyCertificate62
