import AspisPrivacyCertificate63_68y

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

/-- Kind35 census corollary: all non-binding kinds are fresh on the exact
Good/distinct set at a non-shared address. The local Shape35 input is the
existing native kind classification, not an adopted library row. -/
theorem distinct_cached_kind68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Nat) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i]? = some a)
    (nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes)
    (cached_added : cacheAfter67 (fun _ => none)
      ((sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.take i) a.1.2 ≠ none)
    (kind : Kind35) (shape_added : Shape35 s0.publicInput.pubBytes.length kind a.1.2) :
    kind = .binding := by
  obtain ⟨j,b,_,_,_,_,_,_,_,frame_added,_,_⟩ := distinct_cached_structural68 s0 store publish0
    x u guard_added precheck_added c2width_added good_added i a read_added nonshared_added cached_added
  have binding_shape_added : Shape35 s0.publicInput.pubBytes.length .binding a.1.2 := by
    rw [frame_added]
    exact extra_shape35 s0.publicInput guard_added
      (canonicalBindingFrame68 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) a.1.1.1) trivial
  by_contra different_added
  exact different_kinds35 _ (public_guard35 s0.publicInput guard_added).1 kind .binding
    a.1.2 a.1.2 shape_added binding_shape_added different_added rfl

#print axioms distinct_cached_kind68
end PTOP.AspisPrivacyCertificate62
