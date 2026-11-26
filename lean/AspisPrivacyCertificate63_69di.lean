import AspisPrivacyCertificate63_69dc
import AspisPrivacyCertificate63_68be
import AspisPrivacyCertificate63_68cb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- Actual sampler sites are nonshared and nonbinding. All source shape
and site suppliers are discharged. ADDED facts are original validity/width,
actual read membership and sampler block tag; Good is unnecessary. -/
theorem native_stream_sites69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (a : (Occurrence33 × Bytes) × State) (read_added : a ∈ nativeHistory68 s0 store x u)
    (block_added : a.1.1.2.1 = .maskStream ∨ a.1.1.2.1 = .dStream) :
    a.1.2 ≠ s0.publicInput.pubBytes ∧ (callSite36s a.1.1).2 ≠ .poolBinding := by
  have sites_added := (stream_block_site69 a.1.1.2.1 a.1.1.2.2 block_added).2
  refine ⟨?_,sites_added.1⟩
  intro shared_added
  have statement_added := (native_shared_iff68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
    a read_added).mp shared_added
  exact sites_added.2 statement_added

#print axioms native_stream_sites69
end PTOP.AspisPrivacyCertificate62
