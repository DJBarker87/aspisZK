import AspisPrivacyCertificate63t6g

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate58dP PTOP.ComposeWidths35P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ toCode58 AspisRR.Round146.fresh sim62
set_option maxHeartbeats 800000
set_option maxErrors 1
/-- The concrete finite address encoding is injective on its source domain. -/
theorem enc57_injective63 {C D : Type} (s0 : CallInputs21 C D) (store : Store) :
    ∀ b ∈ AD57 s0 store, ∀ b' ∈ AD57 s0 store,
      enc57 s0 store b = enc57 s0 store b' → b = b' := by
  intro b hb b' hb' he
  have h := congrArg Subtype.val he
  simpa only [enc57_val s0 store b hb,enc57_val s0 store b' hb'] using h

/-- Exact finite restriction of the joint position tape. -/
theorem tape_joint63 (u : J57 → State) :
    (fun t : Fin 28427056 => tapeOf58 u t.val) = fun t => u (.inl t) := by
  funext t
  simp only [tapeOf58,dif_pos t.isLt]

/-- The native shared hash reads the same encoded table entry as the finite
shared context. ADDED `shared_added` is only the membership witness. -/
theorem shared_faithful63 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (b : Bytes) (shared_added : enc57 s0 store b ∈ S57 s0 store) :
    sharedContext (S57 s0 store) x ⟨enc57 s0 store b,shared_added⟩ = sharedHash62 s0 store x b := rfl

#print axioms enc57_injective63
#print axioms tape_joint63
#print axioms shared_faithful63
end PTOP.AspisPrivacyCertificate62
