import AspisPrivacyCertificate63_69hg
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
/-- Every actual prelude-labelled native read has its exact original
point. Reachability, precheck and attempt extraction are supplied by the
read; only actual membership and its original block class are ADDED. -/
theorem native_prelude_point69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ nativeHistory68 s0 store x u)
    (prelude_added : PreludeBlock50 e.1.1.2.1) :
    ∃ p : PreludePoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store,
      preludePointSite36s p = callSite36s e.1.1 ∧ (preludePointFrame36s p).address = e.1.2 := by
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s
    (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with point_added | after_added
  · exact labelled_prelude_point36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
      store e.1.1.1 target reached_added e point_added
  · exact False.elim (prelude_added (labelled_after_block36s (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) e.1.1.1 target e after_added))
#print axioms native_prelude_point69
end PTOP.AspisPrivacyCertificate62
