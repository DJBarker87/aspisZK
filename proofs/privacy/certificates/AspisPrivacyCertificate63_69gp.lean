import AspisPrivacyCertificate63_69go
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Query positions at every native attempt agree under the original
Good/class/overlap facts. All scanner read comparisons are discharged;
no selected-answer, advance, seed or publishing-output equality is assumed. -/
theorem native_query_positions69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Nat) :
    PTOP.ComposeChallenge40P.positions40 (nativeReader62 (nativeHistory68 s0 store x u) k) =
      PTOP.ComposeChallenge40P.positions40 (nativeReader62 (nativeHistory68 s0 store x v) k) := by
  apply positions_squeezes69
  intro i bound_added
  have site_added : site33 .opening (PTOP.ComposeChallenge40P.B40+13+2*i) = .queryPair i 0 := by
    rw [PTOP.ComposeChallenge40P.B40_eq]
    convert opening_pair_site36s i bound_added false using 1 <;> simp only [Bool.false_eq_true,ite_false] <;> congr 1 <;> omega
  apply native_decoded_reader69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added k .opening _
  · rw [site_added]
    rfl
  · rw [site_added]
    exact Site33.noConfusion
#print axioms native_query_positions69
end PTOP.AspisPrivacyCertificate62
