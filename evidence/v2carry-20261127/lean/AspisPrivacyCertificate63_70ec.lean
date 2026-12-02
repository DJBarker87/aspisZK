import AspisPrivacyCertificate63_70dn
import AspisPrivacyCertificate63_70do
import AspisPrivacyCertificate63_70dr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback49cP PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

def publishingSaltCoordinates70 (q : Nat) : List (Block33 × Nat) :=
  [(.c1Salts,2*q+1),(.c2Salts,2*q+1),(.opening,10+(2*(q/4)+1))]

/-- All three literal publishing salt-reader families are unselected at
Good. The original salt/leaf/replay, read-shape and source-value attachments
are discharged by the concrete suppliers. Only the tested actual read,
published query and literal coordinate remain as local ADDED hypotheses. -/
theorem native_published_salt_coordinates_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u) (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (q : Nat) (query_added : q ∈ pub.queries)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (attempt_added : a.1.1.1 = k.val)
    (coordinate_added : a.1.1.2 ∈ publishingSaltCoordinates70 q) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  simp only [publishingSaltCoordinates70,List.mem_cons,List.not_mem_nil,or_false] at coordinate_added
  rcases coordinate_added with coordinate_added | coordinate_added | coordinate_added
  · obtain ⟨d,projection_added,safe_added⟩ := native_published_c1_salt_slots70 s0 store publish0 x u
      guard_added c2width_added good_added k pub published_added
    exact (safe_added q query_added).2 i a read_added (Prod.ext attempt_added coordinate_added)
  · obtain ⟨d,projection_added,safe_added⟩ := native_published_c2_salt_slots70 s0 store publish0 x u
      guard_added c2width_added good_added k pub published_added
    exact (safe_added q query_added).2 i a read_added (Prod.ext attempt_added coordinate_added)
  · obtain ⟨d,word,ctx,seed,payload_added,salt_added,projection_added,safe_added⟩ :=
      native_published_folded_salt_slots70 s0 store publish0 x u guard_added c2width_added good_added k pub published_added
    exact (safe_added q query_added).2 i a read_added (Prod.ext attempt_added coordinate_added)

#print axioms native_published_salt_coordinates_unselected70
end PTOP.AspisPrivacyCertificate62
