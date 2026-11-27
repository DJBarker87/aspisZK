import AspisPrivacyCertificate63_70la
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

theorem native_publishing_replay_readers70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) :
    ∀ c ∈ replayCoordinates70 pu,
      nativeReader62 (nativeHistory68 s0 store x u) k.val c.1 c.2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val c.1 c.2 := by
  have transcript := (native_publishing_transcript_answers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv).1
  have forest := native_publishing_forest_readers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have precommit := native_publishing_precommit_head70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have binding := native_publishing_binding_head70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  intro c member
  simp only [replayCoordinates70,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (member | member) | member | member
  · obtain ⟨t,tm,rfl⟩ := List.mem_map.mp member
    exact transcript t (List.mem_range.mp tm)
  · exact forest c member
  · subst c; exact precommit
  · subst c; exact binding

theorem native_publishing_head_assembly70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) : PublishingHeadAssembly70 s0 store publish0 := by
  intro x u v gu gv cl overlap k pu pv hu hv
  exact ⟨native_publishing_precommit_head70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv,
    native_publishing_binding_head70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv⟩

#print axioms native_publishing_replay_readers70
#print axioms native_publishing_head_assembly70
end PTOP.AspisPrivacyCertificate62
