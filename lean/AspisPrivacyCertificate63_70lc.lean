import AspisPrivacyCertificate63_70lb
import AspisPrivacyCertificate63_70fr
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

theorem native_publishing_replay70 {C D Pi : Type}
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
    replayLogX s0.publicInput pu s0.variant (nativeHash68 s0 store x u s0.publicInput.pubBytes)
      (u (.inr (k,.nonce))) (nativeReader62 (nativeHistory68 s0 store x u) k.val) (nativeReader62 (nativeHistory68 s0 store x u) k.val) =
    replayLogX s0.publicInput pv s0.variant (nativeHash68 s0 store x v s0.publicInput.pubBytes)
      (v (.inr (k,.nonce))) (nativeReader62 (nativeHistory68 s0 store x v) k.val) (nativeReader62 (nativeHistory68 s0 store x v) k.val) := by
  have pubEq := native_publishing_publication70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have readerEq := native_publishing_replay_readers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have nonce := published_nonce_overlap69 s0 store publish0 x u v k pu cl hu overlap
  rw [native_anchor70,native_anchor70,nonce,←pubEq]
  apply replayLog_dependencies70
  · intro t tb
    apply readerEq (transcriptCoordinateX t)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_range.mpr tb,rfl⟩))
  · intro c cm
    exact readerEq c (List.mem_append_left _ (List.mem_append_right _ cm))
  · exact readerEq (.precommit,0) (by simp [replayCoordinates70])
  · exact readerEq (.sourceBinding,1) (by simp [replayCoordinates70])

/-- Complete native publishing output on the ORIGINAL raw overlap domain;
no publication, replay, stability, or other construction premise remains. -/
theorem native_publishing_overlap70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) : PublishingOverlap70 s0 store publish0 := by
  intro x u v gu gv cl overlap k pu hu
  obtain ⟨precheck,target,reached,stage⟩ := native_published_stage63 (withCoins50 s0 (jointCoins62 u)) store
    (nativeHash68 s0 store x u) k pu hu
  have range := reached_range50 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k target reached
  let kfin : Fin 8 := ⟨k,by omega⟩
  obtain ⟨pv,hv⟩ := published_same_class69 s0 store x u v kfin pu cl hu
  exact published_output_dependencies70 s0 store publish0 x u v kfin pu pv cl hu hv overlap
    (native_publishing_publication70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap kfin pu pv hu hv)
    (native_publishing_replay_readers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap kfin pu pv hu hv)

theorem native_publishing_same_cell70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) : PublishingCell70 s0 store publish0 :=
  publishing_same_cell70 s0 store publish0 (native_publishing_overlap70 s0 store publish0 guard_added c2width_added)

theorem native_cellOutputGood70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    CellOutputGood68 s0 store publish0 Dc67
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)) :=
  cellOutputGood70 s0 store publish0 (native_publishing_overlap70 s0 store publish0 guard_added c2width_added)

#print axioms native_publishing_replay70
#print axioms native_publishing_overlap70
#print axioms native_publishing_same_cell70
#print axioms native_cellOutputGood70
end PTOP.AspisPrivacyCertificate62
