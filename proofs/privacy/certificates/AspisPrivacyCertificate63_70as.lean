import AspisPrivacyCertificate63_70aj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

/-- Native publishing query positions and acceptance, with their eight
squeeze comparisons discharged internally. The only ADDED synchronization
inputs remain literal original opening segments at equal physical offsets. -/
theorem native_stage_query_control70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (k l : Nat) (left_target right_target : Store) (p q : Publication)
    (left_stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k left_target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k left_target) p)
    (right_stage_added : Stage27 (nativeHash68 s0 store x v)
      (attemptInput27 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) l right_target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data l right_target) q)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_segment_added : nativeHistory68 s0 store x u = left_before ++ markReads36s k .opening 0
      (nativeAfterBlock36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k left_target .opening) ++ left_after)
    (right_segment_added : nativeHistory68 s0 store x v = right_before ++ markReads36s l .opening 0
      (nativeAfterBlock36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) l right_target .opening) ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    positions40 (nativeReader62 (nativeHistory68 s0 store x u) k) =
      positions40 (nativeReader62 (nativeHistory68 s0 store x v) l) ∧
    accepted40 (nativeReader62 (nativeHistory68 s0 store x u) k) =
      accepted40 (nativeReader62 (nativeHistory68 s0 store x v) l) := by
  apply positions40_squeeze_dependencies70
  exact native_stage_query_squeezes70 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added k l left_target right_target p q left_stage_added right_stage_added
    left_before left_after right_before right_after left_segment_added right_segment_added offset_added overlap_added

#print axioms native_stage_query_control70
end PTOP.AspisPrivacyCertificate62
