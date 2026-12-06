import AspisPrivacyCertificate63_70bo

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Every C1 coordinate of an actual reached publishing attempt supplies
its literal physical native read and its original reader value. All segment
and ordinal attachments are discharged, with no Glob38 or stability. -/
theorem native_stage_c1_coordinate70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (pub : Publication)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target) pub)
    (l idx : Nat) (level_added : l ≤ 18) (index_added : idx < PModel.width 18 l) :
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    let d := input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready
    (∃ i : Fin 28427056, (nativeHistory68 s0 store x u)[i.val]? = some
      (((k,.prefixTranscript,PModel.offset 18 l+idx),nativeTreeAddress36s s.publicInput H d .c1 l idx),
        PModel.foldRow s.publicInput H d l idx)) ∧
    nativeReader62 (nativeHistory68 s0 store x u) k .prefixTranscript (PModel.offset 18 l+idx) =
      PModel.foldRow s.publicInput H d l idx := by
  dsimp only
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let d := input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready
  apply native_after_slot70 s0 store x u k target precheck_added reached_added .prefixTranscript (Or.inl rfl)
    (PModel.offset 18 l+idx) (nativeTreeAddress36s s.publicInput H d .c1 l idx,PModel.foldRow s.publicInput H d l idx)
  exact stage_c1_coordinate_slot70 _ _ k target pub stage_added l idx level_added index_added

#print axioms native_stage_c1_coordinate70
end PTOP.AspisPrivacyCertificate62
