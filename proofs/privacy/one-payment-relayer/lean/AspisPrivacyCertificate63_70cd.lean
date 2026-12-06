import AspisPrivacyCertificate63_70br

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P PTOP.ComposeReadback49cP PTOP.ComposeArithmetic27P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Every bounded C2 coordinate has its exact original address and answer
at a publishing stage. This uses the compiled C2 slot supplier and the
symbolic ordinal inverse; no tree numeral is normalized. -/
theorem stage_c2_coordinate_slot70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (l idx : Nat) (level_added : l ≤ 18) (index_added : idx < PModel.width 18 l) :
    (sourceTranscript36s H s k target).1[2*2^18+6+(PModel.offset 18 l+idx)]? = some
      (nativeTreeAddress36s s.publicInput H
        (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
          (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) .c2 l idx,
      PModel.foldRow s.publicInput (Semantic.c2Hash H)
        (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
          (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) l idx) := by
  obtain ⟨hs,rfl,m,mb,j,jb,equal_added,slot_added⟩ := c2_slot47 H s k target pub stage_added
    (PModel.offset 18 l+idx) (offset_lt49 l idx level_added index_added)
  obtain ⟨rfl,rfl⟩ := forest_ordinal_key36s 18 l m idx j index_added jb equal_added
  exact slot_added

#print axioms stage_c2_coordinate_slot70


/-- Every C2 coordinate of an actual reached publishing attempt supplies
its literal physical native read and its original reader value. All segment
and ordinal attachments are discharged, with no Glob38 or stability. -/
theorem native_stage_c2_coordinate70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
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
    let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
    (∃ i : Fin 28423216, (nativeHistory68 s0 store x u)[i.val]? = some
      (((k,.prefixTranscript,2*2^18+6+(PModel.offset 18 l+idx)),nativeTreeAddress36s s.publicInput H d .c2 l idx),
        PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx)) ∧
    nativeReader62 (nativeHistory68 s0 store x u) k .prefixTranscript (2*2^18+6+(PModel.offset 18 l+idx)) =
      PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx := by
  dsimp only
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  apply native_after_slot70 s0 store x u k target precheck_added reached_added .prefixTranscript (Or.inl rfl)
    (2*2^18+6+(PModel.offset 18 l+idx)) (nativeTreeAddress36s s.publicInput H d .c2 l idx,PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx)
  exact stage_c2_coordinate_slot70 _ _ k target pub stage_added l idx level_added index_added

#print axioms native_stage_c2_coordinate70
end PTOP.AspisPrivacyCertificate62
