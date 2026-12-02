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
/-- A genuine producer coordinate is an actual physical native read.
The source producer is the only ADDED local input; no Good, validity,
cache comparison or equality of selected answers is assumed. -/
theorem native_producer_read69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Fin 28423216) (value : State)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) value i) :
    ∃ e, (nativeHistory68 s0 store x u)[i.val]? = some e := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let tape : Fin 28423216 → State := fun t => u (.inl t)
  obtain ⟨b,kind,touch_added,classifier_added,value_added⟩ := producer_added
  obtain ⟨r,run_added,history_added⟩ := source_position_native69 s0 store x u
  have touches_added := (touch_run38 (sourceShared35 s store) sigma (enc38 s store) id (cut38 store)
    28423216 (guarded33 s store) (fun _ => none) tape r run_added i).1
  rw [erase_honest38] at touches_added
  change firstTouches30 (sourceShared35 s store)
    (observationTree29 (enc38 s store) id (cut38 store) 28423216 (honestCallGuarded21 s store))
    (fun _ => none) tape sigma i = some b at touch_added
  rw [touch_added] at touches_added
  obtain ⟨e,event_added,_,_⟩ := (touchAt_some38 r.evs i.val b).mp touches_added.symm
  refine ⟨(e.ra,e.val),?_⟩
  rw [history_added,List.getElem?_map,event_added]
  rfl
#print axioms native_producer_read69
end PTOP.AspisPrivacyCertificate62
