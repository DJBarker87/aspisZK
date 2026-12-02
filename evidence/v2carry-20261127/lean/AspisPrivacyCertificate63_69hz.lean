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
/-- A genuine producer's actual read has its original tape value, without
Good, freshness, nonbinding or input-validity assumptions. ADDED producer
and indexed-read facts refer to this point's own physical coordinate. -/
theorem native_producer_value69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Fin 28423216)
    (value : State) (e : (Occurrence33 × Bytes) × State)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) value i)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e) : e.2 = value := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let tape : Fin 28423216 → State := fun t => u (.inl t)
  obtain ⟨b,kind,touch_added,classifier_added,value_added⟩ := producer_added
  obtain ⟨r,run_added,history_added⟩ := source_position_native69 s0 store x u
  have touches_added := touch_run38 (sourceShared35 s store) sigma (enc38 s store) id (cut38 store)
    28423216 (guarded33 s store) (fun _ => none) tape r run_added i
  rw [erase_honest38] at touches_added
  change firstTouches30 (sourceShared35 s store)
    (observationTree29 (enc38 s store) id (cut38 store) 28423216 (honestCallGuarded21 s store))
    (fun _ => none) tape sigma i = some b at touch_added
  have at_added := touches_added.1
  rw [touch_added] at at_added
  obtain ⟨event,event_added,first_added,_⟩ := (touchAt_some38 r.evs i.val b).mp at_added.symm
  have same_added := read_added
  rw [history_added,List.getElem?_map,event_added,Option.map_some] at same_added
  have value_event_added := touches_added.2 event event_added first_added
  exact (congrArg Prod.snd (Option.some.inj same_added)).symm.trans
    (value_event_added.symm.trans value_added)

/-- The native source hash at that same literal producer address returns
its original producer value. No Good or input-validity premise. -/
theorem native_producer_hash69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Fin 28423216)
    (value : State) (e : (Occurrence33 × Bytes) × State)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) value i)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some e) :
    nativeHash68 s0 store x u e.1.2 = value := by
  exact (eval_value63 (nativeLabelHash36s (nativeHash68 s0 store x u))
    (guarded33 (withCoins50 s0 (jointCoins62 u)) store) e (List.mem_of_getElem? read_added)).trans
      (native_producer_value69 s0 store x u i value e producer_added read_added)
#print axioms native_producer_value69
#print axioms native_producer_hash69
end PTOP.AspisPrivacyCertificate62
