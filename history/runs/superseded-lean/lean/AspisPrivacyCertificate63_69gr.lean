import AspisPrivacyCertificate63_69gq
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- Pure transport of the true flag through an explicit optional value. -/
theorem option_true_iff69 (o : Option Bool) (b : Bool) (value_added : o = some b) :
    o = some true ↔ b = true := by
  rw [value_added]
  simp only [Option.some.injEq]

/-- The source whole classifier is the actual native read's byte kind,
gated by its physical first-touch flag. All run/touch relations are internal;
no Good, freshness or classification premise is added. -/
theorem source_classifier_native69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28427056) :
    wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val
      (sourceShared35 (withCoins50 s0 (jointCoins62 u)) store)
      (observationTree29 (enc38 (withCoins50 s0 (jointCoins62 u)) store) id (cut38 store)
        28427056 (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store))
      (fun _ => x (anchor57 s0 store)) (fun t => u (.inl t)) i =
    if tapeConsumed64 s0 store publish0 x u i.val then
      ((nativeHistory68 s0 store x u)[i.val]?).bind
        (fun a => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2))
    else none := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  obtain ⟨r,run_added,history_added,flags_added⟩ := source_position_flags69 s0 store publish0 x u
  have touches_added := (touch_run38 (sourceShared35 s store) sigma (enc38 s store) id (cut38 store)
    28427056 (guarded33 s store) (fun _ => none) (fun t => u (.inl t)) r run_added i).1
  rw [erase_honest38] at touches_added
  cases event_added : r.evs[i.val]? with
  | none =>
    have touch_none_added : firstTouches30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) id (cut38 store) 28427056 (honestCallGuarded21 s store))
        (fun _ => none) (fun t => u (.inl t)) sigma i = none := by
      rw [touches_added,touchAt38,event_added,Option.bind_none]
    unfold wholeClassifier35
    rw [touch_none_added,Option.bind_none,history_added,List.getElem?_map,event_added,
      Option.map_none,Option.bind_none]
    split <;> rfl
  | some e =>
    have at_added := congrArg (fun bs : List Bool => bs[i.val]?) flags_added
    simp only [List.getElem?_map,event_added,Option.map_some] at at_added
    have consumed_added : tapeConsumed64 s0 store publish0 x u i.val ↔ e.first = true := by
      unfold tapeConsumed64
      exact option_true_iff69 _ _ at_added
    have read_added : (nativeHistory68 s0 store x u)[i.val]? = some (e.ra,e.val) := by
      rw [history_added,List.getElem?_map,event_added,Option.map_some]
    by_cases first_added : e.first = true
    · have touch_added : firstTouches30 (sourceShared35 s store)
          (observationTree29 (enc38 s store) id (cut38 store) 28427056 (honestCallGuarded21 s store))
          (fun _ => none) (fun t => u (.inl t)) sigma i = some e.addr := by
        rw [touches_added,touchAt38,event_added,Option.bind_some,if_pos first_added]
      have address_added := native_touch_address69 s0 store x u i (e.ra,e.val) e.addr read_added touch_added
      unfold wholeClassifier35
      rw [touch_added,Option.bind_some,if_pos (consumed_added.mpr first_added),read_added,Option.bind_some]
      exact congrArg (fun b => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length b)) address_added
    · have touch_none_added : firstTouches30 (sourceShared35 s store)
          (observationTree29 (enc38 s store) id (cut38 store) 28427056 (honestCallGuarded21 s store))
          (fun _ => none) (fun t => u (.inl t)) sigma i = none := by
        rw [touches_added,touchAt38,event_added,Option.bind_some,if_neg first_added]
      unfold wholeClassifier35
      rw [touch_none_added,Option.bind_none,if_neg (fun h => first_added (consumed_added.mp h))]
#print axioms option_true_iff69
#print axioms source_classifier_native69
end PTOP.AspisPrivacyCertificate62
