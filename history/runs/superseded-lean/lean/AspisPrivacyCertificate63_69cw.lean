import AspisPrivacyCertificate63_69cy

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- A source producer's byte kind is the kind of the ACTUAL native read
at its physical index. ADDED facts are that read and its producer witness;
no Good, shape, cache-pattern or cross-run premise is used. -/
theorem native_producer_kind69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State) (value : State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) value i) :
    ∃ kind, wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.1.2) = some kind := by
  obtain ⟨b,kind,touch_added,classifier_added,_⟩ := producer_added
  change firstTouches30 (sourceShared35 (withCoins50 s0 (jointCoins62 u)) store)
    (PTOP.ComposeMemo29P.observationTree29 (enc38 (withCoins50 s0 (jointCoins62 u)) store)
      id (cut38 store) 28427056 (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store))
    (fun _ => none) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) i = some b at touch_added
  have bytes_added := native_touch_address69 s0 store x u i a b read_added touch_added
  refine ⟨kind,?_⟩
  unfold wholeClassifier35 at classifier_added
  change (firstTouches30 (sourceShared35 (withCoins50 s0 (jointCoins62 u)) store)
    (PTOP.ComposeMemo29P.observationTree29 (enc38 (withCoins50 s0 (jointCoins62 u)) store)
      id (cut38 store) 28427056 (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store))
    (fun _ => none) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) i).bind
    (fun b => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length b.val)) = some kind at classifier_added
  rw [touch_added,Option.bind_some,bytes_added] at classifier_added
  exact classifier_added

#print axioms native_producer_kind69
end PTOP.AspisPrivacyCertificate62
