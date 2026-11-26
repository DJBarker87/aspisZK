import AspisPrivacyCertificate63_70n

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33

/-- Every classified literal native read is in the original whole-answer
source domain. ADDED inputs identify that actual read and its byte shape;
no producer, freshness or domain membership is assumed. -/
theorem native_classified_domain70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ nativeHistory68 s0 store x u)
    (kind : Kind35) (whole : WholeKind30)
    (shape_added : Shape35 s0.publicInput.pubBytes.length kind a.1.2)
    (whole_added : wholeKind35 kind = some whole) :
    a.1.2 ∈ sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have raw_added := labelled_source_read36s H s store a read_added
  exact whole_read_domain35 s.publicInput.pubBytes.length (sourceAddresses35 s store)
    (sourceAnchor35 s store) (sourceShared35 s store) 28427056 (honestCallGuarded21 s store)
    (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
    (source_cover35 s store) (read_counts21 H s store).2 (a.1.2,a.2) raw_added kind whole
    shape_added whole_added

/-- On Good, equality of a classified native answer with any native whole
source answer identifies their literal addresses. This is the reverse-use
core for output producers; it does not postulate cross-run answer equality.
All ADDED inputs are local validity, Good, read/shape and value attachments. -/
theorem native_classified_value_key70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (a : (Occurrence33 × Bytes) × State)
    (read_added : a ∈ nativeHistory68 s0 store x u)
    (kind : Kind35) (whole : WholeKind30)
    (shape_added : Shape35 s0.publicInput.pubBytes.length kind a.1.2)
    (whole_added : wholeKind35 kind = some whole)
    (b : Bytes)
    (source_added : b ∈ sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)))
    (value_added : a.2 = nativeHash68 s0 store x u b) : a.1.2 = b := by
  have domain_added := native_classified_domain70 s0 store x u a read_added kind whole shape_added whole_added
  have raw_added := labelled_source_read36s (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store a read_added
  have actual_added := eval_value65 (nativeHash68 s0 store x u)
    (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store) (a.1.2,a.2) raw_added
  exact source_injective35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) domain_added source_added
    (actual_added.trans value_added)

#print axioms native_classified_domain70
#print axioms native_classified_value_key70
end PTOP.AspisPrivacyCertificate62
