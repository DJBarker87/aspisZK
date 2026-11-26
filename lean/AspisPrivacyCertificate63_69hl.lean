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
/-- Exact source hash presentation, kept symbolic at the first-touch hash. -/
theorem source_hash_firstTouch69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (b : Bytes) : sourceHash35 s store cut tape sigma b =
      firstTouchHash29 (sourceShared35 s store) (enc38 s store) 28427056
        (honestCallGuarded21 s store) cut tape sigma (enc38 s store b) := by
  unfold sourceHash35
  rfl

/-- A whole-domain source has an actual first-touch coordinate retaining
its literal source address. The original domain membership and validity
are the only ADDED local facts; the coordinate is not assumed. -/
theorem source_whole_producer_address69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (b : Bytes)
    (whole_added : b ∈ sourceWhole35 s store cut tape sigma) :
    ∃ (i : Fin 28427056) (a : ↥(sourceAddresses35 s store)) (kind : WholeKind30),
      firstTouches30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) id cut 28427056 (honestCallGuarded21 s store))
        (fun _ => none) tape sigma i = some a ∧ a.val = b ∧
      wholeClassifier35 s.publicInput.pubBytes.length Subtype.val (sourceShared35 s store)
        (observationTree29 (enc38 s store) id cut 28427056 (honestCallGuarded21 s store)) sigma tape i = some kind ∧
      tape i = sourceHash35 s store cut tape sigma b := by
  have member_added : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  have shared_added : sourceShared35 s store =
      {ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store) s.publicInput.pubBytes} := by
    simp only [sourceShared35,ComposeP.recode,dite_eq_left member_added]
    rfl
  rw [source_hash_firstTouch69]
  exact whole_producer65 s.publicInput guard_added (sourceAddresses35 s store) (sourceAnchor35 s store)
    member_added (sourceShared35 s store) shared_added 28427056 (honestCallGuarded21 s store)
    cut tape sigma b whole_added
#print axioms source_hash_firstTouch69
#print axioms source_whole_producer_address69
end PTOP.AspisPrivacyCertificate62
