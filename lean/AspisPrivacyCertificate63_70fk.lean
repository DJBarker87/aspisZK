import AspisPrivacyCertificate63_70fi

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35


/-- Scanner advance answers identify the same original attempt and exact
successor orbit index. All eight pairs and the endpoint are retained. -/
theorem scanner_advance_successor70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (producer_bound_added : i < 8) (bound_added : j ≤ 8)
    (value_added : sourceHash35 s store cut u sigma (advanceInput
      (advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store p)) i)) =
      advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store q)) j) :
    p.attempt = q.attempt ∧ j = i+1 := by
  have keys_added := source_scanner_pairs_key36s s store cut u sigma guard_added precheck_added safe_added p q
    (i+1) j (by omega) bound_added false false (congrArg (fun st => phaseInput35 st false) value_added)
  exact ⟨keys_added.1,keys_added.2.1.symm⟩

/-- Any original scanner pair consuming an original scanner advance must
be the next pair of the same attempt. No sampler acceptance, history equality
or public-output premise is assumed. -/
theorem scanner_advance_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : ScannedAttempt36s (sourceHash35 s store cut u sigma) s store)
    (i j : Nat) (producer_bound_added : i < 8) (bound_added : j < 8) (phase : Bool)
    (window_added : sourceHash35 s store cut u sigma (advanceInput
      (advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store p)) i)) ∈
      windows56 s.publicInput.pubBytes.length (phaseInput35 (advanceOrbit35 (sourceHash35 s store cut u sigma)
        (sourceHash35 s store cut u sigma (scannerRoot36s (sourceHash35 s store cut u sigma) s store q)) j) phase)) :
    p.attempt = q.attempt ∧ j = i+1 := by
  have same_added := phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ phase window_added
  have value_added := (phase_key35 _ _ phase phase same_added).1.symm
  exact scanner_advance_successor70 s store cut u sigma guard_added precheck_added safe_added p q i j
    producer_bound_added (by omega) value_added

#print axioms scanner_advance_successor70
#print axioms scanner_advance_consumer70
end PTOP.AspisPrivacyCertificate62
