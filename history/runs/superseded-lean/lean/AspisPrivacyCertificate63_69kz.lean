import AspisPrivacyCertificate63_69je
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Query root consumes the original completed opening row 30 advance. -/
theorem query_root_operand_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck_added : publicPrecheck21 s = true)
    (p : ScannedAttempt36s (sourceHash35 s store cut tape sigma) s store) :
    ∃ q : OpeningRowPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma),
      openingPointAddress36s q ∈ sourceWhole35 s store cut tape sigma ∧
      openingRowSite36s q = (p.attempt,.opening 30 2) ∧
      (scannerQuery36s (sourceHash35 s store cut tape sigma) s store p).1 =
        sourceHash35 s store cut tape sigma (openingPointAddress36s q) := by
  let H := sourceHash35 s store cut tape sigma
  let rail := sourceOpeningFullRail36s s store cut tape sigma precheck_added p
  let q : OpeningRowPoint36s H s store (sourceWhole35 s store cut tape sigma) :=
    ⟨rail,3,(by change 3 < 4; omega),⟨2,by decide⟩⟩
  refine ⟨q,(rail.reads.2 3 (by change 3 < 4; omega)).2,rfl,?_⟩
  exact (scanner_before36s H s store p).symm

/-- Exact query windows, including the pre-read unused scanner suffix. -/
theorem query_window_value69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (guard_added : sourcePublicCheck s.publicInput = true) (p : QueryPoint36s H s store) :
    windows56 s.publicInput.pubBytes.length (queryPointAddress36s p) =
      [match p with
       | .root q => (scannerQuery36s H s store q).1
       | .pair q i _ _ => advanceOrbit35 H (H (scannerRoot36s H s store q)) i] := by
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (query_point_shape36s H s store p)]
  cases p with
  | root q =>
    change [stateAt56 (scannerRoot36s H s store q) 0] = _
    exact congrArg (fun st : State => [st]) (source_opening_state_read56 _ _ _)
  | pair q i ib phase =>
    cases phase
    · change [stateAt56 (challengeInput _) 0] = _
      exact congrArg (fun st : State => [st]) (squeeze_state_read56 _)
    · change [stateAt56 (advanceInput _) 0] = _
      exact congrArg (fun st : State => [st]) (advance_state_read56 _)

/-- Original bounded query predecessor is root at zero and previous advance thereafter. -/
theorem query_orbit_operand_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck_added : publicPrecheck21 s = true)
    (p : ScannedAttempt36s (sourceHash35 s store cut tape sigma) s store)
    (i : Nat) (bound_added : i ≤ 8) :
    ∃ q : QueryPoint36s (sourceHash35 s store cut tape sigma) s store,
      queryPointAddress36s q ∈ sourceWhole35 s store cut tape sigma ∧
      queryPointSite36s q = (p.attempt,match i with | 0 => .queryAbsorb | n+1 => .queryPair n 1) ∧
      advanceOrbit35 (sourceHash35 s store cut tape sigma)
        (sourceHash35 s store cut tape sigma (scannerRoot36s (sourceHash35 s store cut tape sigma) s store p)) i =
        sourceHash35 s store cut tape sigma (queryPointAddress36s q) := by
  have domain_added := source_scanner_orbit_domain36s s store cut tape sigma precheck_added p
  cases i with
  | zero => exact ⟨.root p,domain_added.1,rfl,rfl⟩
  | succ n => exact ⟨.pair p n (by omega) true,domain_added.2 n (by omega),rfl,rfl⟩

#print axioms query_root_operand_point69
#print axioms query_window_value69
#print axioms query_orbit_operand_point69
end PTOP.AspisPrivacyCertificate62
