import AspisPrivacyCertificate63_69lj
import AspisPrivacyCertificate63_69lk
import AspisPrivacyCertificate56fP
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP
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
/-- The original rho points use the same selected scanner orbit index under the ORIGINAL endpoints. -/
theorem native_rho_selected_orbit_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (p : RhoPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (q : RhoPoint36s (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) store)
    (attempt_added : p.source.attempt = q.source.attempt) :
    ∃ n, n ≤ 8 ∧
      p.state = advanceOrbit35 (nativeHash68 s0 store x u)
        (nativeHash68 s0 store x u (scannerRoot36s (nativeHash68 s0 store x u)
          (withCoins50 s0 (jointCoins62 u)) store p.source)) n ∧
      q.state = advanceOrbit35 (nativeHash68 s0 store x v)
        (nativeHash68 s0 store x v (scannerRoot36s (nativeHash68 s0 store x v)
          (withCoins50 s0 (jointCoins62 v)) store q.source)) n := by
  exact scanner_selected_orbit_pair69 _ _ 8 _ _ [] p.positions q.positions p.state q.state
    (native_scanner_squeezes69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added class_added overlap_added p.source q.source attempt_added)
    p.accepted q.accepted

/-- Every original rho phase has exactly its original state or absorbed-state window. -/
theorem rho_window_value69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (guard_added : sourcePublicCheck s.publicInput = true) (p : RhoPoint36s H s store) :
    windows56 s.publicInput.pubBytes.length (rhoPointAddress36s p) =
      [if p.phase.val = 0 then p.state else H (OpeningFrame5.absorb p.state 32 []).address] := by
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (rho_point_shape36s H s store p),
    winOff_rawPhase56 _ _ (winOff_open_kinds56 _).2.1 p.phase]
  simp only [Option.toList_some,List.map_cons,List.map_nil]
  congr 1
  unfold rhoPointAddress36s rawPhase36s
  by_cases zero_added : p.phase.val = 0
  · rw [if_pos zero_added,if_pos zero_added]
    exact source_opening_state_read56 _ _ _
  · rw [if_neg zero_added,if_neg zero_added]
    by_cases two_added : p.phase.val = 2
    · simp only [two_added,decide_true,phaseInput35,ite_true]
      exact advance_state_read56 _
    · simp only [two_added,decide_false,phaseInput35,ite_false]
      exact squeeze_state_read56 _
#print axioms native_rho_selected_orbit_pair69
#print axioms rho_window_value69
end PTOP.AspisPrivacyCertificate62
