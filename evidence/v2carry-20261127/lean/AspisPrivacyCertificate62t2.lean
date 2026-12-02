import AspisPrivacyCertificate62t21

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeCollision30P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate58cP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] gameTree62

theorem lawFinite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (pc : (↥(AD57 s0 store) → State) × PC50) :
    SameLaw (uniform : (Fin 28423216 → State) → ℚ)
      (kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameFinite62 s0 store publish0)
          (pc.1, pc.2, u) ∨ collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u)
        (fun u => (fresh (S57 s0 store) (gameFinite62 s0 store publish0 pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output))
      (v58 s0 store pc)
      (fun y => if badI58 s0 store pc y then none else some (gmFinite62 s0 store publish0 pc y)) := by
  intro z
  have hlaw := law62 s0 store publish0 guard hvar c2width pc (z.map Subtype.val)
  have leftAtoms : ∀ u,
      kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameFinite62 s0 store publish0)
          (pc.1,pc.2,u) ∨ collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u)
        (fun u => (fresh (S57 s0 store) (gameFinite62 s0 store publish0 pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output) u = z ↔
      kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0)
          (pc.1,pc.2,u) ∨ collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u)
        (fun u => (fresh (S57 s0 store) (gameTree62 s0 store publish0 pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output) u = z.map Subtype.val := by
    intro u
    simp only [gameFinite62,fresh_map62]
    rw [show (fun u => PrivacyGame.Chain.Alias (S57 s0 store)
        (gameFinite62 s0 store publish0) (pc.1,pc.2,u) ∨
          collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u) =
        (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0) (pc.1,pc.2,u) ∨
          collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u) from by
      funext u; exact propext (or_congr (alias_finite62 s0 store publish0 (pc.1,pc.2,u)) Iff.rfl)]
    rw [kill_map62]
    apply option_encode_atom62
    exact kill_supported62 _ _ _ (fun v => fresh_supported62 s0 store publish0 pc.2 (fun _ => none) v _) u
  have rightAtoms : ∀ y,
      (if badI58 s0 store pc y then none else some (gmFinite62 s0 store publish0 pc y)) = z ↔
      (if badI58 s0 store pc y then none else some (gm62 s0 store publish0 pc y)) = z.map Subtype.val := by
    intro y
    change kill30 (badI58 s0 store pc) (fun y => encodeObs62 s0 store publish0 (gm62 s0 store publish0 pc y)) y = z ↔ _
    rw [kill_map62]
    apply option_encode_atom62
    exact kill_supported62 _ _ _ (model_supported62 s0 store publish0 pc) y
  unfold SameLaw at hlaw
  change mass _ _ = mass _ _
  calc
    _ = mass (uniform : (Fin 28423216 → State) → ℚ) (fun u =>
      kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0)
          (pc.1,pc.2,u) ∨ collision62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u)
        (fun u => (fresh (S57 s0 store) (gameTree62 s0 store publish0 pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output) u = z.map Subtype.val) := by
      exact mass_event_congr62 _ _ _ leftAtoms
    _ = _ := hlaw
    _ = _ := by exact mass_event_congr62 _ _ _ (fun y => (rightAtoms y).symm)

#print axioms lawFinite62
end PTOP.AspisPrivacyCertificate62
