import AspisPrivacyCertificate63_65t

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58bP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The precise charged-event complement supplies the native source safety
condition. ADDED good_added is the endpoint restriction, not a new row. -/
theorem good_source_safe65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (good_added : Good65 s0 store publish0 Dc x u) :
    ¬sourceBad35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) := by
  intro bad_added
  exact good_added.1 ((collision_extended_old62 s0 store publish0 (jointCoins62 u)
    (sharedContext (S57 s0 store) x) _).mpr
    (game_collision_lane58 s0 store id (jointCoins62 u) x _ bad_added))

/-- On G, equal whole-operand answers have the same native address. This
uses exactly the existing charged event; stream blocks are not compared.
ADDED guard_added is input validity, good_added the endpoint restriction. -/
theorem good_source_injective65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc x u) :
    let s := withCoins50 s0 (jointCoins62 u)
    Set.InjOn (sourceHash35 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store)))
      (sourceWhole35 s store (cut38 store) (fun t => u (.inl t))
        (fun _ => x (anchor57 s0 store))) := by
  exact source_injective35 _ store (cut38 store) _ _ guard_added
    (good_source_safe65 s0 store publish0 Dc x u good_added)

#print axioms good_source_safe65
#print axioms good_source_injective65
end PTOP.AspisPrivacyCertificate62
