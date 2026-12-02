import AspisPrivacyCertificate63t6e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate57cP PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
open PTOP.AspisPrivacyCertificate58dP
open AspisV8PairedCommitment
open PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeFactor38P
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate58dP PTOP.ComposeWidths35P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ
set_option maxHeartbeats 800000
/-- Join the raw position result to the accepted exact finite game cache. -/
theorem fresh_sim_position63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    ∃ r : Res38 ↥(AD57 s0 store) CallResult21,
      posRun38 (S57 s0 store) (enc57 s0 store) (sharedContext (S57 s0 store) x) 28423216
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store) (fun _ => none) (fun i => u (.inl i)) = some r ∧
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) =
        (r.evs.map (fun e => (e.ra.2,e.val)),some (emit62 (withCoins50 s0 (jointCoins62 u)) publish0
          (r.evs.map (fun e => (e.ra,e.val)),r.out))) ∧
      (fresh (S57 s0 store) (gameTree62 s0 store publish0 (jointCoins62 u)) (fun _ => none)
        (fun i => u (.inl i)) (sharedContext (S57 s0 store) x)).cache = r.cache ∧
      (fresh (S57 s0 store) (gameTree62 s0 store publish0 (jointCoins62 u)) (fun _ => none)
        (fun i => u (.inl i)) (sharedContext (S57 s0 store) x)).output =
          emit62 (withCoins50 s0 (jointCoins62 u)) publish0 (r.evs.map (fun e => (e.ra,e.val)),r.out) := by
  obtain ⟨r,hr,raw⟩ := raw_position63 s0 store publish0 x u
  obtain ⟨r',hr',cache,out⟩ := fresh_extended62 s0 store publish0 (jointCoins62 u)
    (sharedContext (S57 s0 store) x) (fun i => u (.inl i))
  have eq : r' = r := Option.some.inj (hr'.symm.trans hr)
  subst r'
  exact ⟨r,hr,raw,cache,out⟩

#print axioms fresh_sim_position63
end PTOP.AspisPrivacyCertificate62
