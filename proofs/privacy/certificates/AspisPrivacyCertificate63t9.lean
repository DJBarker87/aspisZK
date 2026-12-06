import AspisPrivacyCertificate63t8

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
open PTOP.AspisPrivacyCertificate39P
attribute [local irreducible] guarded33 gameTree62 extendedCode62 Finset.univ
/-- Pointwise equality of the game Hit and the no-alias Round147 Hit on the
same joint tape, before taking either weighted law. No added premise. -/
theorem hit_point63 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d
      (x,jointCoins62 u,fun i => u (.inl i)) ↔
    ¬AspisRR.Round146.Alias (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) ∧
    AspisRR.Round147.Hit (fun b => b = s0.publicInput.pubBytes)
      (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62) (sharedHash62 s0 store x)
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (post62 s0 store d x (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2) := by
  have na := hitCode_noalias63 s0 store publish0 x u
  rw [and_iff_right na]
  have hg := game_hit_programmed63 s0 store publish0 d x u
  dsimp only at hg
  refine hg.trans ?_
  let r := freshRun (S57 s0 store) (gameTree62 s0 store publish0)
    (x,jointCoins62 u,fun i => u (.inl i))
  let v := sim62 s0 store publish0 (sharedHash62 s0 store x) u
  have hp := hidden_programmed63 s0 store publish0 x u
  have out : v.2 = some r.output := (fresh_sim_cache63 s0 store publish0 x u).1
  have core := observer_touched63 Subtype.val
    (AspisRR.Round139.Hidden (fun b => b = s0.publicInput.pubBytes)
      (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62) v.2
      (AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) v.1))
    (AspisRR.Round139.programmed (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62)
      v.2 (sharedHash62 s0 store x)) (d.after r.output (real d.before x))
  rw [hp.1,hp.2] at core
  change touchedTree (Hidden (S57 s0 store) (detGame62 s0 store) r.output r.cache)
    (d.after r.output (real d.before x)) (programmed (detGame62 s0 store) r.output x) ↔
      AspisRR.Round147.Hit _ _ _ v (post62 s0 store d x v.2)
  unfold AspisRR.Round147.Hit post62
  rw [out]
  rw [out] at core
  simpa only [r,Option.getD_some] using core.symm

#print axioms hit_point63
end PTOP.AspisPrivacyCertificate62
