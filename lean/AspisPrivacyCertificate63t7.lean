import AspisPrivacyCertificate63t5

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
attribute [local irreducible] guarded33 gameTree62
/-- First-hit invariance replaces the completed game oracle by its canonical
publication-programmed oracle. The concrete forward-cache supplier is used. -/
theorem game_hit_programmed63 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D)
    (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    let z : Space ↥(AD57 s0 store) State PC50 28427056 := (x,jointCoins62 u,fun i => u (.inl i))
    let r := freshRun (S57 s0 store) (gameTree62 s0 store publish0) z
    PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d z ↔
      touchedTree (Hidden (S57 s0 store) (detGame62 s0 store) r.output r.cache)
        (d.after r.output (real d.before x)) (programmed (detGame62 s0 store) r.output x) := by
  let z : Space ↥(AD57 s0 store) State PC50 28427056 := (x,jointCoins62 u,fun i => u (.inl i))
  let r := freshRun (S57 s0 store) (gameTree62 s0 store publish0) z
  change touchedTree _ _ (PrivacyGame.Chain.complete r.cache x) ↔ touchedTree _ _ _
  apply touched_tree_invariant
  intro a hn
  change PrivacyGame.Chain.complete r.cache x a = programmed (detGame62 s0 store) r.output x a
  cases hd : detGame62 s0 store r.output a with
  | some b =>
    have hc := (b1_extended62 s0 store publish0 (jointCoins62 u) (fun _ _ => True)
      (sharedContext (S57 s0 store) x) (fun i => u (.inl i)) trivial a b hd).2
    change r.cache a = some b at hc
    simp [PrivacyGame.Chain.complete,programmed,hc,hd]
  | none =>
    by_cases hs : a ∈ S57 s0 store
    · have shared := fresh_shared_complete (S57 s0 store) (gameTree62 s0 store publish0 (jointCoins62 u))
        x (fun _ => none) (fun i => u (.inl i)) (by intros; rfl) a hs
      change PrivacyGame.Chain.complete r.cache x a = x a at shared
      simpa only [programmed,hd,Option.getD_none] using shared
    · have hc : r.cache a = none := by
        by_contra hc
        exact hn ⟨hs,hc,hd⟩
      simp [PrivacyGame.Chain.complete,programmed,hc,hd]

#print axioms game_hit_programmed63
end PTOP.AspisPrivacyCertificate62
