import AspisPrivacyCertificate62t22
import AspisPrivacyCertificate62t3
import AspisPrivacyCertificate62u1
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] gameTree62

/-- The finite observer accepts raw public outputs by their lossless encoding. -/
def rawObserver62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2) :
    TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2 :=
  ⟨d.before,fun o r => d.after (encodeObs62 s0 store publish0 o) r⟩

theorem g0_finite_raw62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (x : Space ↥(AD57 s0 store) State PC50 28423216) :
    G0 (gameFinite62 s0 store publish0) d x =
      G0 (gameTree62 s0 store publish0) (rawObserver62 s0 store publish0 d) x := by
  simp only [G0,gameFinite62,real_map62,rawObserver62]

theorem hit_finite_raw62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (x : Space ↥(AD57 s0 store) State PC50 28423216) :
    PrivacyGame.Chain.Hit (S57 s0 store) (gameFinite62 s0 store publish0) (detFinite62 s0 store publish0) d x ↔
      PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store)
        (rawObserver62 s0 store publish0 d) x := by
  have val := encodeObs_val62 s0 store publish0
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 x.2.1) (fun _ => none) x.2.2
      (sharedContext (S57 s0 store) x.1)).output
    (fresh_supported62 s0 store publish0 x.2.1 (fun _ => none) x.2.2 _)
  let r := fresh (S57 s0 store) (gameTree62 s0 store publish0 x.2.1) (fun _ => none) x.2.2
    (sharedContext (S57 s0 store) x.1)
  have hiddenEq : Hidden (S57 s0 store) (detFinite62 s0 store publish0)
      (encodeObs62 s0 store publish0 r.output) r.cache =
      Hidden (S57 s0 store) (detGame62 s0 store) r.output r.cache := by
    funext a
    unfold Hidden detFinite62
    rw [val]
  simp only [PrivacyGame.Chain.Hit,freshRun,gameFinite62,fresh_map62,rawObserver62]
  change touchedTree (Hidden (S57 s0 store) (detFinite62 s0 store publish0)
      (encodeObs62 s0 store publish0 r.output) r.cache)
      (d.after (encodeObs62 s0 store publish0 r.output) (real d.before x.1)) (complete r.cache x.1) ↔ _
  rw [hiddenEq]

/-- The exact remaining Hit transport on the finite observation carrier. -/
def HitTransportFiniteRemaining62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) : Prop :=
  mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
    (PrivacyGame.Chain.Hit (S57 s0 store) (gameFinite62 s0 store publish0) (detFinite62 s0 store publish0) d) ≤
      roundHitMass62 s0 store publish0 (rawObserver62 s0 store publish0 d) nu

/-- ADDED named premise `raw_transport_added` is exactly the open raw transport;
this lemma discharges only the finite encoding layer. -/
theorem hitTransportFinite_of_raw62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (raw_transport_added : HitTransportRemaining62 s0 store publish0 (rawObserver62 s0 store publish0 d) mu nu) :
    HitTransportFiniteRemaining62 s0 store publish0 d mu nu := by
  unfold HitTransportFiniteRemaining62
  have eq := mass_event_congr62
    (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu) _ _
    (hit_finite_raw62 s0 store publish0 d)
  rw [eq]
  exact raw_transport_added
#print axioms g0_finite_raw62
#print axioms hit_finite_raw62
#print axioms hitTransportFinite_of_raw62
end PTOP.AspisPrivacyCertificate62
