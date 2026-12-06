import AspisPrivacyCertificate63_65c

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

def GoodSpace65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (v : Space ↥(AD57 s0 store) State PC50 28423216) : Prop :=
  ¬collision62 s0 store publish0 v.2.1 (sharedContext (S57 s0 store) v.1) v.2.2 ∧ Dc v.2.1

/-- Explicit decision arguments retain both definitions' indicator instances. -/
theorem indicator_any65 (p q : Prop) (dp : Decidable p) (dq : Decidable q)
    (same_added : p ↔ q) (a : ℚ) : @ite ℚ p dp a 0 = @ite ℚ q dq a 0 := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (same_added.mp hp)]
  · rw [if_neg hp,if_neg (fun hq => hp (same_added.mpr hq))]

/-- Exact joint-law transport of restricted Hit. The sole ADDED premise is
walletKeys_added, the already retained wallet product law. -/
theorem hitMassGood65 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun v => GoodSpace65 s0 store publish0 Dc v ∧
        PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d v) =
      roundHitMassGood65 s0 store publish0 Dc d nu := by
  rw [(productWeight63 s0 store mu nu isKey h walletKeys_added)
    (fun v => GoodSpace65 s0 store publish0 Dc v ∧
      PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d v)]
  unfold roundHitMassGood65
  apply congrArg mean
  funext x
  apply Finset.sum_congr rfl
  intro u _
  have event :
      (GoodSpace65 s0 store publish0 Dc (x,jointCoins62 u,fun i => u (.inl i)) ∧
        PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d
          (x,jointCoins62 u,fun i => u (.inl i))) ↔
      (Good65 s0 store publish0 Dc x u ∧
        AspisRR.Round147.Hit (fun b => b = s0.publicInput.pubBytes)
          (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62) (sharedHash62 s0 store x)
          (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
          (post62 s0 store d x (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2)) := by
    change (Good65 s0 store publish0 Dc x u ∧ _) ↔ _
    rw [hit_point63]
    exact and_congr Iff.rfl (and_iff_right (hitCode_noalias63 s0 store publish0 x u))
  exact indicator_any65 _ _ _ _ event _


/-- The finite observation encoding preserves the restricted event too. -/
theorem hitMassGoodFinite65 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun v => GoodSpace65 s0 store publish0 Dc v ∧
        PrivacyGame.Chain.Hit (S57 s0 store) (gameFinite62 s0 store publish0) (detFinite62 s0 store publish0) d v) =
      roundHitMassGood65 s0 store publish0 Dc (rawObserver62 s0 store publish0 d) nu := by
  rw [← hitMassGood65 s0 store publish0 Dc (rawObserver62 s0 store publish0 d) mu nu isKey h walletKeys_added]
  unfold mass
  apply Finset.sum_congr rfl
  intro v _
  exact indicator_any65 _ _ _ _
    (and_congr (Iff.rfl (a := GoodSpace65 s0 store publish0 Dc v))
      (hit_finite_raw62 s0 store publish0 d v)) _

#print axioms hitMassGood65
#print axioms hitMassGoodFinite65
end PTOP.AspisPrivacyCertificate62
