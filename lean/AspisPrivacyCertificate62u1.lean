import AspisPrivacyCertificate62u0

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Observer queries use their actual byte addresses; skips perform no asks. -/
def observerProgram62 {A R : Type} (byteOf : A → Bytes) : {q : Nat} → Tree A State R q → Program Bytes State R
  | _,.done r => .done r
  | _,.skip t => observerProgram62 byteOf t
  | _,.ask _ a k => .ask (byteOf a) (fun b => observerProgram62 byteOf (k b))

theorem observerProgram_budget62 {A R : Type} (byteOf : A → Bytes) (H : Hash) :
    ∀ {q : Nat} (t : Tree A State R q), (eval H (observerProgram62 byteOf t)).1.length ≤ q := by
  intro q t
  induction t with
  | done r => exact Nat.le_refl 0
  | skip t ih => exact ih.trans (Nat.le_succ _)
  | ask m a k ih =>
    change ((eval H (observerProgram62 byteOf (k (H (byteOf a))))).1.length + 1) ≤ _
    exact Nat.succ_le_succ (ih (H (byteOf a)))

def post62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (x : ↥(AD57 s0 store) → State) (o : Option (Observation31 (Pi × List (Bytes × State)))) : Program Bytes State Bool :=
  observerProgram62 Subtype.val (d.after (o.getD (.inr none)) (real d.before x))

/-- The observer suffix uses at most Q2 asks. The established conservative
Q2+1256 charge remains valid for every oracle and every extended observation. -/
theorem post_budget62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (x : ↥(AD57 s0 store) → State) (o : Option (Observation31 (Pi × List (Bytes × State)))) (H : Hash) :
    (eval H (post62 s0 store d x o)).1.length ≤ Q2 + 1256 :=
  (observerProgram_budget62 Subtype.val H (d.after (o.getD (.inr none)) (real d.before x))).trans (by omega)

def jointNu62 (nu : CoinCoord50 → State → ℚ) : J57 → State → ℚ
  | .inl _ => uniform
  | .inr cn => nu cn

/-- The concrete weighted Round147 event to which the game's Hit must still
be transported. No event or product-law identification is assumed here. -/
def roundHitMass62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (nu : CoinCoord50 → State → ℚ) : ℚ :=
  mean (fun x : ↥(AD57 s0 store) → State => ∑ u : J57 → State,
    if ¬AspisRR.Round146.Alias (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
          (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) ∧
        AspisRR.Round147.Hit (fun b => b = s0.publicInput.pubBytes)
          (canonicalDetO39 (fun b => b = s0.publicInput.pubBytes) outputReads62) (sharedHash62 s0 store x)
          (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
          (post62 s0 store d x (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2)
    then pw (jointNu62 nu) u else 0)

/-- Exact remaining transport proposition under the given wallet coin law.
KeysProduct55 is a separate wallet-key-generation hypothesis, not hidden in this definition. -/
def HitTransportRemaining62 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) : Prop :=
  mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
    (PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d) ≤
      roundHitMass62 s0 store publish0 d nu

#print axioms observerProgram_budget62
#print axioms post_budget62
end PTOP.AspisPrivacyCertificate62
