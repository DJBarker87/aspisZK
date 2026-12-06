import QPCModel
import OneSpendFinal

/-! The quick native experiment keeps the original finite observer carrier and
encoding. Equality of the full labelled program justifies this common carrier. -/
noncomputable section
namespace PTOP.QPC
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.OracleProgramOps
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62
open PrivacyGame PrivacyGame.Chain
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem quick_with_coins {C D : Type} (s : CallInputs21 C D) (pc : PC50) :
    withCoins50 (quickModel s) pc = quickModel (withCoins50 s pc) := rfl

theorem coins_sufficient {C D : Type} (s : CallInputs21 C D)
    (sufficient : ∀ c, CheckReached s c → s.publicCheck c = true) (pc : PC50) :
    ∀ c, CheckReached (withCoins50 s pc) c → (withCoins50 s pc).publicCheck c = true :=
  sufficient

def quickNativeG063 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (x : Space ↥(AD57 s0 store) State PC50 28423216) : Bool :=
  let s := withCoins50 (quickModel s0) x.2.1
  let H : Hash := fun b => x.1 (enc57 s0 store b)
  real (d.after (encodeObs62 s0 store publish0
    (nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store))))
    (real d.before x.1)) x.1

theorem quick_native_eq {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (sufficient : ∀ c, CheckReached s0 c → s0.publicCheck c = true)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2) :
    quickNativeG063 s0 store publish0 d = nativeG063 s0 store publish0 d := by
  funext x
  simp only [quickNativeG063, nativeG063, quick_with_coins,
    model_labelled_eq _ (coins_sufficient s0 sufficient x.2.1)]
  rfl

/-- Entire Boolean observer law, for every weight, with no probability premise. -/
theorem quick_native_law_eq {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (sufficient : ∀ c, CheckReached s0 c → s0.publicCheck c = true)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (weight : Space ↥(AD57 s0 store) State PC50 28423216 → ℚ) (b : Bool) :
    mass weight (fun x => quickNativeG063 s0 store publish0 d x = b) =
    mass weight (fun x => nativeG063 s0 store publish0 d x = b) := by
  rw [quick_native_eq s0 store publish0 sufficient d]

#print axioms quick_native_eq
#print axioms quick_native_law_eq
end PTOP.QPC
