import AspisPrivacyCertificate62q0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate58dP PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure recording and output selection preserve the direct memo simulator's
whole log, for every initial cache and tape. No source carrier is unfolded. -/
theorem run_outputProgram_log62 {O P : Type} (S : Bytes → Prop) (H : Bytes → State)
    (U : Nat → State) : ∀ (p : Code33 O) (emit : Trace62 × O → P)
    (own : AspisV8PairedCommitment.Table Bytes State) (j : Nat),
    (AspisRR.Round146.run false S H (fun _ => none) U (toCode58 (erase33 (outputProgram62 p emit))) own j).1 =
      (AspisRR.Round146.run false S H (fun _ => none) U (toCode58 (erase33 p)) own j).1 := by
  intro p
  induction p with
  | done o => intro emit own j; rfl
  | ask ra k ih =>
    intro emit own j
    rw [outputProgram_ask62]
    cases hown : own ra.2 <;>
      simp only [toCode58,erase33,AspisRR.Round146.run,Bool.false_eq_true,ite_false,hown,ih]

#print axioms run_outputProgram_log62
end PTOP.AspisPrivacyCertificate62
