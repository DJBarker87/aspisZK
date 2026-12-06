import AspisPrivacyCertificate63_68af

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def limbs68 (a b c d : Nat) : Q4 := fun i => match i.val with
  | 0 => f4 a | 1 => f4 b | 2 => f4 c | _ => f4 d

def fallbackDen68 (second : Bool) : Q4 :=
  qa4 qone4 (qm4 (fallbackParameter4 second) (fallbackParameter4 second))

theorem fallback_den_false68 : fallbackDen68 false = limbs68 3 1 0 0 := by
  funext i
  fin_cases i <;> norm_num [fallbackDen68,fallbackParameter4,qone4,qa4,Semantic.add,
    qm4,ca4,cm4,fs4,fa4,fn4,fm4,f4,limbs68]

theorem fallback_den_true68 : fallbackDen68 true = limbs68 4 1 2 0 := by
  funext i
  fin_cases i <;> norm_num [fallbackDen68,fallbackParameter4,qone4,qa4,Semantic.add,
    qm4,ca4,cm4,fs4,fa4,fn4,fm4,f4,limbs68]

theorem limb_power_one68 (a b c d : Nat) :
    qpow4 (limbs68 a b c d) 1 = limbs68 a b c d := by
  rw [qpow4,qpow4,qm4_one_left68]

#print axioms fallback_den_false68
#print axioms fallback_den_true68
#print axioms limb_power_one68
end PTOP.AspisPrivacyCertificate62
