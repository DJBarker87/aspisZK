import AspisPrivacyCertificate63_69fw
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- The native opening stage preserves its actual arithmetic result, and
adds no opening on an earlier cut. No branch or success premise. -/
theorem after_opening_shape69 {C : Type} (a : Arith5 C) (d : AttemptData) (x : AspisRR.Public)
    (H : Hash) (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    (eval H (afterPrefix6 a d x helper pad enc mask p)).2.priorResult = p.2 ∧
    (p.2.cut ≠ .success → (eval H (afterPrefix6 a d x helper pad enc mask p)).2.opening = none) := by
  constructor
  · unfold afterPrefix6
    split <;> simp only [eval_bind,eval]
  · intro cut_added
    have absent_added : openingMaterial6 d x p.1 helper pad enc mask p.2 = none := by
      cases hc : p.2.cut with
      | «prefix» => simp only [openingMaterial6,hc]
      | sumcheck why => simp only [openingMaterial6,hc]
      | equalCirclePoints => simp only [openingMaterial6,hc]
      | success => exact False.elim (cut_added hc)
    simp only [afterPrefix6,absent_added,eval]
#print axioms after_opening_shape69
end PTOP.AspisPrivacyCertificate62
