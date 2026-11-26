import AspisPrivacyCertificate63_69fw
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
/-- The original ten-round and round-nine-only restrictions on a result. -/
def ArithmeticShape69 (o : Result4) : Prop :=
  (∀ r, o.cut = .sumcheck (.boundary r) → r < 10) ∧
  (∀ r, o.cut = .sumcheck (.extraMask r) → r = 9)
/-- Actual suffix paths supply their original index restrictions, for every
oracle and semantic input. No validity or branch condition is added. -/
theorem suffix_arithmetic_shape69 {C : Type} (a : Arith421 C) (columns : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (prior : AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun) :
    ArithmeticShape69 (eval H (suffixCode4 (liftArith421 a) columns sem x prior)).2 := by
  obtain ⟨o,path_added,execution_added⟩ := suffixCode4_eval (liftArith421 a) columns sem x H prior
  rw [execution_added]
  cases hc : o.cut with
  | some why =>
    simp only [hc]
    constructor
    · intro r cut_added
      change Cut4.sumcheck why = .sumcheck (.boundary r) at cut_added
      cases cut_added
      exact (boundary_range21 _ _ _ _ _ _ _ _ _ path_added r hc).2
    · intro r cut_added
      change Cut4.sumcheck why = .sumcheck (.extraMask r) at cut_added
      cases cut_added
      exact extra_only_round9_21 _ _ _ _ _ _ _ _ _ path_added r hc
  | none =>
    simp only [hc,finishCircle4]
    split <;> constructor <;> intro r cut_added <;> cases cut_added
/-- The material match also supplies these constraints on every earlier cut. -/
theorem after_arithmetic_shape69 {C : Type} (a : Arith421 C) (d : AttemptData) (x : AspisRR.Public)
    (H : Hash) (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun) :
    ArithmeticShape69 (eval H (afterPrefix4 (liftArith421 a) d x helper pad enc mask p)).2 := by
  unfold afterPrefix4
  split
  · constructor <;> intro r cut_added <;> cases cut_added
  · exact suffix_arithmetic_shape69 _ _ _ _ _ _
#print axioms suffix_arithmetic_shape69
#print axioms after_arithmetic_shape69
end PTOP.AspisPrivacyCertificate62
