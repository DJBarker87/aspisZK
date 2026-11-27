import AspisPrivacyCertificate63_69fc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

def arithmeticCount69 : Cut4 → Nat
  | .prefix => 0
  | .sumcheck why => 3 * sumCount4 10 0 (some why)
  | .equalCirclePoints | .success => 36

/-- Every actual sumcheck/circle cut determines the complete arithmetic
suffix count. SumPath4 supplies row counts; no concrete rounds are reduced. -/
theorem arithmetic_suffix_count69 {C : Type} (a : Arith4 C) (columns : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) (prior : AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun) :
    (eval H (suffixCode4 a columns sem x prior)).1.length =
      arithmeticCount69 (eval H (suffixCode4 a columns sem x prior)).2.cut := by
  obtain ⟨o,path_added,execution_added⟩ := suffixCode4_eval a columns sem x H prior
  have rows_added := (sumcheck_count4 a columns sem x H 10 0 (initialCursor4 a columns sem) o path_added).1
  rw [execution_added]
  cases cut_added : o.cut with
  | some why =>
    simp only [cut_added,finishSum4,arithmeticCount69,rows_length4]
    rw [rows_added,cut_added]
  | none =>
    rw [cut_added] at rows_added
    simp only [sumCount4] at rows_added
    simp only [cut_added,rows_length4,List.length_append,List.length_cons,List.length_nil,rows_added,
      finishCircle4]
    split <;> rfl

/-- A missing semantic material adds no arithmetic reads; every other
branch reuses the native sumcheck/circle count above. No premise is added. -/
theorem after_arithmetic_count69 {C : Type} (a : Arith4 C) (d : AttemptData) (x : AspisRR.Public)
    (H : Hash) (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × AspisRR.Repaired.JointCall PVSim.Round23.Provenance.SRun) :
    (eval H (afterPrefix4 a d x helper pad enc mask p)).1.length =
      arithmeticCount69 (eval H (afterPrefix4 a d x helper pad enc mask p)).2.cut := by
  unfold afterPrefix4
  split
  · rfl
  · exact arithmetic_suffix_count69 _ _ _ _ _ _

#print axioms arithmetic_suffix_count69
#print axioms after_arithmetic_count69
end PTOP.AspisPrivacyCertificate62
