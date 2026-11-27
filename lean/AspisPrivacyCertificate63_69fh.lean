import AspisPrivacyCertificate63_69fc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

def openingCount69 : Option OpeningResult6 → Nat
  | none => 0
  | some o => addedSlots6 o.cut

/-- The ORIGINAL opening result fixes all reads, including the full
query scanner on exhaustion and both allocation cuts. Its symbolic slot
supplier is reused; no success, width or comparison premise is added. -/
theorem after_opening_count69 {C : Type} (a : Arith5 C) (d : AttemptData) (x : AspisRR.Public)
    (H : Hash) (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    (eval H (afterPrefix6 a d x helper pad enc mask p)).1.length =
      openingCount69 (eval H (afterPrefix6 a d x helper pad enc mask p)).2.opening := by
  unfold afterPrefix6
  split
  · rfl
  · simp only [eval_bind,eval,List.append_nil,openingCount69]
    exact openingCode_exact_slots _ _ _ _ _ _ _ _ _

#print axioms after_opening_count69
end PTOP.AspisPrivacyCertificate62
