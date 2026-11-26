import AspisPrivacyCertificate63_69fi
import AspisPrivacyCertificate63_69fj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] semanticCode PModel.offset

def semanticCount69 : Semantic.Outcome → Nat
  | .stopped _ => 6
  | .success _ => PModel.offset 18 (18+1) + 45

/-- The actual semantic outcome fixes its complete read count, supplied by
separate compiled short/long trace arguments. No added premise. -/
theorem semantic_read_count69 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1.length =
      semanticCount69 (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome := by
  cases outcome_added : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome with
  | stopped why =>
    exact semantic_stopped_count69 x H attempt coins store r state prior helper pad enc mask why outcome_added
  | success sem =>
    exact semantic_success_count69 x H attempt coins store r state prior helper pad enc mask sem outcome_added

#print axioms semantic_read_count69
end PTOP.AspisPrivacyCertificate62
