import AspisPrivacyCertificate63_69fc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode c2Code3 rowsCode3 PModel.offset

/-- A stopped actual semantic execution has exactly the first two rows.
ADDED stopped_added is the local outcome, not a comparison assumption. -/
theorem semantic_stopped_count69 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Semantic.Stop)
    (stopped_added : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .stopped why) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1.length = 6 := by
  rcases semantic_trace_cases36s x H attempt coins store r state prior helper pad enc mask with short_added | ⟨hs,⟨sem,success_added⟩,long_added⟩
  · rw [short_added,two_rows_count36s]
  · rw [stopped_added] at success_added
    cases success_added

#print axioms semantic_stopped_count69
end PTOP.AspisPrivacyCertificate62
