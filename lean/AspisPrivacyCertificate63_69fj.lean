import AspisPrivacyCertificate63_69fk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode c2Code3 rowsCode3 PModel.offset

/-- Success cannot be the short trace: its compiled C2 attachment alone is
longer than six reads. All arithmetic uses symbolic tree-count suppliers.
ADDED success_added is only the local actual semantic outcome. -/
theorem semantic_success_count69 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success_added : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome = .success sem) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1.length =
      PModel.offset 18 (18+1) + 45 := by
  rcases semantic_trace_cases36s x H attempt coins store r state prior helper pad enc mask with short_added | ⟨hs,_,long_added⟩
  · obtain ⟨hs,before,after,before_count_added,attachment_added⟩ :=
      semantic_c2_source35 x H attempt coins store r state prior helper pad enc mask sem success_added
    have count_added := congrArg List.length attachment_added
    rw [short_added,two_rows_count36s,List.length_append,List.length_append,c2_read_count69] at count_added
    have tree_size_added := c2_count_large69
    omega
  · rw [long_added,List.length_append,List.length_append,two_rows_count36s,c2_read_count69,rowsCode3_slots]
    omega

#print axioms semantic_success_count69
end PTOP.AspisPrivacyCertificate62
