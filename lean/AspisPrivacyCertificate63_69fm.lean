import AspisPrivacyCertificate63_69fl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode PModel.offset

/-- An accepted prelude's exact suffix count, including the C1 start and
all successful/stopped semantic outcomes. ADDED accepted_added is local. -/
theorem prefix_accepted_count69 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (history : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (accepted_added : r.2.outcome = .Accepted ready) :
    (afterPrefixResult36s H d x history helper padding enc mask r).1.length =
      (PModel.offset 18 (18+1)+1) +
      semanticCount69 (eval H (semanticCode x (nonceId d.coins.1) d.coins r.2.store ready
        (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
        (r.2.trace.map EEvent.read ++ (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate r.2.trace.length e))) helper (Semantic.applyPadding padding) enc mask)).2.outcome := by
  rw [prefix_accepted_reads36s H d x history helper padding enc mask r ready accepted_added,
    List.length_append,c1_full_count36s,semantic_read_count69]

#print axioms prefix_accepted_count69
end PTOP.AspisPrivacyCertificate62
