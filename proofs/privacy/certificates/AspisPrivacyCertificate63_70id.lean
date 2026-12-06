import AspisPrivacyCertificate63_70hx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

attribute [local irreducible] treeCode semanticCode PModel.offset

/-- Length of the original post-prelude prefix, from the received semantic
outcome at its sole helper site; the C1 forest is counted symbolically. -/
theorem prefix_continuation_exit_length70 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (hist : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (p : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (accepted_added : p.2.outcome = .Accepted ready) :
    (afterPrefixResult36s H d x hist helper padding enc mask p).1.length =
      PModel.offset 18 19 + 1 +
      match (eval H (semanticCode x (nonceId d.coins.1) d.coins p.2.store ready
        (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
        (p.2.trace.map EEvent.read ++ (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate p.2.trace.length e)))
        helper (Semantic.applyPadding padding) enc mask)).2.outcome with
      | .stopped _ => 6
      | .success _ => PModel.offset 18 19 + 45 := by
  rw [prefix_accepted_reads36s H d x hist helper padding enc mask p ready accepted_added,
    List.length_append,c1_full_count36s,semantic_exit_length70]
  rfl

#print axioms prefix_continuation_exit_length70
end PTOP.AspisPrivacyCertificate62
