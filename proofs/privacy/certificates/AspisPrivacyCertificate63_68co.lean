import AspisPrivacyCertificate63_68cg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] treeCode c2Code3 rowsCode3 stepCode3

theorem step_count68 (x : AspisRR.Public) (H : Hash) (state : State)
    (row : Nat) (tag : Fin 256) (payload : Bytes) :
    (eval H (stepCode3 x state row tag payload)).1.length = 3 := by
  rw [step_reads35]
  rfl

/-- Exact semantic log length for the fixture callbacks, for any hash and
starting state. The original C2 tree and all fifteen rows remain present. -/
theorem zero_semantic_count68 (x : AspisRR.Public) (H : Hash) (attempt : Nat)
    (coins : Coins) (store : Store) (ready : Ready) (state : State) (prior : List PVSim.PreludeJoin.EEvent)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (semanticCode x attempt coins store ready state prior zeroHelper68
      (Semantic.applyPadding zeroPadding68) enc mask)).1.length = PModel.offset 18 19+45 := by
  simp only [semanticCode,eval_bind,zeroHelper68,zero_padding68,List.length_replicate,
    ne_eq,not_true_eq_false,ite_false,zero_sum68,eval,List.append_nil,List.length_append,
    step_count68,rowsCode3_slots]
  rw [show (eval H (c2Code3 x _ 18)).1.length = PModel.offset 18 19 from
    native_tree_count36s x H _ .c2 18]
  rfl

/-- The original accepted C1/semantic prefix has a fixed length at the
fixture callbacks. Only accepted_added is a local stage antecedent. -/
theorem zero_prefix_count68 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (history : AspisRR.History)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (r : List (Bytes × State) × Prelude.Result)
    (ready : Ready) (accepted_added : r.2.outcome = .Accepted ready) :
    (afterPrefixResult36s H d x history zeroHelper68 zeroPadding68 enc mask r).1.length = 4*2^18+44 := by
  rw [prefix_accepted_reads36s H d x history zeroHelper68 zeroPadding68 enc mask r ready accepted_added,
    List.length_append,c1_full_count36s,zero_semantic_count68]
  have count_added := height18_count36s
  change (PModel.offset 18 19+1)+(PModel.offset 18 19+45) = 4*2^18+44
  omega

#print axioms step_count68
#print axioms zero_semantic_count68
#print axioms zero_prefix_count68
end PTOP.AspisPrivacyCertificate62
