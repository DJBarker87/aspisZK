import AspisPrivacyCertificate63_70hw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The helper has one physical exit site. All semantic stops precede C2;
all semantic successes include the whole symbolic C2 forest and thirteen rows. -/
theorem semantic_exit_length70 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1.length =
      match (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome with
      | .stopped _ => 6
      | .success _ => PModel.offset 18 19 + 45 := by
  have stepLen (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
      (ereads3 x H (Semantic.step x H s row tag p).events).length = 3 := Semantic.step_count x H s row tag p
  have treeLen (d : PModel.Input) : (eval H (c2Code3 x d 18)).1.length = PModel.offset 18 19 :=
    native_tree_count36s x H d .c2 18
  simp only [semanticCode,eval_bind,stepCode3_eval]
  split
  · simp only [eval,List.append_nil,List.length_append,stepLen]
  · split
    · simp only [eval,List.append_nil,List.length_append,stepLen]
    · split
      · simp only [eval,List.append_nil,List.length_append,stepLen]
      · split
        · simp only [eval,List.append_nil,List.length_append,stepLen]
        · simp only [eval_bind,eval,List.append_nil,List.length_append,rowsCode3_slots,stepLen]
          rw [treeLen]
          generalize PModel.offset 18 19 = n
          ring

#print axioms semantic_exit_length70
end PTOP.AspisPrivacyCertificate62
