import AspisPrivacyCertificate63_70hx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] blockAnswers5 queryAnswers5 foldedEvents6 saltTrace

/-- The actual opening's physical length is fixed by its exit site, including
all eight scanner pairs on either scanner result. -/
theorem opening_exit_length70 {C : Type} (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (H : Hash) (variant : Fin 256) (state : State) (attempt : Nat) (ctx : Context) (seed : State) :
    let o := closedOpening6 a m x H variant state attempt ctx seed
    (o.reads x).length = match o.cut with
      | .variant => 0
      | .weightsAllocation => 7
      | .evaluationAllocation => 10
      | .queryExhausted => PModel.offset 18 19 + 2*2^18 + 30
      | .success => PModel.offset 18 19 + 2*2^18 + 33 := by
  have treeLen (d : PModel.Input) : (sreads x (foldedEvents6 x H d 18)).length = PModel.offset 18 19 :=
    fold_tree_len40 x H d
  dsimp only
  unfold closedOpening6
  split
  · rfl
  · try dsimp only
    split
    · simp only [OpeningResult6.reads,emptyOpening6,List.flatMap_cons,List.flatMap_nil,
        List.length_append,List.length_cons,List.length_nil,block_reads_length36s,
        Option.map_none,Option.getD_none,sreads,List.map_nil,List.flatMap_nil]
    · try dsimp only
      split
      · simp only [OpeningResult6.reads,emptyOpening6,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.length_append,List.length_cons,List.length_nil,block_reads_length36s,
          Option.map_none,Option.getD_none,sreads,List.map_nil,List.flatMap_nil]
      · try dsimp only
        split <;> simp only [OpeningResult6.reads,emptyOpening6,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.length_append,List.length_cons,List.length_nil,block_reads_length36s,
          Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
          salt_len40,treeLen,query_reads_length36s] <;> omega

#print axioms opening_exit_length70
end PTOP.AspisPrivacyCertificate62
