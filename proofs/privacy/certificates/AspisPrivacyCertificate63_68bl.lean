import AspisPrivacyCertificate63_68bi

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open AspisV8R19.OracleProgramOps

/-- The scanner's entire original 17-read receipt occurs at its fixed local
opening offset. Only successful weights/evaluation callbacks are ADDED local
antecedents; query acceptance is not assumed. -/
theorem opening_query_trace68 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18))
    (weights_added : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m 2 st).2.1.squeezed) = some w)
    (evaluation_added : a.evaluate (a.fold (openingStem35 H a m 2 st).1
      (ordinarySample5 (openingB035 H a m 2 st w).squeezed) false) = some word) :
    ∃ before after,
      (eval H (openingCode a m x 2 st attempt ctx seed)).1 =
        before ++ (queryAnswers5 H (openingQuery35 H a m x 2 st attempt ctx seed w word).1
          (openingQuery35 H a m x 2 st attempt ctx seed w word).2).reads ++ after ∧
      before.length = 12+4*2^18 := by
  rw [opening_front_trace36s H a m x 2 st attempt ctx seed rfl,weights_added]
  dsimp only
  rw [opening_alpha_trace36s,evaluation_added]
  dsimp only
  rw [opening_tail_defs36s]
  refine ⟨openingFront36s H a m 2 st ++ (openingB035 H a m 2 st w).reads ++
    ((eval H (saltsCode ctx seed 0x72 (List.range (2^18)))).1 ++
      (eval H (foldedTreeCode6 x
        (foldedInput35 H ctx seed attempt (fun i => (foldedPayload5 a word i).1)) 18)).1) ++
    (openingB136s H a m x 2 st attempt ctx seed w word).reads,
    (match (queryAnswers5 H (openingQuery35 H a m x 2 st attempt ctx seed w word).1
      (openingQuery35 H a m x 2 st attempt ctx seed w word).2).outcome with
    | .exhausted _ => []
    | .accepted _ selected => (blockAnswers5 H selected 32 []).reads),?_,?_⟩
  · simp only [List.append_assoc]
    rfl
  · simp only [List.length_append,opening_front_count36s,block_reads_length36s,
      salts_native_length36s,folded_tree_count36s,Semantic.height18_reads]
    norm_num

#print axioms opening_query_trace68
end PTOP.AspisPrivacyCertificate62
