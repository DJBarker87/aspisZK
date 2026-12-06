import AspisPrivacyCertificate63_68cl
import AspisPrivacyCertificate63_68bl
import AspisPrivacyCertificate63_68br

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic24P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] saltsCode foldedTreeCode6

/-- Accepted native opening length, preserving all eight scanner pairs and
the final rho row. ADDED antecedents are the reached local weight/evaluation
results and the actual accepted scanner outcome. -/
theorem opening_accepted_count68 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18)) (qs : List Nat) (selected : State)
    (weights_added : a.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H a m 2 st).2.1.squeezed) = some w)
    (evaluation_added : a.evaluate (a.fold (openingStem35 H a m 2 st).1
      (ordinarySample5 (openingB035 H a m 2 st w).squeezed) false) = some word)
    (accepted_added : (queryReceipt24 a m x H st attempt ctx seed w word).outcome = .accepted qs selected) :
    (eval H (openingCode a m x 2 st attempt ctx seed)).1.length = 4*2^18+32 := by
  have query_added : (queryAnswers5 H (openingQuery35 H a m x 2 st attempt ctx seed w word).1
      (openingQuery35 H a m x 2 st attempt ctx seed w word).2).outcome = .accepted qs selected := by
    rw [opening_query_receipt68]
    exact accepted_added
  rw [opening_front_trace36s H a m x 2 st attempt ctx seed rfl,weights_added]
  dsimp only
  rw [opening_alpha_trace36s,evaluation_added]
  dsimp only
  rw [opening_tail_defs36s,query_added]
  simp only [List.length_append,opening_front_count36s,block_reads_length36s,
    salts_native_length36s,folded_tree_count36s,Semantic.height18_reads,query_reads_length36s]
  norm_num

#print axioms opening_accepted_count68
end PTOP.AspisPrivacyCertificate62
