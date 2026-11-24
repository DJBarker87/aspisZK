import AspisRRKS71FramesR33
import AspisR33CleanRun

/-! Reads of the actual R33 chains throughout the 40-row execution. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS105
open AspisRR.RoundKS14 AspisRR.RoundKS71R33
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33

theorem actual_chain_reads40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 40) (a : Bytes)
    (ha : a ∈ (eval H (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j).toProgram).1.map Prod.fst) :
    a ∈ (run40 node D P H).1.map Prod.fst := by
  change a ∈ (eval H (AspisR33.HitMass.original D (decision node) P)).1.map Prod.fst
  rw [AspisR33.HitMass.original_eval]
  change a ∈ ((eval H P).1 ++ (eval H (AspisR33.Decision.verifier D (input P H).stored
    ((decision node) (input P H).stored) (input P H).statement (input P H).proof)).1).map Prod.fst
  rw [AspisR33.Decision.verifier_eval]
  dsimp only
  simp only [List.map_append, List.mem_append]
  refine Or.inr (Or.inl ?_)
  obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
    ⟨j, List.mem_range.mpr hj, rfl⟩, hx⟩, hxa⟩

theorem actual_first_frame_read40 (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (j : Nat) (hj : j < 40) (a : Bytes)
    (ha : firstCell (chainR33 (pr D) (input P H).stored H
      (input P H).statement (input P H).proof j) = some a) :
    Read (run40 node D P H).1 a := by
  exact actual_chain_reads40 node D P H j hj a (firstCell_mem40 H _ a ha)

#print axioms actual_chain_reads40
#print axioms actual_first_frame_read40
end AspisRR.RoundKS105
end
