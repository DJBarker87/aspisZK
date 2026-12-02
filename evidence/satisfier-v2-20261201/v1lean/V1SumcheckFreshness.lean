import V1PrefixPreservation

noncomputable section
open Classical
namespace V1Close
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- Every arithmetic path, including refusals, leaves the two circle
absorbs fresh. -/
theorem sum_path_before_circles {Z : Type} (a : Arith4 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    {n r : Nat} {c : Cursor4} {o : SumResult4}
    (path : SumPath4 a z sem x H n r c o) (limit : n+r ≤ 10) :
    BeforeSemanticRow 25 (o.rows.flatMap (fun row => row.reads x)) := by
  induction path with
  | terminal r c => exact beforeSemanticRow_nil 25
  | boundary n r c hb => exact beforeSemanticRow_nil 25
  | extra n r c hb he =>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply beforeSemanticRow_mono (row_reads_before_next x _ (by change 15+r < 27; omega))
    change 15+r+1 ≤ 25
    omega
  | next n r c o hb he tail ih =>
    simp only [prepend4,List.flatMap_cons]
    apply beforeSemanticRow_append
    · apply beforeSemanticRow_mono (row_reads_before_next x _ (by change 15+r < 27; omega))
      change 15+r+1 ≤ 25
      omega
    · exact ih (by omega)

theorem sumcheck_before_circles {Z : Type} (a : Arith4 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) (c : Cursor4) :
    BeforeSemanticRow 25 (eval H (sumcheckCode a z sem x 10 0 c)).1 := by
  obtain ⟨o,path,he⟩ := sumcheckCode_eval a z sem x H 10 0 c
  rw [he]
  exact sum_path_before_circles a z sem x H path (by omega)

#print axioms sum_path_before_circles
#print axioms sumcheck_before_circles
end V1Close
