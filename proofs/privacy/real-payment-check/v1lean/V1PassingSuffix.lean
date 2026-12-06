import V1CircleConsistency
import V1SumcheckFreshness

noncomputable section
open Classical
namespace V1Close
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

/-- The complete arithmetic suffix succeeds under a consistent extension of
an earlier prefix. The chosen sumcheck, including its public alpha, is kept. -/
theorem passing_suffix_extension {O Z : Type} (a : Arith4 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) (p : Program Bytes State O)
    (o : SumResult4)
    (path : SumPath4 a z sem x H 10 0 (initialCursor4 a z sem) o) (cut : o.cut = none)
    (fresh : BeforeSemanticRow 15 (eval H p).1)
    (room : 2*((eval H p).1.length+36) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      eval K (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)) =
        eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)) ∧
      ∀ prior, (eval K (suffixCode4 a z sem x prior)).2.cut = .success := by
  let sum := sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)
  let before := bind p (fun _ => sum)
  have he := sumcheckCode_path a z sem x H 10 0 _ o path
  have length : (eval H sum).1.length ≤ 30 := by
    rw [he,rows_length4]
    have hc := (sumcheck_count4 a z sem x H 10 0 _ o path).2.1
    omega
  have hf : BeforeSemanticRow 25 (eval H before).1 := by
    rw [eval_bind]
    exact beforeSemanticRow_append (beforeSemanticRow_mono fresh (by omega))
      (sumcheck_before_circles a z sem x H _)
  obtain ⟨K,hbefore,hcircle⟩ := consistent_distinct_circles a z x o.cursor H before hf
    (by rw [eval_bind,List.length_append]; change 2*((eval H p).1.length+(eval H sum).1.length+6) < 2^128; omega)
  have htrace := congrArg Prod.fst hbefore
  have hp : eval K p = eval H p := contained_eval_preserved H K p before
    (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
  have hsum : eval K sum = eval H sum := contained_eval_preserved H K sum before
    (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
  refine ⟨K,hp,hsum,?_⟩
  intro prior
  dsimp only [sum] at hsum
  simp only [suffixCode4,eval_bind,hsum,he,cut]
  simp only [eval_bind,eval,finishCircle4,hcircle,Bool.false_eq_true,ite_false]

#print axioms passing_suffix_extension
end V1Close
