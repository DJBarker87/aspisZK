import V1SemanticPath
import ComposeCheckZeroSum

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- In the installed interface only round 9 can refuse. Thus all ten rows
are queried once the arithmetic boundary equalities hold. No terminal or
extra-mask success premise is needed. -/
theorem sum_path_full_length {Z : Type} (a : Arith421 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (boundaries : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning (liftArith421 a) z sem alpha) = true)
    {n r : Nat} {c : Cursor4} {o : SumResult4}
    (path : SumPath4 (liftArith421 a) z sem x H n r c o)
    (total : n+r = 10) (length : c.alpha.length = r)
    (running : c.running = expectedRunning (liftArith421 a) z sem c.alpha) :
    o.rows.length = n := by
  revert total length running
  induction path with
  | terminal r c => intros; rfl
  | boundary n r c hb =>
    intro total length running
    have h := boundaries c.alpha (by omega)
    have he : (liftArith421 a).boundaryOk
        (roundPolynomial4 (liftArith421 a) z c r) c.running = true := by
      simpa only [roundPolynomial4,length,running,liftArith421] using h
    rw [he] at hb
    cases hb
  | extra n r c hb he =>
    intro total length running
    have hr : r = 9 := by
      by_contra hn
      simp only [liftArith421,if_neg hn] at he
      cases he
    change 1 = n+1
    omega
  | next n r c o hb he tail ih =>
    intro total length running
    have hl : (acceptedRound4 (liftArith421 a) c
        (roundPolynomial4 (liftArith421 a) z c r)
        (rowAnswers4 x H c.state (15+r) 2
          ((liftArith421 a).encodeRound (roundPolynomial4 (liftArith421 a) z c r)).1)).alpha.length = r+1 := by
      simp only [acceptedRound4,challenged4,List.length_append,List.length_singleton,length]
    have hu := ih (by omega) hl (by
      simp only [acceptedRound4,challenged4,expectedRunning_append,roundPolynomial4,length])
    simpa only [prepend4,List.length_cons] using congrArg Nat.succ hu

theorem sumcheck_trace_length {Z : Type} (a : Arith421 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (boundaries : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning (liftArith421 a) z sem alpha) = true) :
    (eval H (sumcheckCode (liftArith421 a) z sem x 10 0
      (initialCursor4 (liftArith421 a) z sem))).1.length = 30 := by
  obtain ⟨o,path,ev⟩ := sumcheckCode_eval (liftArith421 a) z sem x H 10 0
    (initialCursor4 (liftArith421 a) z sem)
  rw [ev,rows_length4,sum_path_full_length a z sem x H boundaries path rfl rfl rfl]

theorem suffix_trace_at_least_thirty {Z : Type} (a : Arith421 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (p : JointCall SRun)
    (boundaries : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning (liftArith421 a) z sem alpha) = true) :
    30 ≤ (eval H (suffixCode4 (liftArith421 a) z sem x p)).1.length := by
  simp only [suffixCode4,eval_bind,List.length_append]
  rw [sumcheck_trace_length a z sem x H boundaries]
  omega

#print axioms sum_path_full_length
#print axioms sumcheck_trace_length
#print axioms suffix_trace_at_least_thirty
end V1Close
