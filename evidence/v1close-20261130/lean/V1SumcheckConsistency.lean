import V1ConsistentRows
import V1ClearTerminal

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

def arithmeticPayload {Z : Type} (a : Arith4 Z) (z : Z)
    (j : Nat) (alpha : List Q4) : Fin 256 × Bytes :=
  (2,(a.encodeRound (a.interpolate (a.roundValues z alpha (j-15)))).1)

theorem arithmetic_sequence_step {Z : Type} (a : Arith4 Z) (z : Z)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) :
    (eval H (challengeRows x (arithmeticPayload a z) (n+1) (15+r) c.state c.alpha)).2 =
      let row := rowAnswers4 x H c.state (15+r) 2 (a.encodeRound (roundPolynomial4 a z c r)).1
      (eval H (challengeRows x (arithmeticPayload a z) n (15+(r+1))
        row.advanced (c.alpha ++ [row.challenge]))).2 := by
  simp only [challengeRows,eval_bind,rowCode4_eval,arithmeticPayload,Nat.add_sub_cancel_left]
  rfl

/-- A prescribed sequence that passes the public final guard is an actual
successful SumPath for the SAME Hash. It does not replace consistent execution
by an arbitrary PPath. -/
theorem sumcheck_passes_of_sequence {Z : Type} (a : Arith421 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash)
    (boundaries : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning (liftArith421 a) z sem alpha) = true)
    (terminal : ∀ alpha : List Q4, alpha.length = 10 →
      (liftArith421 a).terminalOk z sem alpha
        (expectedRunning (liftArith421 a) z sem alpha) = true)
    (n r : Nat) (c : Cursor4) (total : n+r = 10) (length : c.alpha.length = r)
    (running : c.running = expectedRunning (liftArith421 a) z sem c.alpha)
    (pass : a.extraMaskOk
      (eval H (challengeRows x (arithmeticPayload (liftArith421 a) z) n (15+r) c.state c.alpha)).2 = true) :
    ∃ o, SumPath4 (liftArith421 a) z sem x H n r c o ∧ o.cut = none ∧
      o.cursor.alpha =
        (eval H (challengeRows x (arithmeticPayload (liftArith421 a) z) n (15+r) c.state c.alpha)).2 := by
  induction n generalizing r c with
  | zero =>
    have ht := terminal c.alpha (by omega)
    refine ⟨_,SumPath4.terminal r c,?_,rfl⟩
    simp only [running,ht,ite_true]
  | succ n ih =>
    let row := rowAnswers4 x H c.state (15+r) 2
      ((liftArith421 a).encodeRound (roundPolynomial4 (liftArith421 a) z c r)).1
    let next := acceptedRound4 (liftArith421 a) c (roundPolynomial4 (liftArith421 a) z c r) row
    have hb : (liftArith421 a).boundaryOk
        (roundPolynomial4 (liftArith421 a) z c r) c.running = true := by
      simpa only [roundPolynomial4,length,running,liftArith421] using boundaries c.alpha (by omega)
    rw [arithmetic_sequence_step] at pass
    have he : (liftArith421 a).extraMaskOk r (c.alpha ++ [row.challenge]) = true := by
      simp only [liftArith421]
      split
      · rename_i hr
        have hn : n = 0 := by omega
        subst n
        exact pass
      · rfl
    obtain ⟨o,ho,hcut,halpha⟩ := ih (r+1) next (by omega)
      (by simp only [next,acceptedRound4,challenged4,List.length_append,List.length_singleton,length])
      (by simp only [next,acceptedRound4,challenged4,expectedRunning_append,roundPolynomial4,length])
      pass
    refine ⟨prepend4 row o,SumPath4.next n r c o hb he ho,hcut,?_⟩
    rw [arithmetic_sequence_step]
    exact halpha

#print axioms arithmetic_sequence_step
#print axioms sumcheck_passes_of_sequence
end V1Close
