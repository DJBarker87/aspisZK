import V1ArithmeticLength
import V1SamplerImport

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeCheckZero PTOP.ComposeInstance44P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] challengeState

/-- Pure answer-path core. It preserves all three row reads and realizes any
field challenge. It makes no assertion about consistency with an earlier trace. -/
theorem row_prescribed_path (x : AspisRR.Public) (state : State) (r : Nat)
    (tag : Fin 256) (payload : Bytes) (q : Q4) :
    ∃ z, PPath (rowCode4 x state r tag payload) 3 z ∧ z.challenge = q := by
  let z : Row4 := ⟨state,r,tag,payload,0,challengeState q 0,0⟩
  refine ⟨z,PPath.ask _ _ 0 (PPath.ask _ _ (challengeState q 0)
    (PPath.ask _ _ 0 (PPath.done z))),?_⟩
  exact sample_challengeState q 0

/-- A passing ten-alpha list yields a complete sumcheck answer path, using
the exact installed guard order and arithmetic equalities. Recovery from an
extended recorded trace is a separate obligation; no Hash execution is claimed. -/
theorem sumcheck_prescribed_path {Z : Type} (a : Arith421 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public)
    (boundaries : ∀ alpha : List Q4, alpha.length < 10 →
      a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
        (expectedRunning (liftArith421 a) z sem alpha) = true)
    (terminal : ∀ alpha : List Q4, alpha.length = 10 →
      (liftArith421 a).terminalOk z sem alpha
        (expectedRunning (liftArith421 a) z sem alpha) = true)
    (rest : List Q4) (r : Nat) (c : Cursor4)
    (total : rest.length+r = 10) (length : c.alpha.length = r)
    (running : c.running = expectedRunning (liftArith421 a) z sem c.alpha)
    (pass : a.extraMaskOk (c.alpha ++ rest) = true) :
    ∃ o, PPath (sumcheckCode (liftArith421 a) z sem x rest.length r c)
      (3*rest.length) o ∧ o.cut = none ∧ o.cursor.alpha = c.alpha ++ rest := by
  induction rest generalizing r c with
  | nil =>
    have ht := terminal c.alpha (by simp only [List.length_nil] at total; omega)
    simp only [List.length_nil,sumcheckCode,running,ht,ite_true,Nat.mul_zero,List.append_nil]
    exact ⟨_,PPath.done _,rfl,rfl⟩
  | cons q rest ih =>
    have hb : (liftArith421 a).boundaryOk
        (roundPolynomial4 (liftArith421 a) z c r) c.running = true := by
      simpa only [roundPolynomial4,length,running,liftArith421] using
        boundaries c.alpha (by simp only [List.length_cons] at total; omega)
    obtain ⟨row,hrow,hq⟩ := row_prescribed_path x c.state (15+r) 2
      ((liftArith421 a).encodeRound (roundPolynomial4 (liftArith421 a) z c r)).1 q
    let next := acceptedRound4 (liftArith421 a) c (roundPolynomial4 (liftArith421 a) z c r) row
    have hn : next.alpha = c.alpha ++ [q] := by simp only [next,acceptedRound4,challenged4,hq]
    have he : (liftArith421 a).extraMaskOk r (c.alpha ++ [row.challenge]) = true := by
      simp only [liftArith421,hq]
      split
      · rename_i hr
        have ht : rest = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at total
          omega
        simpa only [ht] using pass
      · rfl
    obtain ⟨o,ho,hcut,halpha⟩ := ih (r+1) next
      (by simp only [List.length_cons] at total; omega)
      (by rw [hn,List.length_append,List.length_singleton,length])
      (by simp only [next,acceptedRound4,challenged4,expectedRunning_append,roundPolynomial4,length])
      (by simpa only [hn,List.append_assoc,List.singleton_append] using pass)
    refine ⟨prepend4 row o,?_,hcut,?_⟩
    · simp only [List.length_cons,sumcheckCode,hb,ite_true]
      have hp := PPath_bind44 hrow (f := fun v =>
        if (liftArith421 a).extraMaskOk r (c.alpha ++ [v.challenge]) then
          bind (sumcheckCode (liftArith421 a) z sem x rest.length (r+1)
            (acceptedRound4 (liftArith421 a) c (roundPolynomial4 (liftArith421 a) z c r) v))
            (fun result => .done (prepend4 v result))
        else .done ⟨challenged4 c v,[v],some (.extraMask r)⟩)
        (by rw [if_pos he]; exact PPath_bind44 ho (PPath.done _))
      convert hp using 1 <;> omega
    · simpa only [prepend4,hn,List.append_assoc,List.singleton_append] using halpha

#print axioms row_prescribed_path
#print axioms sumcheck_prescribed_path
end V1Close
