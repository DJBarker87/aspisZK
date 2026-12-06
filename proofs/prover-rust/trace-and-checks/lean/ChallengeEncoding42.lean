import FieldTransport42
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def emittedArray42 {n : Nat} (f : Fin n → QM31Exact) (size : Usize) (hs : size.val = n) :
    Array aspis_core.field.QM31 size :=
  Array.make size (List.ofFn (fun i => emittedRep42 (f i))) (by simp [hs])

theorem emittedArray42_cell {n : Nat} (f : Fin n → QM31Exact) (size : Usize) (hs : size.val = n) (i : Fin n) :
    absQM31 ((emittedArray42 f size hs)[i.val]!) = f i := by
  simp [emittedArray42, Array.make_val, List.getElem!_ofFn, i.isLt, abs_emittedRep42]

def emittedChallenge42 (c : SemanticChallenges22 QM31Exact) (eta : QM31Exact) :
    aspis_core.state_only_prefix.r0.Challenges where
  lambda := emittedRep42 c.lambda
  chi := emittedRep42 c.chi
  theta := emittedRep42 c.theta
  zc := emittedArray42 c.zc 10#usize rfl
  mu := emittedRep42 c.mu
  eta := emittedRep42 eta

theorem terminalChallenge42_canonical {E : Type} [Field E]
    (base : Subfield QM31Exact) (embedding : Embedding39 QM31Exact base)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22) :
    TerminalChallenge42 base (terminalTransport42 base embedding) pub (emittedChallenge42 pub.challenge pub.eta) := by
  constructor
  · rfl
  · rfl
  · exact (abs_emittedRep42 pub.challenge.chi).symm
  · exact (abs_emittedRep42 pub.challenge.theta).symm
  · exact (abs_emittedRep42 pub.challenge.mu).symm
  · funext i
    exact (emittedArray42_cell pub.challenge.zc 10#usize rfl i).symm

#print axioms emittedArray42_cell
#print axioms terminalChallenge42_canonical
end I3
