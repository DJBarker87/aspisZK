import AspisRR27ClassifierResiduals

/-! One structural adversary-work domain, with its runtime interpretation.
HashLimit is sufficient for the actual adversary counter, but is not equivalent
to a bound on a fixed experiment: unreachable reply branches still count in it.
No sampler, simulator or verifier calls are counted as adversary work. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.OperationalOrigins
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Seed : Type}
attribute [local instance] Classical.propDecidable

/-- HashLimit controls the actual counter for arbitrary sampling and entries,
including every adaptive continuation and both relation-gate branches. -/
theorem hashLimit_game_counter
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (N : Nat) (limit : HashLimit adv N)
    (H : Bytes → State) (j : Nat) (xs hs : List Public) (q : Nat) :
    (eval H (AspisRR.game sample entry nc pc adv j xs hs q)).2.hashCalls ≤ q + N := by
  induction adv generalizing N j xs hs q with
  | output f => simp only [AspisRR.game, eval]; omega
  | hash a k ih =>
      simp only [AspisRR.game, eval]
      have bound := ih (H a) (N-1) (limit.2 (H a)) j xs hs (q+1)
      have positive := limit.1
      omega
  | prove x w k ih =>
      simpa only [AspisRR.game, eval_bind] using
        ih (eval H (Prove entry (pc j) x w)).2 N
          (limit (eval H (Prove entry (pc j) x w)).2) (j+1) (x::xs) hs q
  | prove_h i k ih =>
      simpa only [AspisRR.game, eval_bind] using
        ih (eval H (Prove_h sample entry i (nc j) (pc j))).2.2 N
          (limit (eval H (Prove_h sample entry i (nc j) (pc j))).2.2)
          (j+1) ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::xs)
          ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::hs) q

/-- Appending the actual oracle-valued verifier preserves the adversary-work
counter exactly. No bound on the verifier's reads is needed. -/
theorem experiment_counter (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Program Bytes State Outcome) (H : Bytes → State) :
    (eval H (AspisRR.experiment D d P)).2.1.hashCalls = (eval H P).2.hashCalls := by
  simp only [AspisRR.experiment, eval_bind, eval]

/-- A SINGLE HashLimit hypothesis supplies the per-adversary-query counter
bound for the real experiment. This does not assert the converse. -/
theorem hashLimit_real_counter
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat) (limit : HashLimit adv Q_H)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    (eval H (AspisRR.experiment D d (AspisRR.game sample entry nc pc adv 0 [] [] 0))).2.1.hashCalls ≤ Q_H := by
  rw [experiment_counter]
  simpa only [Nat.zero_add] using hashLimit_game_counter sample entry nc pc adv Q_H limit H 0 [] [] 0

/-- The same domain also bounds the counter on the exact joint operational
tree used for the paid and simulator-origin mass estimates. -/
theorem hashLimit_visit_counter
    {Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (AspisRR.Repaired.JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (N : Nat) (limit : HashLimit adv N)
    (H : Bytes → State) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    (eval H (AspisRR.VisitTrace.erase (AspisRR.VisitTrace.game sample code nc pc adv j xs hs q h))).2.hashCalls ≤ q + N := by
  rw [AspisRR.VisitTrace.erase_game]
  induction adv generalizing N j xs hs q h with
  | output f => simp only [witnessFreeGame, eval]; omega
  | hash a k ih =>
      simp only [witnessFreeGame, eval]
      have bound := ih (H a) (N-1) (limit.2 (H a)) j xs hs (q+1)
        ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
      have positive := limit.1
      omega
  | prove x w k ih =>
      simp only [witnessFreeGame, eval_bind]
      apply ih
      exact limit _
  | prove_h i k ih =>
      simp only [witnessFreeGame, eval_bind]
      apply ih
      exact limit _

/-- A fixed experiment need not reach every syntactic reply continuation.
Thus replacing outcome Budget by HashLimit would change the adversary domain.
This example makes no security or honest-sampler claim. -/
theorem runtime_counter_not_hashLimit (x : Public) (w : Witness) (f : Input) :
    let A : Adversary := .prove_h 0 (fun reply => match reply with
      | none => .output f
      | some _ => .hash [] (fun _ => .output f))
    ¬ HashLimit A 0 ∧
      ∀ H : Bytes → State,
        (eval H (AspisRR.game (fun (_ : Nat) (_ : Unit) => .done (x,w))
          (fun _ _ _ => .done none) (fun _ => ()) (fun _ => ()) A 0 [] [] 0)).2.hashCalls = 0 := by
  intro A
  constructor
  · intro limit
    have impossible := limit (some f)
    exact (Nat.lt_irrefl 0) impossible.1
  · intro H
    simp only [A, AspisRR.game, Prove_h, eval_bind, eval, Prove, ite_self]

#check @hashLimit_game_counter
#print axioms hashLimit_game_counter
#check @experiment_counter
#print axioms experiment_counter
#check @hashLimit_real_counter
#print axioms hashLimit_real_counter
#check @hashLimit_visit_counter
#print axioms hashLimit_visit_counter
#check @runtime_counter_not_hashLimit
#print axioms runtime_counter_not_hashLimit
end AspisRR.OperationalOrigins
end
