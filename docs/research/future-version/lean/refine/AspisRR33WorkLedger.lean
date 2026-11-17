import AspisRR31SamplerQueryLaw

/-! Issued-query accounting on the actual model interpreter. The entry cost
is a call-cost precondition, not a source refinement of the client. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round33
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
variable {Seed : Type}
attribute [local instance] Classical.propDecidable

def EntryQueryCap (entry : Public → Witness → Seed → Program Bytes State Reply)
    (c_P : Nat) : Prop :=
  ∀ x w s H, LiteralProtocol.relation x w → (eval H (entry x w s)).1.length ≤ c_P

theorem prove_cost (entry : Public → Witness → Seed → Program Bytes State Reply)
    (c_P : Nat) (cap : EntryQueryCap entry c_P) (x : Public) (w : Witness)
    (s : Seed) (H : Bytes → State) :
    (eval H (Prove entry s x w)).1.length ≤ c_P := by
  by_cases valid : LiteralProtocol.relation x w
  · simpa only [Prove, if_pos valid] using cap x w s H valid
  · simp only [Prove, if_neg valid, eval, List.length_nil]; omega

/-- Rejected explicit calls, sampled calls and repeated/cached reads are all
retained. Counters count adversary reads and entered calls separately. -/
theorem game_work
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (c_P c_sample : Nat) (entryCap : EntryQueryCap entry c_P)
    (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) :
    let r := eval H (game sample entry nc pc adv j xs hs q)
    r.1.length + q + (c_P+c_sample)*j ≤
      r.2.hashCalls + (c_P+c_sample)*r.2.proverCalls := by
  induction adv generalizing j xs hs q with
  | output f => simp only [game, eval, List.length_nil]; omega
  | hash a k ih =>
      simpa only [game, eval, List.length_cons, Nat.add_right_comm, Nat.add_assoc,
        Nat.add_comm] using ih (H a) j xs hs (q+1)
  | prove x w k ih =>
      have cost := prove_cost entry c_P entryCap x w (pc j) H
      have tail := ih (eval H (Prove entry (pc j) x w)).2 (j+1) (x::xs) hs q
      simp only [game, eval_bind, List.length_append]
      dsimp only at tail
      nlinarith
  | prove_h i k ih =>
      have sampleCost := sampleCap i (nc j) H
      have entryCost := prove_cost entry c_P entryCap
        (eval H (sample i (nc j))).2.1 (eval H (sample i (nc j))).2.2 (pc j) H
      have tail := ih (eval H (Prove_h sample entry i (nc j) (pc j))).2.2
        (j+1) ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::xs)
        ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::hs) q
      simp only [Prove_h, eval_bind, eval, List.append_nil] at tail ⊢
      simp only [game, Prove_h, eval_bind, eval, List.append_nil, List.length_append]
      nlinarith

/-- B for the pre-verifier prover, from ONE runtime adversary budget and a
separate call budget. Q_P is not counted as adversary digest work. -/
theorem game_budget
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (c_P c_sample Q_H Q_P : Nat) (entryCap : EntryQueryCap entry c_P)
    (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
    (nc pc : Nat → Seed) (adv : Adversary)
    (budget : ∀ H, let r := eval H (game sample entry nc pc adv 0 [] [] 0)
      r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P) :
    ∀ H, (eval H (game sample entry nc pc adv 0 [] [] 0)).1.length ≤
      Q_H + c_P*Q_P + c_sample*Q_P := by
  intro H
  have work := game_work sample entry c_P c_sample entryCap sampleCap nc pc adv H 0 [] [] 0
  have counts := budget H
  dsimp only at work counts
  have mul := Nat.mul_le_mul_left (c_P+c_sample) counts.2
  nlinarith

/-- +1111 is the full model verifier's ISSUED calls (136 transcript + 975
terminal); this does not count the replayed projection as new issued calls. -/
theorem experiment_work
    (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
    (B : Nat) (budget : ∀ H, (eval H P).1.length ≤ B) :
    ∀ H, (eval H (experiment D AspisR33.dV_aspisR33 P)).1.length ≤ B+1111 := by
  intro H
  have verifier := AspisR33.verifier_issued D (eval H P).2.forgery.stored H
    (eval H P).2.forgery.statement (eval H P).2.forgery.proof
  simp only [experiment, eval_bind, eval, List.append_nil, List.length_append]
  exact Nat.add_le_add (budget H) verifier

/-- Source-to-model attachment of entryCap remains open; the implication
itself uses no assumed total-work bound. -/
theorem total_work
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (c_P c_sample Q_H Q_P : Nat) (entryCap : EntryQueryCap entry c_P)
    (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
    (nc pc : Nat → Seed) (adv : Adversary)
    (budget : ∀ H, let r := eval H (game sample entry nc pc adv 0 [] [] 0)
      r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P)
    (D : LiteralByteProtocol.Decoder) :
    ∀ H, (eval H (experiment D AspisR33.dV_aspisR33
      (game sample entry nc pc adv 0 [] [] 0))).1.length ≤
        Q_H + c_P*Q_P + 1111 + c_sample*Q_P := by
  have bound := experiment_work D (game sample entry nc pc adv 0 [] [] 0)
    (Q_H+c_P*Q_P+c_sample*Q_P)
    (game_budget sample entry c_P c_sample Q_H Q_P entryCap sampleCap nc pc adv budget)
  intro H
  have h := bound H
  omega

theorem empty_entry_cost (c_P : Nat) :
    EntryQueryCap (fun (_ : Public) (_ : Witness) (_ : Seed) => .done none) c_P := by
  intro x w s H valid
  simp only [eval, List.length_nil]; omega

theorem query_entry_fails_zero (a : Bytes) (x : Public) (w : Witness) (s : Seed)
    (valid : LiteralProtocol.relation x w) :
    ¬ EntryQueryCap (fun (_ : Public) (_ : Witness) (_ : Seed) =>
      .ask a (fun _ => .done none)) 0 := by
  intro cap
  have bound := cap x w s (fun _ => default) valid
  simp only [eval, List.length_cons, List.length_nil] at bound
  omega

#print axioms total_work
#print axioms empty_entry_cost
#print axioms query_entry_fails_zero
#check @total_work
#print axioms prove_cost
#print axioms game_work
#print axioms game_budget
#print axioms experiment_work
#check @game_budget
#check @experiment_work
end AspisRR.Round33
end
