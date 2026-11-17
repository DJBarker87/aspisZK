import AspisRR24MarkedMass
import AspisRRWitnessFree

/-! Causal marks on the actual witness-free game. Sampler, simulator and
verifier queries remain present and unpaid. Erasure is Program equality;
this is not yet a failure-event or unpaid-site localization theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.OperationalOrigins
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational AspisRR.MarkedMass
variable {I A O R Seed : Type}

/-- The mark is fixed before the answer, at the original query constructor. -/
def lift (paid : Bool) : Program I A O → Marked I A O
  | .done o => .done o
  | .ask i next => .ask paid i (fun a => lift paid (next a))

def seq : Marked I A O → (O → Marked I A R) → Marked I A R
  | .done o, k => k o
  | .ask paid i next, k => .ask paid i (fun a => seq (next a) k)

theorem erase_lift (paid : Bool) (P : Program I A O) : erase (lift paid P) = P := by
  induction P with
  | done o => rfl
  | ask i next ih => simp only [lift, erase]; congr 1; funext a; exact ih a

theorem erase_seq (P : Marked I A O) (k : O → Marked I A R) :
    erase (seq P k) = bind (erase P) (fun o => erase (k o)) := by
  induction P with
  | done o => rfl
  | ask paid i next ih => simp only [seq, erase, AspisV8R19.OracleProgramOps.bind]; congr 1; funext a; exact ih a

/-- Uncharged subprograms may make arbitrary many ordinary queries. -/
theorem unpaid_seq_count (P : Program I A O) (k : O → Marked I A R)
    (n : Nat) (tail : ∀ o, CountBound (k o) n) :
    CountBound (seq (lift false P) k) n := by
  induction P with
  | done o => exact tail o
  | ask i next ih => intro a; exact ih a

/-- Structural adversary digest budget, independent of sampler and S work. -/
def HashLimit : Adversary → Nat → Prop
  | .output _, _ => True
  | .hash _ k, n => 0 < n ∧ ∀ a, HashLimit (k a) (n-1)
  | .prove _ _ k, n => ∀ r, HashLimit (k r) n
  | .prove_h _ k, n => ∀ r, HashLimit (k r) n

/-- Instrument the existing game without changing any history, relation gate,
query, reply, or adaptive continuation. Only adversary .hash nodes are paid. -/
def game
    (sample : Nat → Seed → Program Bytes State Public)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) :
    Adversary → Nat → List Public → List Public → Nat → History →
      Marked Bytes State Outcome
  | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
  | .hash a k, j, xs, hs, q, h => .ask true a fun v =>
      game sample sim nc pc (k v) j xs hs (q+1)
        ⟨put h.table a v,h.log ++ [(a,v)],h.replies⟩
  | .prove x w k, j, xs, hs, q, h =>
      seq (lift false (track (Prove (fun x _ s => sim s x h) (pc j) x w) h)) fun rh =>
        game sample sim nc pc (k rh.1) (j+1) (x::xs) hs q
          ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1]⟩
  | .prove_h i k, j, xs, hs, q, h =>
      seq (lift false (track (sample i (nc j)) h)) fun xh =>
        seq (lift false (track (sim (pc j) xh.1 xh.2) xh.2)) fun rh =>
          game sample sim nc pc (k rh.1) (j+1) (xh.1::xs) (xh.1::hs) q
            ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1]⟩

theorem erase_game
    (sample : Nat → Seed → Program Bytes State Public)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    erase (game sample sim nc pc adv j xs hs q h) =
      witnessFreeGame sample sim nc pc adv j xs hs q h := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simp only [game, erase, witnessFreeGame]
    congr 1; funext v; exact ih v _ _ _ _ _
  | prove x w k ih =>
    simp only [game, erase_seq, erase_lift, witnessFreeGame]
    congr 1; funext rh; exact ih rh.1 _ _ _ _ _
  | prove_h i k ih =>
    simp only [game, erase_seq, erase_lift, witnessFreeGame]
    congr 1; funext xh
    congr 1; funext rh; exact ih rh.1 _ _ _ _ _

theorem game_count
    (sample : Nat → Seed → Program Bytes State Public)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (n : Nat) (limit : HashLimit adv n)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    CountBound (game sample sim nc pc adv j xs hs q h) n := by
  induction adv generalizing n j xs hs q h with
  | output f => trivial
  | hash a k ih =>
    exact ⟨limit.1,fun v => ih v (n-1) (limit.2 v) _ _ _ _ _⟩
  | prove x w k ih =>
    apply unpaid_seq_count
    intro rh
    exact ih rh.1 n (limit rh.1) _ _ _ _ _
  | prove_h i k ih =>
    apply unpaid_seq_count
    intro xh
    apply unpaid_seq_count
    intro rh
    exact ih rh.1 n (limit rh.1) _ _ _ _ _

/-- Verification is appended on the same table; it is not adversary work. -/
def experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Marked Bytes State Outcome) : Marked Bytes State (Outcome × Bool) :=
  seq P (fun o => seq (lift false (AspisR33.HitMass.verifier D d o.forgery))
    (fun ok => .done (o,ok)))

theorem erase_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Marked Bytes State Outcome) :
    erase (experiment D d P) = AspisRR.experiment D d (erase P) := by
  simp only [experiment, erase_seq, erase_lift, erase, AspisRR.experiment]

/-- Appending an unpaid suffix preserves the structural paid count. -/
theorem seq_count (P : Marked I A O) (k : O → Marked I A R) (n : Nat)
    (head : CountBound P n) (tail : ∀ o m, CountBound (k o) m) :
    CountBound (seq P k) n := by
  induction P generalizing n with
  | done o => exact tail o n
  | ask paid i next ih =>
    cases paid with
    | false => intro a; exact ih a n (head a)
    | true => exact ⟨head.1,fun a => ih a (n-1) (head.2 a)⟩

theorem experiment_count (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Marked Bytes State Outcome) (n : Nat) (bound : CountBound P n) :
    CountBound (experiment D d P) n := by
  apply seq_count P _ n bound
  intro o m
  apply unpaid_seq_count
  intro ok
  trivial

/-- Exact all-simulated operational endpoint on valid honest samples.
No public marginal, trace truncation or new oracle is substituted. -/
theorem operational_endpoint
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i s, ValidSample (sample i s))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    erase (experiment D d (game (fun i s => publicOnly (sample i s)) sim nc pc
      adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)) =
    AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
      ⟨emptyTable,[],[]⟩) := by
  rw [erase_experiment, erase_game, allSim_witness_free sample valid]

#check @erase_lift
#print axioms erase_lift
#check @erase_seq
#print axioms erase_seq
#check @unpaid_seq_count
#print axioms unpaid_seq_count
#check @seq_count
#print axioms seq_count
#check @erase_game
#print axioms erase_game
#check @game_count
#print axioms game_count
#check @erase_experiment
#print axioms erase_experiment
#check @experiment_count
#print axioms experiment_count
#check @operational_endpoint
#print axioms operational_endpoint
end AspisRR.OperationalOrigins
end
