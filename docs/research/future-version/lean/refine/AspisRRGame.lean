import AspisR33Experiment
import AspisRRComposition

/-! Model experiment only. Entry, private-coin tape and honest sampling remain
parameters; their client/source refinements are open. Hashes use the soundness
Program and ONE lazy table, including rejected calls. No acceptance premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4

abbrev Public := RawCutProverCompiler.Public
abbrev Witness := SpendRelation.Wspend
abbrev Reply := Option Input

/-- Finite adaptive adversary. Prove_h selects an honest policy index, not a
witness. Continuations receive only statement/proof or bottom; no attempt count. -/
inductive Adversary where
  | output (forgery : Input)
  | hash (address : Bytes) (next : State → Adversary)
  | prove (x : Public) (w : Witness) (next : Reply → Adversary)
  | prove_h (i : Nat) (next : Reply → Adversary)

structure Outcome where
  forgery : Input
  queried : List Public
  honest : List Public
  hashCalls : Nat
  proverCalls : Nat

/-- Exactly one invocation of entry on valid input, with all internal hash
calls preserved. Invalid relation input returns bottom without invoking entry. -/
def Prove {Seed : Type} (entry : Public → Witness → Seed → Program Bytes State Reply)
    (seed : Seed) (x : Public) (w : Witness) : Program Bytes State Reply := by
  classical
  exact if LiteralProtocol.relation x w then entry x w seed else .done none

/-- Honest policy and note generator are parameters, fixed independently of
adversary code. The generator's private pair never enters the continuation.
See the record for the bounded, lane-selected client sampling obligation. -/
def Prove_h {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (i : Nat) (noteSeed proverSeed : Seed) :
    Program Bytes State (Public × Reply) :=
  bind (sample i noteSeed) fun xw =>
    bind (Prove entry proverSeed xw.1 xw.2) fun reply => .done (xw.1, reply)

/-- Both oracle flavours run inside the same digest Program. Call-number coins
are private and external to the digest table; every new invocation uses its next
position, even on failure. Nothing here asserts a concrete entropy law. -/
def game {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (noteCoins proverCoins : Nat → Seed) :
    Adversary → Nat → List Public → List Public → Nat → Program Bytes State Outcome
  | .output f, j, xs, hs, q => .done ⟨f,xs,hs,q,j⟩
  | .hash a k, j, xs, hs, q => .ask a (fun h =>
      game sample entry noteCoins proverCoins (k h) j xs hs (q+1))
  | .prove x w k, j, xs, hs, q =>
      bind (Prove entry (proverCoins j) x w) fun reply =>
        game sample entry noteCoins proverCoins (k reply) (j+1) (x::xs) hs q
  | .prove_h i k, j, xs, hs, q =>
      bind (Prove_h sample entry i (noteCoins j) (proverCoins j)) fun result =>
        game sample entry noteCoins proverCoins (k result.2) (j+1)
          (result.1::xs) (result.1::hs) q

/-- Verifier also uses the same table. Its queries join the combined log. -/
def experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Program Bytes State Outcome) : Program Bytes State (Outcome × Bool) :=
  bind P fun o => bind (AspisR33.HitMass.verifier D d o.forgery) fun ok => .done (o,ok)

abbrev Run := View Bytes State (Outcome × Bool)

/-- SAME ordinary soundness extractor input, with the entire combined log.
No new extractor, oracle or supplied witness is introduced. -/
def extractorView (r : Run) : RawCutProverCompiler.RunView :=
  (r.1, ((r.2.1.forgery.statement,r.2.1.forgery.proof),r.2.2))

def NewStatement (r : Run) : Prop := r.2.1.forgery.statement ∉ r.2.1.queried

/-- Weak simulation-extractability, not the honest user's protection by itself. -/
def WinRR (r : Run) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  r.2.2 = true ∧ NewStatement r ∧
    RawRecordedPublicSpendExtractorBin.extract (extractorView r) coins = none

/-- Public nullifiers are compared after the same semantic public parser. -/
def SharesNullifier (x y : Public) : Prop :=
  ∃ px py, SemanticPublicWire.parsePublic x.pubBytes = some px ∧
    SemanticPublicWire.parsePublic y.pubBytes = some py ∧ px.nullifier = py.nullifier

/-- Honest win excludes every queried statement, including repeated queries
and calls that returned bottom. No extraction failure is required. -/
def Win_h (r : Run) : Prop :=
  r.2.2 = true ∧ NewStatement r ∧
    ∃ x ∈ r.2.1.honest, SharesNullifier r.2.1.forgery.statement x

/-- Joint probability over the shared lazy table and fresh private extractor coins. -/
def weakMass (P : Program Bytes State (Outcome × Bool)) : ℚ := by
  classical
  exact lazyMean P (fun _ => none) (fun r =>
    AspisV8R19.OracleResampling.mean (fun c => if WinRR r c then 1 else 0))

def honestMass (P : Program Bytes State (Outcome × Bool)) : ℚ := by
  classical
  exact lazyMean P (fun _ => none) (fun r => if Win_h r then 1 else 0)

/-- Every charge is named. c_P includes rejected attempts; c_S is per call.
The only multiplicative loss is the candidate per-CALL pole factor. -/
def weakBound (Q_H Q_P c_P c_S : Nat) (εKS : Nat → ℚ)
    (εSim : Nat → ℚ) (εProg : Nat → Nat → ℚ) (δ : ℚ) : ℚ :=
  poleFactor δ ^ Q_P * (εKS (Q_H + Q_P * (c_P+c_S)) +
    (∑ j ∈ Finset.range Q_P, εSim j) + εProg Q_H Q_P)

def Budget (Q_H Q_P : Nat) (P : Program Bytes State (Outcome × Bool)) : Prop :=
  ∀ H : Bytes → State, (eval H P).2.1.hashCalls ≤ Q_H ∧
    (eval H P).2.1.proverCalls ≤ Q_P

/-- Real experiment family, with the private tape selected independently of
adversary code and of the ONE shared lazy hash table. -/
def realExperiment {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (noteCoins proverCoins : Tape → Nat → Seed)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adversary) (t : Tape) :=
  experiment D d (game sample entry (noteCoins t) (proverCoins t) A 0 [] [] 0)

/-- Target Prop only. Honest sampling and library entry are explicit parameters,
not hypotheses asserting acceptance or security. Finite tapes may encode bounded
private randomness and honest policy draws; their client refinement is open. -/
def RR_weak {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (noteCoins proverCoins : Tape → Nat → Seed)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (Q_H Q_P c_P c_S : Nat) (εKS : Nat → ℚ) (εSim : Nat → ℚ)
    (εProg : Nat → Nat → ℚ) (δ : ℚ) : Prop :=
  ∀ A, (∀ t, Budget Q_H Q_P
      (realExperiment sample entry noteCoins proverCoins D d A t)) →
    AspisV8R19.OracleResampling.mean (fun t => weakMass
      (realExperiment sample entry noteCoins proverCoins D d A t)) ≤
        weakBound Q_H Q_P c_P c_S εKS εSim εProg δ

/-- NOT YET REACHABLE: on the current simulator ledger the bound is non-trivial
only for Q_P ≤ 2^11 observed proofs (additive pole charge, per the current
ledger), and the residual witness-dependent refusal class is unbounded (≤1),
so the 100-bit target is not yet reachable. The candidate ratio route
(section 9) is planned, not proved. Nobody may read this property as met.
The candidate shape below shows the pole factor explicitly; εWH is inside it
because witness hardness is needed in the simulated game. -/
def RR_honest {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (noteCoins proverCoins : Tape → Nat → Seed)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (Q_H Q_P c_P c_S : Nat) (εKS : Nat → ℚ) (εSim : Nat → ℚ)
    (εProg εWH : Nat → Nat → ℚ) (δ : ℚ) : Prop :=
  ∀ A, (∀ t, Budget Q_H Q_P
      (realExperiment sample entry noteCoins proverCoins D d A t)) →
    AspisV8R19.OracleResampling.mean (fun t => honestMass
      (realExperiment sample entry noteCoins proverCoins D d A t)) ≤
      poleFactor δ ^ Q_P *
        (εKS (Q_H + Q_P * (c_P+c_S)) +
          (∑ j ∈ Finset.range Q_P, εSim j) + εProg Q_H Q_P + εWH Q_H Q_P)

/-- Extractor failure here is exactly failure to return a valid relation
witness, because every successful output satisfies the relation unconditionally. -/
theorem extractor_failure_iff (r : Run) (c : GSConcreteByteDecoderBank.RawCoins) :
    RawRecordedPublicSpendExtractorBin.extract (extractorView r) c = none ↔
      ¬ ∃ w, RawRecordedPublicSpendExtractorBin.extract (extractorView r) c = some w ∧
        LiteralProtocol.relation r.2.1.forgery.statement w := by
  constructor
  · intro hn ⟨w,hw,_⟩; rw [hn] at hw; cases hw
  · intro hn
    cases h : RawRecordedPublicSpendExtractorBin.extract (extractorView r) c with
    | none => rfl
    | some w => exact False.elim (hn ⟨w,h,
        RawRecordedPublicSpendExtractorBin.returned_relation _ _ _ h⟩)

#print axioms extractor_failure_iff
end AspisRR
end
