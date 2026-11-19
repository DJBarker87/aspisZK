import AspisRR179Product

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round179
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
attribute [local instance] Classical.propDecidable

def threeTerm (W Q : Nat) : ℚ :=
  (W:ℚ)*524284/(2:ℚ)^256 + (Q:ℚ)*2/(2:ℚ)^256 + (Q:ℚ)*1048574/(2:ℚ)^256

/-- The suffix log is execution data, including every verifier read. -/
def suffixWindow (labels : Fin Round174.B → State) (log : List (Bytes × State)) : Prop :=
  ∃ j input answer, (input,answer) ∈ log ∧ Round56.SuppliedLabel input (labels j)

/-- Keep the original Collision exclusion on the full chronological log.
The captured suffix supplies precisely the window-tested reads. -/
def cleanSuffixScore {O : Type} (labels : Fin Round174.B → State) (iv : State) (Q : Nat)
    (v : View Bytes State (View Bytes State O)) : ℚ :=
  if ¬ BinCombinedMerkleCollision.Coll iv Q v ∧ suffixWindow labels v.2.1 then 1 else 0

def joinedSuffixView {O : Type} (p : View Bytes State Public) (l : View Bytes State State)
    (m : View Bytes State Unit) (r : View Bytes State State)
    (z : View Bytes State (View Bytes State O)) : View Bytes State (View Bytes State O) :=
  (p.1 ++ l.1 ++ m.1 ++ r.1 ++ z.1,z.2)

/-- OPEN target, not a theorem premise: insert both in-place tree indicators
from the original clean branch, with every intervening cache retained.
No theorem in this round assumes or consumes this proposition. -/
def CleanPhaseJoin (O : Type) (iv : State) (Q : Nat) : Prop :=
  ∀ (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State), Function.Injective salt →
    ∀ (post : Reply → Reply → Program Bytes State O),
    (∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) →
    lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
      (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q) =
    chronologicalMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z))

/-- OPEN target, not a theorem premise: the complete interleaved kernel join.
The suffix is universally quantified; only the named quantitative budgets
occur as preconditions. The noninjective-salt branch contributes zero.
No theorem in this round assumes or consumes this proposition. -/
def InterleavedKernelTarget (O : Type) (iv : State) (W Q : Nat) : Prop :=
  ∀ (post : Reply → Reply → Program Bytes State O),
    (∀ coins H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) →
    (∀ coins H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) →
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then
          mean (fun labels : Fin Round174.B → State =>
            lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
              (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q))
        else 0)) ≤ threeTerm W Q

theorem clean_suffix_score_nonnegative {O : Type}
    (labels : Fin Round174.B → State) (iv : State) (Q : Nat)
    (v : View Bytes State (View Bytes State O)) : 0 ≤ cleanSuffixScore labels iv Q v := by
  unfold cleanSuffixScore
  split <;> norm_num

#check CleanPhaseJoin
#check InterleavedKernelTarget
#print axioms clean_suffix_score_nonnegative
end AspisRR.Round179
end
