import AspisRR181Staged

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round181
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.stagedTable Round174.pairLog actualRoots
  publicBackground fullDanger

/-- The concrete terminal suffix certificate. Every suffix program is
allowed, including all verifier reads, rejection paths and cache hits. -/
theorem staged_terminal_reference_coverage {O : Type}
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt)
    (H : Bytes → State) (p : Program Bytes State O) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let danger := fullDanger seeds K labels
    Round132.StoppedCoverage (fun a b e => a = b ∧ e = Equiv.refl State)
      (Round167.stopBefore danger p) (Round167.stopBefore danger p)
      (Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) t)
      (publicBackground K (actualRoots seeds K)) := by
  intro t K seeds danger
  apply Round175.safe_tables_coverage danger _ (fun _ => ⟨rfl,rfl⟩)
  exact staged_terminal_background_agreement coins salt labels good H

/-- Exact first-bad law at the terminal boundary, with the public background
retained. The before oracle is fixed here; its distribution is not factored. -/
theorem staged_terminal_first_bad {O : Type}
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt)
    (H : Bytes → State) (p : Program Bytes State O) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let danger := fullDanger seeds K labels
    lazyMean p (Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) t)
      (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean p (publicBackground K (actualRoots seeds K))
      (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) := by
  intro t K seeds danger
  rw [Round167.firstUnsafe_detect_law,Round167.firstUnsafe_detect_law]
  apply Round167.firstUnsafe_lazyMean_eq
  exact staged_terminal_background_agreement coins salt labels good H

/-- The Collision exclusion stays on the original before-plus-suffix log.
Seed and touch tests are separate guards, not Collision events. -/
def cleanTerminalScore {O : Type} (labels : Fin Round174.B → State)
    (iv : State) (Q : Nat) (before : List (Bytes × State)) (r : View Bytes State O) : ℚ :=
  if ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ r.1,r.2) ∧
    Round179.suffixWindow labels r.1 then 1 else 0

/-- Terminal clean-window submass is dominated by the full-guard event of
the public-background suffix, for every suffix and the original clean score.
No good-event normalization or new probability premise is used. -/
theorem staged_terminal_clean_reference {O : Type}
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt)
    (iv : State) (Q : Nat) (H : Bytes → State) (p : Program Bytes State O) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let before := Round174.pairLog (Round168.expand seeds) K
    lazyMean p (Round167.cacheWrites before t) (cleanTerminalScore labels iv Q before) ≤
      lazyMean p (publicBackground K (actualRoots seeds K)) (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ fullDanger seeds K labels input
          then (1:ℚ) else 0) := by
  intro t K seeds before
  rw [← staged_terminal_first_bad coins salt labels good H p]
  apply Round164.table_score_mono
  intro J
  unfold cleanTerminalScore
  split
  · rename_i hit
    obtain ⟨j,input,answer,mem,window⟩ := hit.2
    have dangerous : fullDanger seeds K labels input := by
      unfold fullDanger
      exact Or.inl ⟨j,window⟩
    rw [if_pos ⟨input,answer,mem,dangerous⟩]
  · split <;> norm_num

/-- The score is literally Round179's cleanSuffixScore after suffix capture;
this identifies the terminal-boundary consumer without changing the event. -/
theorem clean_terminal_score_capture {O : Type} (labels : Fin Round174.B → State)
    (iv : State) (Q : Nat) (before : List (Bytes × State)) (r : View Bytes State O) :
    cleanTerminalScore labels iv Q before r =
      Round179.cleanSuffixScore labels iv Q (before ++ r.1,r) := rfl

#print axioms staged_terminal_reference_coverage
#print axioms staged_terminal_first_bad
#print axioms staged_terminal_clean_reference
#print axioms clean_terminal_score_capture
end AspisRR.Round181
end
