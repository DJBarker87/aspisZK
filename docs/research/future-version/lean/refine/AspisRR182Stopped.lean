import AspisRR182TerminalReference

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round182
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.twoCallProgram Round174.honestPair Round174.pairLog
  Round174.stagedTable Round181.actualRoots publicSuffix mean

theorem eval_agrees_on_log {O : Type} (p : Program Bytes State O) (H J : Bytes → State)
    (agree : ∀ entry ∈ (eval H p).1, J entry.1 = H entry.1) : eval J p = eval H p := by
  induction p with
  | done o => rfl
  | ask input next ih =>
    have head := agree (input,H input) List.mem_cons_self
    simp only [eval,head]
    rw [ih (H input) (fun e he => agree e (List.mem_cons_of_mem _ he))]

/-- Retaining an honest prefix log preserves its entire replay under every
completion. No consistency assumption is made about unqueried cache cells. -/
theorem retained_prefix_replay {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (H J : Bytes → State) :
    eval (complete (Round167.cacheWrites (eval H p).1 t) J) p = eval H p := by
  apply eval_agrees_on_log p H
  intro entry mem
  have consistent := FS.eval_consistent H p
  have logged : (entry.1,H entry.1) ∈ (eval H p).1 := by
    have eq : entry = (entry.1,H entry.1) := Prod.ext rfl (consistent entry mem)
    rw [← eq]
    exact mem
  exact complete_cached _ J _ _ (Round172.earlier_read_cached H (eval H p).1 t entry.1 consistent logged)

/-- Reference caps preserve the suffix at every completion of the actual
retained boundary, using exactly the original campaign budgets. -/
theorem retained_suffix_budgets {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H J : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let current := Round167.cacheWrites (Round174.pairLog tape K) t
    let p := publicSuffix post (Round181.actualRoots (Round168.decodeCoins coins) K)
    firstReads emptyTable (eval (complete current J) p).1 ≤ Q ∧
      Round178.distinctW (eval (complete current J) p).1 ≤ W := by
  intro t K tape current p
  have replay := retained_prefix_replay (Round174.honestPair tape) t K J
  have logged := congrArg Prod.fst (Round174.honest_pair_eval tape K)
  rw [logged] at replay
  change eval (complete current J) (Round174.honestPair tape) = _ at replay
  have actual : (eval K (Round174.honestPair tape)).2 =
      (some (Round155.proofInput Round155.fixedPublic (Round181.actualRoots (Round168.decodeCoins coins) K 0)),
       some (Round155.proofInput Round155.fixedPublic (Round181.actualRoots (Round168.decodeCoins coins) K 1))) := by
    rw [Round174.honest_pair_eval,(Round179.pair_replies tape K).1,(Round179.pair_replies tape K).2]
    simp only [Round181.actualRoots,tape,Fin.val_zero,Fin.val_one]
  have replies := congrArg Prod.snd replay
  rw [actual] at replies
  dsimp only [tape] at replies
  have total := queries (complete current J)
  simp only [Round174.twoCallProgram,eval_bind,replies] at total
  have q := (Round181.first_reads_append_right _ _).trans total
  have w := windows (complete current J)
  simp only [Round174.twoCallProgram,eval_bind,replies,Round87.capture_eval] at w
  constructor
  · simpa only [p,publicSuffix] using q
  · simpa only [p,publicSuffix] using w

theorem capped_hit_law {O : Type} (p : Program Bytes State O) (current : Table Bytes State)
    (Q W : Nat) (danger : Bytes → Prop)
    (budgets : ∀ J, firstReads emptyTable (eval (complete current J) p).1 ≤ Q ∧
      Round178.distinctW (eval (complete current J) p).1 ≤ W) :
    lazyMean p current (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean (budgetReference Q W [] p) current (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) := by
  apply Round179.cached_eval_transport
  intro J
  rw [reference_preserves_budgeted_suffix Q W p (complete current J) (budgets J)]

/-- The terminal-boundary reference has the same Q,W caps and dominates the
original clean terminal submass for every suffix. Collision remains excluded
on the original full log; the seed and touch tests remain separate guards. -/
theorem staged_terminal_capped_reference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let before := Round174.pairLog (Round168.expand seeds) K
    let p := publicSuffix post (Round181.actualRoots seeds K)
    lazyMean p (Round167.cacheWrites before t) (Round181.cleanTerminalScore labels iv Q before) ≤
      lazyMean (budgetReference Q W [] p) (Round181.publicBackground K (Round181.actualRoots seeds K))
        (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧
          Round181.fullDanger seeds K labels input then (1:ℚ) else 0) := by
  intro t K seeds before p
  have dom := Round181.staged_terminal_clean_reference coins salt labels good iv Q H p
  dsimp only at dom
  rw [← Round181.staged_terminal_first_bad coins salt labels good H p] at dom
  rw [capped_hit_law p (Round167.cacheWrites before t) Q W (Round181.fullDanger seeds K labels)
    (retained_suffix_budgets coins salt labels post Q W queries windows H)] at dom
  rw [Round181.staged_terminal_first_bad coins salt labels good H (budgetReference Q W [] p)] at dom
  exact dom

#print axioms eval_agrees_on_log
#print axioms retained_prefix_replay
#print axioms retained_suffix_budgets
#print axioms capped_hit_law
#print axioms staged_terminal_capped_reference
end AspisRR.Round182
end
