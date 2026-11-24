import AspisRRSalt15View
import AspisRRSalt11Node

/-! RR-SALT round 16, item 1: the view-length theorem for `genR3`.

The view before call `m` is the flattened log of the blocks before the `m`-th call block of the
canonical blocks of `genR3` (`viewS`). Its length is bounded here from the definitions:

* `eval_programT_length`: the run of the honest tree program under ANY oracle has exactly
  `T.cells` log entries;
* `eval_chainC_length`: the run of the stage chain of `callCodeR3` from stage `y.s`, `k` stages,
  has at most `k * 524287 + ((y.s + k) / 3 - y.s / 3)` entries (one challenge read at every third
  stage, one tree of `524287` cells at every stage);
* `callCodeR3_length_le`: the code log of one call has at most `8 * (3 * 524287 + 1) = 12,582,896`
  entries, under any oracle and any history (the stage count is `3 * nAttempts` and
  `nAttempts <= 8`);
* `canonS_view_length` (generic in the sampler and the code with entry bounds `s` and `c`) and
  `viewR3_length_le`: the view before call `m` of `genR3` has at most
  `askBlocks (blocks before call m) + m * 18,874,353` entries, where `18,874,353 = 6,291,457 +
  12,582,896` is the sampler bound (`sampleR_length_le`) plus the code bound. `askBlocks` is the
  number of adversary blocks before call `m`; each is one oracle query of the adversary
  (`submit` cannot occur before call `m < n`). The adversary's query count is the only budget; no
  proposition on what is submitted or queried is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt16
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6 AspisRR.RoundSalt15
attribute [local instance] Classical.propDecidable

/-! ### The log of one tree and of one stage chain -/

theorem eval_programT_length (τ : Fin 256) (a : Nat → Bytes) (K : Bytes → State) :
    ∀ T : Round176.HashTree, (eval K (programT τ a T)).1.length = T.cells
  | .leaf i => by simp [programT, eval, Round176.HashTree.cells]
  | .node l r => by
    have h1 := eval_programT_length τ a K l
    have h2 := eval_programT_length τ a K r
    simp only [programT, eval_bind, eval, List.length_append, List.length_cons, List.length_nil,
      h1, h2, Round176.HashTree.cells]
    omega

theorem cells_TT3 : TT3.cells = 524287 := by
  have h := cells_perfect 18 0
  unfold TT3
  omega

theorem midC_length (D : R3Data) (m : Nat) (y : Yc) (K : Bytes → State) :
    (eval K (midC D m y)).1.length = if y.s % 3 = 2 then 1 else 0 := by
  unfold midC
  split
  · simp [eval]
  · simp [eval]

theorem eval_chainC_length (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) :
    ∀ (k : Nat) (y : Yc),
      (eval K (chainProg D.tag TT3 (midC D h.replies.length)
        (addrC D tape h h.replies.length) updC (finC D tape x h) k y)).1.length ≤
        k * 524287 + ((y.s + k) / 3 - y.s / 3) := by
  intro k
  induction k with
  | zero =>
    intro y
    simp [chainProg, finC, eval]
  | succ k ih =>
    intro y
    simp only [chainProg, eval_bind, Round87.capture_eval, List.length_append]
    have hm := midC_length D h.replies.length y K
    have ht := eval_programT_length D.tag
      (addrC D tape h h.replies.length y (eval K (midC D h.replies.length y)).2) K TT3
    rw [cells_TT3] at ht
    have hr := ih (updC y (eval K (midC D h.replies.length y))
      (eval K (programT D.tag
        (addrC D tape h h.replies.length y (eval K (midC D h.replies.length y)).2) TT3)))
    have hs : (updC y (eval K (midC D h.replies.length y))
      (eval K (programT D.tag
        (addrC D tape h h.replies.length y (eval K (midC D h.replies.length y)).2) TT3))).s =
        y.s + 1 := rfl
    rw [hs] at hr
    split at hm <;> omega

/-- The code log of one call of `genR3`: at most `8 * (3 * 524287 + 1)` entries, for any oracle,
public input and history. -/
theorem callCodeR3_length_le (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) :
    (eval K (callCodeR3 D tape 0 x h)).1.length ≤ 12582896 := by
  have := eval_chainC_length D tape x h K (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩
  have hn := nAttempts_le D tape h
  unfold callCodeR3
  simp only at this ⊢
  omega

/-! ### The view before call `m` -/

/-- The number of adversary blocks in a list of blocks. -/
def askBlocks (bs : List Blk) : Nat := (bs.filter (fun b => !b.isCall)).length

theorem askBlocks_cons_adv (L : List (Bytes × State)) (bs : List Blk) :
    askBlocks (Blk.adv L :: bs) = askBlocks bs + 1 := by
  simp [askBlocks, Blk.isCall]

theorem askBlocks_cons_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List Blk) :
    askBlocks (Blk.call S CL v :: bs) = askBlocks bs := by
  simp [askBlocks, Blk.isCall]

/-- The log of the blocks before call `m`, for any sampler and code whose segments have at most
`s` and `c` entries: one entry per adversary block and `s + c` per call block, at most `m - k`
call blocks. -/
theorem canonS_view_length (smp : SampFam) (cd : CodeS) (K : Bytes → State) (s c : Nat)
    (hs : ∀ k, (eval K (smp k 0)).1.length ≤ s)
    (hc : ∀ (x : Public) (h : History), (eval K (cd 0 x h)).1.length ≤ c) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), k ≤ m → m < k + n →
      ((before (m - k) (canonS smp cd K k C h)).flatMap Blk.log).length ≤
        askBlocks (before (m - k) (canonS smp cd K k C h)) + (m - k) * (s + c) := by
  intro n C
  induction C with
  | submit P => intro k h km lt; omega
  | ask a f ih =>
    intro k h km lt
    have := ih (K a) k ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ km lt
    simp only [canonS, before, List.flatMap_cons, Blk.log, List.length_append,
      List.length_singleton, askBlocks_cons_adv]
    omega
  | call f ih =>
    intro k h km lt
    by_cases lk : k < m
    · have idx : m - k = (m - (k + 1)) + 1 := by omega
      have := ih (cS smp cd K k h).2.reply (k + 1) (hnS smp cd K k h) (by omega) (by omega)
      rw [idx, canonS_call_eq]
      simp only [before, List.flatMap_cons, Blk.log, List.length_append, askBlocks_cons_call]
      have h1 := hs k
      have h2 := hc Round155.fixedPublic (hxS smp K k h)
      have e : (cS smp cd K k h).1 = (eval K (cd 0 Round155.fixedPublic (hxS smp K k h))).1 := rfl
      rw [e]
      have : (m - (k + 1) + 1) * (s + c) = (m - (k + 1)) * (s + c) + (s + c) := by ring
      omega
    · have kk : m - k = 0 := by omega
      rw [kk, canonS_call_eq]
      simp [before, askBlocks]

/-- The view-length theorem for `genR3`: for `m < n` and every oracle, the view before call `m`
has at most `askBlocks (the blocks before call m) + m * 18,874,353` entries, where
`18,874,353 = 6,291,457 + 12,582,896` is the sampler bound plus the code bound. -/
theorem viewR3_length_le {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) (hm : m < n) :
    (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m).1.length ≤
      askBlocks (before m (canonS (sampleR D.P D.acc tape) (callCodeR3 D tape) K 0 C
        Round168.Fixed.initial)) + m * 18874353 := by
  have := canonS_view_length (sampleR D.P D.acc tape) (callCodeR3 D tape) K (8 * 786432 + 1)
    12582896 (fun k => sampleR_length_le D.P D.acc tape K k 0)
    (fun x h => callCodeR3_length_le D tape x h K) m C 0 Round168.Fixed.initial
    (Nat.zero_le _) (by omega)
  simpa only [viewS, Nat.sub_zero, Nat.zero_add] using this

/-- With a query-count budget `Q` on the adversary blocks before call `m` (on every oracle), the
view before call `m` has at most `Q + m * 18,874,353` entries. -/
theorem viewR3_length_budget {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (m : Nat)
    (hm : m < n) (Q : Nat)
    (hq : ∀ K : Bytes → State,
      askBlocks (before m (canonS (sampleR D.P D.acc tape) (callCodeR3 D tape) K 0 C
        Round168.Fixed.initial)) ≤ Q) (K : Bytes → State) :
    (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m).1.length ≤
      Q + m * 18874353 := by
  have := viewR3_length_le D tape C K m hm
  have := hq K
  omega

/-- The cache before the tree stages of call `m` (view and sampler log): at most
`Q + (m + 1) * 18,874,353` entries, so the cache-size argument of round 15 is `Q + m * 18,874,353 +
6,291,457` as used there. -/
theorem cacheLogR3_length_budget {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (m : Nat)
    (hm : m < n) (Q : Nat)
    (hq : ∀ K : Bytes → State,
      askBlocks (before m (canonS (sampleR D.P D.acc tape) (callCodeR3 D tape) K 0 C
        Round168.Fixed.initial)) ≤ Q) (K : Bytes → State) :
    (cacheLogR3 D tape C K m).length ≤ Q + m * 18874353 + 6291457 := by
  have h1 := cacheLog_length D tape C K m
  have h2 := viewR3_length_budget D tape C m hm Q hq K
  omega

#print axioms eval_programT_length
#print axioms eval_chainC_length
#print axioms callCodeR3_length_le
#print axioms canonS_view_length
#print axioms viewR3_length_le
#print axioms viewR3_length_budget
#print axioms cacheLogR3_length_budget

end AspisRR.RoundSalt16
end
