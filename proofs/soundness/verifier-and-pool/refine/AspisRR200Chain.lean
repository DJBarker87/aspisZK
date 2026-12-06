import AspisRR179Interleave

/-! Round 200, item 1 (generic part): the node answers of the honest tree of call `m`
are independent uniform cells conditioned on the view before call `m`, for a chain of
`k` honest trees separated by arbitrary oracle programs, for every `k`.

Round 179's `interleaved_tree_product` is the case of two trees. `lazyF k y cur fin` is
the lazy law of a chain of `k` stages from the state `y` and the cache `cur`: each stage
runs an arbitrary program `mid y` (the adversary's reads and the sampler of the call),
then the honest tree `T` at leaf addresses `addr y z` computed from that program's
result, keeping its freshness indicator; the state is updated with the root of the tree.
`sampF k y cur fin` is the same chain in which the tree of every stage is replaced by
independent cells `PartialTree.Samples`, one per syntactic cell, drawn after the view
before that stage. The two are equal (`chain_law`) for every `k`. `fin` is an arbitrary
function of the final state and cache. No program, address function or score is
restricted; the equality holds on the fresh branch (the indicator of every stage is
kept), which is where the failure branch is charged separately. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round200
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

/-- The lazy law of a chain of `k` (program, tree) stages with the freshness indicator
of every tree. -/
def lazyF (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes) (upd : Y → Z → State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      lazyMean (program (addr y m.2) T) u (fun l =>
        if PartialFresh installed u l.1 then
          lazyF T installed mid addr upd k (upd y m.2 l.2) (Round167.cacheWrites l.1 u) fin
        else 0))

/-- The same chain with the cells of every tree drawn independently after the view
before it. -/
def sampF (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes) (upd : Y → Z → State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      mean (fun s : PartialTree.Samples (addr y m.2) installed T =>
        let l := (PartialTree.log (addr y m.2) installed T s,
          PartialTree.root (addr y m.2) installed T s)
        if PartialFresh installed u l.1 then
          sampF T installed mid addr upd k (upd y m.2 l.2) (Round167.cacheWrites l.1 u) fin
        else 0))

theorem chain_law (T : Round176.HashTree) (installed : Table Bytes State)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes) (upd : Y → Z → State → Y)
    (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      Round178.Extends installed cur →
      lazyF T installed mid addr upd k y cur fin = sampF T installed mid addr upd k y cur fin := by
  induction k with
  | zero => intro y cur fin _; rfl
  | succ k ih =>
    intro y cur fin ext
    simp only [lazyF, sampF]
    apply Round102.lazyMean_eval_congr
    intro H
    have extu := extends_reads installed cur _ ext (Round172.eval_read_log (mid y) cur H)
    have pw : (fun l : View Bytes State State =>
        if PartialFresh installed (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1 then
          lazyF T installed mid addr upd k (upd y (eval (complete cur H) (mid y)).2 l.2)
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin
        else 0) =
      (fun l : View Bytes State State =>
        if PartialFresh installed (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1 then
          sampF T installed mid addr upd k (upd y (eval (complete cur H) (mid y)).2 l.2)
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin
        else 0) := by
      funext l
      by_cases fr : PartialFresh installed
          (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1
      · simp only [if_pos fr]
        exact ih _ _ fin (extends_partial installed _ _ extu fr)
      · simp only [if_neg fr]
    rw [pw]
    exact tree_at_cache (addr y (eval (complete cur H) (mid y)).2) T installed _ extu noParents
      (fun v => sampF T installed mid addr upd k (upd y (eval (complete cur H) (mid y)).2 v.2)
        (Round167.cacheWrites v.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin)

#print axioms chain_law
end AspisRR.Round200
end
