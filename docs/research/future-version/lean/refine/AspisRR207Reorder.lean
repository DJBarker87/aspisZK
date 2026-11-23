import AspisRR201Chain
import AspisRR186Full

/-! Round 207, item 1 (generic part): the trees-first reorder of the sampled chain.

Round 201's `sampH k y cur fin` draws the cells of the tree of every stage after the view
before that stage, as `PartialTree.Samples (addr y m.2) installed T`. Here every tree is drawn
first, as one sample of round 186's non-dependent carrier `FullTree T` per stage, and the
stage uses its sample through the projection `projS (addr y m.2) installed T`.

* `Car T k` is the carrier of `k` trees (one `FullTree T` per stage).
* `chainD` is the chain with the trees given: stage `j` uses the `j`-th component and
  `lazyMean` of the stage program is the only remaining average.
* `trees_first_gen`: `sampH T installed bad mid addr upd k y cur fin` is the mean over `Car T k`
  of `chainD ..`, for every program, address function, update, final score, value `bad`, table
  `installed`, state and cache. No hypothesis. This is the reorder of the brief in its generic
  form: it uses `mean_proj` (round 186) for each tree and `lazyMean_mean` to bring the tree
  averages outside the lazy law. It does not relate the carrier to `kernel_XN`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round207
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186 AspisRR.Round201
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

/-- The carrier of `k` trees. -/
def Car (T : Round176.HashTree) : Nat → Type
  | 0 => Unit
  | k + 1 => FullTree T × Car T k

instance carFinite (T : Round176.HashTree) : (k : Nat) → Fintype (Car T k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ (fullFinite T) (carFinite T k)

instance carNonempty (T : Round176.HashTree) : (k : Nat) → Nonempty (Car T k)
  | 0 => inferInstanceAs (Nonempty Unit)
  | k + 1 => @instNonemptyProd _ _ (fullNonempty T) (carNonempty T k)

/-- The chain with the trees given in advance. -/
def chainD (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (fin : Y → Table Bytes State → ℚ) :
    (k : Nat) → Car T k → Y → Table Bytes State → ℚ
  | 0, _, y, cur => fin y cur
  | k + 1, c, y, cur =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      let s := projS (addr y m.2) installed T c.1
      let l := (PartialTree.log (addr y m.2) installed T s, PartialTree.root (addr y m.2) installed T s)
      if PartialFresh installed u l.1 then
        chainD T installed bad mid addr upd fin k c.2 (upd y m l) (Round167.cacheWrites l.1 u)
      else bad)

theorem trees_first_gen (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin : Y → Table Bytes State → ℚ) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State),
      sampH T installed bad mid addr upd k y cur fin =
        mean (fun c : Car T k => chainD T installed bad mid addr upd fin k c y cur) := by
  induction k with
  | zero =>
    intro y cur
    show fin y cur = mean (fun _ : Unit => fin y cur)
    rw [mean_const]
  | succ k ih =>
    intro y cur
    simp only [sampH]
    -- the sample average of each stage becomes an average over the full tree
    have step : ∀ m : View Bytes State Z,
        mean (fun s : PartialTree.Samples (addr y m.2) installed T =>
          let l := (PartialTree.log (addr y m.2) installed T s,
            PartialTree.root (addr y m.2) installed T s)
          if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then
            sampH T installed bad mid addr upd k (upd y m l)
              (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) fin
          else bad) =
        mean (fun p : FullTree T × Car T k =>
          let s := projS (addr y m.2) installed T p.1
          let l := (PartialTree.log (addr y m.2) installed T s,
            PartialTree.root (addr y m.2) installed T s)
          if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then
            chainD T installed bad mid addr upd fin k p.2 (upd y m l)
              (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur))
          else bad) := by
      intro m
      rw [mean_prod (fun (x : FullTree T) (c : Car T k) =>
        (let s := projS (addr y m.2) installed T x
         let l := (PartialTree.log (addr y m.2) installed T s,
           PartialTree.root (addr y m.2) installed T s)
         if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then
           chainD T installed bad mid addr upd fin k c (upd y m l)
             (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur))
         else bad : ℚ))]
      rw [← mean_proj (addr y m.2) installed T]
      apply mean_congr
      intro x
      simp only
      by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur)
          (PartialTree.log (addr y m.2) installed T (projS (addr y m.2) installed T x))
      · simp only [if_pos fr]
        rw [ih]
      · simp only [if_neg fr]
        rw [mean_const]
    simp only [chainD]
    simp only [step]
    rw [lazyMean_mean]
    rfl

#print axioms trees_first_gen
end AspisRR.Round207
end
