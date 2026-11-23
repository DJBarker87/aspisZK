import AspisRR204Union

/-! Round 205, item 1 (generic part): the lazy chain as the lazy mean of ONE program.

For every tree `T`, stage program `mid`, address function and update:

* `chainPre T mid addr upd k y`: the program that runs `k` full stages (stage program, then
  the tree at the addresses `addr y m.2`) from the state `y`, then the stage program of the
  next stage, and returns the whole log together with the last state and the last stage
  program's output.
* `lazyG_pre`: the chain without the freshness indicator, scored at its end by the failure of
  the tree of the NEXT stage (`nfL`'s inner mean), is the lazy mean of `chainPre`: an equality
  of two descriptions of the same run.
* `lazyH_le_lazyG`: for a nonnegative final score, the chain with the indicator and value
  `0` on a non-fresh stage is at most the chain without the indicator.
No program, address function, update or score is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round205
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

def chainPre (T : Round176.HashTree) (mid : Y → Program Bytes State Z)
    (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Program Bytes State (Y × Z)
  | 0, y => bind (mid y) (fun z => Program.done (y, z))
  | k + 1, y =>
    bind (Round87.capture (mid y)) (fun m =>
      bind (Round87.capture (Round176.HashTree.program (addr y m.2) T)) (fun l =>
        chainPre T mid addr upd k (upd y m l)))

theorem cacheWrites_append (a b : List (Bytes × State)) (t : Table Bytes State) :
    Round167.cacheWrites (a ++ b) t = Round167.cacheWrites b (Round167.cacheWrites a t) := by
  unfold Round167.cacheWrites
  rw [List.foldl_append]

theorem lazyG_pre (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State),
      lazyG T mid addr upd k y cur (nfL T installed mid addr) =
        lazyMean (chainPre T mid addr upd k y) cur (fun v =>
          lazyMean (Round176.HashTree.program (addr v.2.1 v.2.2) T) (Round167.cacheWrites v.1 cur)
            (fun l => if PartialFresh installed (Round167.cacheWrites v.1 cur) l.1 then 0 else 1)) := by
  induction k with
  | zero =>
    intro y cur
    simp only [lazyG, chainPre, nfL]
    rw [Round180.lazy_bind]
    apply congrArg
    funext m
    simp only [lazyMean, List.append_nil]
  | succ k ih =>
    intro y cur
    simp only [lazyG, chainPre]
    rw [Round180.lazy_bind, lazy_capture]
    apply congrArg
    funext m
    rw [Round180.lazy_bind, lazy_capture]
    apply congrArg
    funext l
    rw [ih]
    apply congrArg
    funext s
    simp only [cacheWrites_append, List.append_assoc]

theorem lazyG_nonneg (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin : Y → Table Bytes State → ℚ) (hfin : ∀ y c, 0 ≤ fin y c) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State), 0 ≤ lazyG T mid addr upd k y cur fin := by
  induction k with
  | zero => intro y cur; exact hfin y cur
  | succ k ih =>
    intro y cur
    simp only [lazyG]
    calc (0 : ℚ) = lazyMean (mid y) cur (fun _ => (0 : ℚ)) := (FS.lazyMean_const _ _ _).symm
      _ ≤ _ := by
        apply FS.lazyMean_mono
        intro m
        calc (0 : ℚ) = lazyMean (Round176.HashTree.program (addr y m.2) T)
              (Round167.cacheWrites m.1 cur) (fun _ => (0 : ℚ)) := (FS.lazyMean_const _ _ _).symm
          _ ≤ _ := by
            apply FS.lazyMean_mono
            intro l
            exact ih _ _

theorem lazyH_le_lazyG (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin : Y → Table Bytes State → ℚ) (hfin : ∀ y c, 0 ≤ fin y c) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State),
      lazyH T installed 0 mid addr upd k y cur fin ≤ lazyG T mid addr upd k y cur fin := by
  induction k with
  | zero => intro y cur; exact le_rfl
  | succ k ih =>
    intro y cur
    simp only [lazyH, lazyG]
    apply FS.lazyMean_mono
    intro m
    apply FS.lazyMean_mono
    intro l
    by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
    · simp only [if_pos fr]; exact ih _ _
    · simp only [if_neg fr]
      exact lazyG_nonneg T mid addr upd fin hfin k _ _

#print axioms lazyG_pre
#print axioms lazyH_le_lazyG
end AspisRR.Round205
end
