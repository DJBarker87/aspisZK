import AspisRR211Ref
import AspisRR182Stopped

/-! Round 211, item 3 (generic part): comparison lemmas for the chain induction.

* `lazy_le_tables`: lazy means of two programs on two tables, compared oracle by oracle at the
  completions of the two tables by the SAME background oracle `H`.
* `insrel_cacheWrites`: if `l` is `r` with entries at `danger` addresses inserted, writing `l` into one
  table and `r` into another keeps agreement off `danger`.
* `chainF_bounds`: round 208's chain is between 0 and 1 for a final stage between 0 and 1.
* `eval_agree_danger`: two oracles that agree off `danger` give the same evaluation of a program
  none of whose reads (on the second oracle) is a `danger` input.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round211
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
attribute [local instance] Classical.propDecidable

theorem lazy_le_tables {O P : Type} (p : Program Bytes State O) (q : Program Bytes State P)
    (t u : Table Bytes State) (f : View Bytes State O → ℚ) (g : View Bytes State P → ℚ)
    (h : ∀ H : Bytes → State, f (eval (complete t H) p) ≤ g (eval (complete u H) q)) :
    lazyMean p t f ≤ lazyMean q u g := by
  rw [Round179.cached_program_law p t f, Round179.cached_program_law q u g]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  simpa only [Round179.cached_program_eval] using h H

theorem insrel_cacheWrites (danger : Bytes → Prop) :
    ∀ {r l : List (Bytes × State)}, InsRel (fun e => danger e.1) r l →
      ∀ (t u : Table Bytes State), (∀ a, ¬ danger a → t a = u a) →
        ∀ a, ¬ danger a → Round167.cacheWrites l t a = Round167.cacheWrites r u a := by
  intro r l h
  induction h with
  | nil => intro t u ag a ha; exact ag a ha
  | keep e _ ih =>
    intro t u ag a ha
    refine ih (put t e.1 e.2) (put u e.1 e.2) (fun b hb => ?_) a ha
    by_cases hbe : b = e.1
    · simp only [put, if_pos hbe]
    · simp only [put, if_neg hbe]; exact ag b hb
  | skip e he _ ih =>
    intro t u ag a ha
    refine ih (put t e.1 e.2) u (fun b hb => ?_) a ha
    have hbe : b ≠ e.1 := fun h' => hb (h' ▸ he)
    simp only [put, if_neg hbe]
    exact ag b hb

theorem eval_agree_danger {O : Type} (danger : Bytes → Prop) (p : Program Bytes State O)
    (K K' : Bytes → State) (agree : ∀ a, ¬ danger a → K a = K' a)
    (safe : ∀ e ∈ (eval K' p).1, ¬ danger e.1) : eval K p = eval K' p :=
  Round182.eval_agrees_on_log p K' K (fun e he => (agree e.1 (safe e he)))

theorem chainF_bounds (T : Round176.HashTree) (installed : Table Bytes State)
    {Y Z : Type} (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (fin : Y → Table Bytes State → ℚ)
    (hfin : ∀ y c, 0 ≤ fin y c ∧ fin y c ≤ 1) :
    ∀ (k : Nat) (f : Fin k → FullTree T) (y : Y) (cur : Table Bytes State),
      0 ≤ chainF T installed 0 mid addr upd fin k f y cur ∧
        chainF T installed 0 mid addr upd fin k f y cur ≤ 1 := by
  intro k
  induction k with
  | zero => intro f y cur; exact hfin y cur
  | succ k ih =>
    intro f y cur
    simp only [chainF]
    refine AspisRR.LazyContext.bounds _ _ _ (fun m => ?_)
    split
    · exact ih _ _ _
    · exact ⟨le_refl _, zero_le_one⟩

#print axioms lazy_le_tables
#print axioms insrel_cacheWrites
#print axioms eval_agree_danger
#print axioms chainF_bounds
end AspisRR.Round211
end
