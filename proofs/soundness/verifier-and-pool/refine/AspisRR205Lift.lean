import AspisRR205Fail

/-! Round 205, item 1(c): from the stage failure of the lazy chain to a complete-oracle quantity.

For every campaign `C`, stage `j`, tape-and-salt vector `tau` and label vector `labels`:

* `fscore tau labels v`: the mean, over independent samples `s` of the cells of the honest tree
  of call `j`, of "the tree log is not `PartialFresh` at the cache of the view `v`", where `v` is
  the view of `PRE C (tapeOf tau) j` (the chain through the stage program of stage `j + 1`),
  at the staged table `stagedTau tau labels` (the address function is the one `addrY` computes
  from the last stage state of `v`).
* `SFail C tau labels H j`: `fscore` at the evaluation of `PRE` on the complete staged oracle
  `Kst tau labels H`.
* `stage_le_lazy`: the stage failure of round 204's `union_stage` (the chain with the freshness
  indicator, value `0` on an earlier failure, scored by `nfL`) is at most
  `lazyMean (PRE C (tapeOf tau) j) (stagedTau tau labels) (fscore tau labels)`: the chain
  description and the one-program description of the same run, the tree cells of stage `j + 1`
  independent.
* `stage_lift`: if for every background oracle `H` the mean over `tau` (restricted to
  `GoodTape` and injective salts) of the mean over `labels` of `SFail` is at most `eps`, then the
  mean over `tau` (same restriction) of the mean over `labels` of the stage failure is at most
  `eps`. The label average is taken outside the lazy chain and inside the complete-oracle
  quantity, where `chain_prefix_log` and `chain_ref` apply.
No quantity is bounded here; the premise of `stage_lift` is the obligation of the charged
events. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round205
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

section Lift
variable {n : Nat} (C : CampN n)

/-- The failure of freshness of the tree of the next stage, sampled independently, at the view
`v` of the chain through the stage program. -/
def fscore (τ : Fin n → Coord) (labels : Fin (Bc n) → State)
    (v : View Bytes State (YS × St)) : ℚ :=
  mean (fun s : PartialTree.Samples (addrY (tapeOf τ) v.2.1 v.2.2) (stagedTau τ labels) TT =>
    if PartialFresh (stagedTau τ labels) (Round167.cacheWrites v.1 (stagedTau τ labels))
        (PartialTree.log (addrY (tapeOf τ) v.2.1 v.2.2) (stagedTau τ labels) TT s)
      then (0 : ℚ) else 1)

/-- The stage failure on the complete staged oracle. -/
def SFail (τ : Fin n → Coord) (labels : Fin (Bc n) → State) (H : Bytes → State) (j : Nat) : ℚ :=
  fscore τ labels (eval (Kst τ labels H) (PRE C (tapeOf τ) j))

theorem score_eq (a : Nat → Bytes) (st u : Table Bytes State)
    (noParents : ∀ l r, st (Fixed.nodeAddress l r) = none) (ext : Round178.Extends st u) :
    lazyMean (Round176.HashTree.program a TT) u
        (fun l => if PartialFresh st u l.1 then (0 : ℚ) else 1) =
      mean (fun s : PartialTree.Samples a st TT =>
        if PartialFresh st u (PartialTree.log a st TT s) then (0 : ℚ) else 1) := by
  have := tree_at_cache_bad a TT st u 1 ext noParents (fun _ => 0)
  simpa using this

theorem stage_le_lazy (τ : Fin n → Coord) (labels : Fin (Bc n) → State) (j : Nat) :
    lazyH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY j
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (nfL TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ))) ≤
      lazyMean (PRE C (tapeOf τ) j) (stagedTau τ labels) (fscore τ labels) := by
  refine le_trans (lazyH_le_lazyG TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ))
    updY _ (nfL_nonneg TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ))) j _ _)
    (le_of_eq ?_)
  rw [lazyG_pre TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ)) updY j]
  apply Round102.lazyMean_eval_congr
  intro H
  have extu := extends_reads (stagedTau τ labels) (stagedTau τ labels) _ (fun _ _ h => h)
    (Round172.eval_read_log (PRE C (tapeOf τ) j) (stagedTau τ labels) H)
  exact score_eq _ (stagedTau τ labels) _ (Round203.staged_noParents τ labels) extu

theorem stage_lift (j : Nat) (ε : ℚ)
    (hb : ∀ H : Bytes → State,
      mean (fun τ : Fin n → Coord =>
        if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
          mean (fun labels : Fin (Bc n) → State => SFail C τ labels H j) else 0) ≤ ε) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY j
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (nfL TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ)))) else 0) ≤ ε := by
  let T := (Fin n → Coord) × (Fin (Bc n) → State)
  have fam := lazyMean_family_bound (T := T)
    (fun t => PRE C (tapeOf t.1) j) (fun t => stagedTau t.1 t.2)
    (fun t => fun v => if GoodTape n (tapeOf t.1) ∧ Function.Injective (tauEquiv n t.1).2
      then fscore t.1 t.2 v else 0) ε (by
      intro H
      rw [mean_prod (fun (τ : Fin n → Coord) (labels : Fin (Bc n) → State) =>
        (fun t : T => (if GoodTape n (tapeOf t.1) ∧ Function.Injective (tauEquiv n t.1).2
          then fscore t.1 t.2 (eval (complete (stagedTau t.1 t.2) H) (PRE C (tapeOf t.1) j))
          else 0)) (τ, labels))]
      refine le_trans (le_of_eq ?_) (hb H)
      apply mean_congr
      intro τ
      by_cases c : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
      · simp only [if_pos c]
        rfl
      · simp only [if_neg c]
        exact mean_const 0)
  rw [mean_prod (fun (τ : Fin n → Coord) (labels : Fin (Bc n) → State) =>
    (fun t : T => lazyMean (PRE C (tapeOf t.1) j) (stagedTau t.1 t.2)
      (fun v => if GoodTape n (tapeOf t.1) ∧ Function.Injective (tauEquiv n t.1).2
        then fscore t.1 t.2 v else 0)) (τ, labels))] at fam
  refine le_trans (FS.mean_mono (fun τ => ?_)) fam
  by_cases c : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
  · simp only [if_pos c]
    apply FS.mean_mono
    intro labels
    exact stage_le_lazy C τ labels j
  · rw [if_neg c]
    have z : ∀ labels : Fin (Bc n) → State,
        lazyMean (PRE C (tapeOf τ) j) (stagedTau τ labels)
          (fun v => if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
            then fscore τ labels v else 0) = 0 := by
      intro labels
      simp only [if_neg c]
      exact FS.lazyMean_const _ _ _
    beta_reduce
    simp only [z, mean_const]
    exact le_rfl

/-! ### The events of a stage failure -/

/-- A node address of the tree is a key of the view log. -/
def NHe (a : Nat → Bytes) (st : Table Bytes State) (vlog : List (Bytes × State))
    (s : PartialTree.Samples a st TT) : Prop :=
  ∃ x ∈ vlog.map Prod.fst, x ∈ nodeInputsP a st TT s

/-- A non-installed leaf address of the tree is a key of the view log. -/
def LFe (a : Nat → Bytes) (st : Table Bytes State) (vlog : List (Bytes × State)) : Prop :=
  ∃ x ∈ vlog.map Prod.fst, ∃ p ∈ TT.leaves, st (a p) = none ∧ x = a p

/-- An address occurs twice in the tree log. -/
def ALe (a : Nat → Bytes) (st : Table Bytes State) (s : PartialTree.Samples a st TT) : Prop :=
  ∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
    PartialTree.log a st TT s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst

theorem ind_le (F N Lf A : Prop) (h : ¬ F → N ∨ Lf ∨ A) :
    (if F then (0 : ℚ) else 1) ≤
      (if N then (1 : ℚ) else 0) + (if Lf then (1 : ℚ) else 0) + (if A then (1 : ℚ) else 0) := by
  by_cases hF : F
  · rw [if_pos hF]
    split <;> split <;> split <;> norm_num
  · rw [if_neg hF]
    rcases h hF with hN | hL | hA
    · rw [if_pos hN]
      split <;> split <;> norm_num
    · rw [if_pos hL]
      split <;> split <;> norm_num
    · rw [if_pos hA]
      split <;> split <;> norm_num

theorem fail_le_events (a : Nat → Bytes) (st : Table Bytes State)
    (noParents : ∀ l r, st (Fixed.nodeAddress l r) = none) (vlog : List (Bytes × State)) :
    mean (fun s : PartialTree.Samples a st TT =>
        if PartialFresh st (Round167.cacheWrites vlog st) (PartialTree.log a st TT s)
          then (0 : ℚ) else 1) ≤
      mean (fun s : PartialTree.Samples a st TT => if NHe a st vlog s then (1 : ℚ) else 0) +
      (if LFe a st vlog then (1 : ℚ) else 0) +
      mean (fun s : PartialTree.Samples a st TT => if ALe a st s then (1 : ℚ) else 0) := by
  refine le_trans (FS.mean_mono (g := fun s : PartialTree.Samples a st TT =>
      (if NHe a st vlog s then (1 : ℚ) else 0) + (if LFe a st vlog then (1 : ℚ) else 0) +
        (if ALe a st s then (1 : ℚ) else 0)) ?_) (le_of_eq ?_)
  · intro s
    exact ind_le _ _ _ _ (fun hf => not_fresh_decomp a st noParents TT vlog s hf)
  · rw [mean_add', mean_add', mean_const]

/-- The stage failure on the complete staged oracle is at most the sum of the masses of the
three events, the view log being the log of the chain through the stage program. -/
theorem sfail_le_events (τ : Fin n → Coord) (labels : Fin (Bc n) → State) (H : Bytes → State)
    (j : Nat) :
    SFail C τ labels H j ≤
      mean (fun s : PartialTree.Samples
          (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.2) (stagedTau τ labels) TT =>
        if NHe (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.2) (stagedTau τ labels)
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).1 s then (1 : ℚ) else 0) +
      (if LFe (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.2) (stagedTau τ labels)
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).1 then (1 : ℚ) else 0) +
      mean (fun s : PartialTree.Samples
          (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.2) (stagedTau τ labels) TT =>
        if ALe (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) j)).2.2) (stagedTau τ labels) s
          then (1 : ℚ) else 0) :=
  fail_le_events _ _ (Round203.staged_noParents τ labels) _


#print axioms score_eq
#print axioms stage_le_lazy
#print axioms stage_lift
#print axioms fail_le_events
#print axioms sfail_le_events
end Lift
end AspisRR.Round205
end
