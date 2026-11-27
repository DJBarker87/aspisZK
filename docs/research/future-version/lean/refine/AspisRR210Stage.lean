import AspisRR210Tree

/-! Round 210, item 3 (census of one tree stage on the staged table).

* `staged_leaf_cell`: on the staged table `stagedTau (tauX x) x.2.2.1` of a carrier point `x`
  with injective salts, the cell that the tree sample reads at the leaf address `LA (salt c i)`
  of call `c`, position `i < 262144`, is round 197's `leafValN c x.2.2.1 i`: the hidden label
  for `i >= 2`, the sample itself for `i < 2` (no table entry).
* `tree_log_danger_staged`: if the address function `a` of the tree stage of call `c` is
  `i |-> LA (x.2.1 (c, i))` on `i < 262144` (the named premise `ha`, the run-state invariant that
  ties the chain's salts to the salts of `x`), every address of the log of the tree evaluated
  at `projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 c)` is a danger input of `x`.
The premise `ha` is not proved here. Nothing here constrains what the adversary submits or
queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round210
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem vals_at {n : Nat} {T : Round176.HashTree} (x : XN n T) (c : Fin n) (i : Fin KK) :
    (tauEquiv n (tauX x)).2 (finProdFinEquiv (c, i)) = x.2.1 (c, i) := by
  simp only [tauEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, tauX]

theorem staged_leaf_cell {n : Nat} {T : Round176.HashTree} (x : XN n T)
    (inj : Function.Injective (tauEquiv n (tauX x)).2) (c : Fin n) (i : Nat) (hi : i < KL)
    (y : State) :
    PartialTree.answer (stagedTau (tauX x) x.2.2.1 (LA (x.2.1 (c, ⟨i, hi⟩))))
      (projCell (stagedTau (tauX x) x.2.2.1 (LA (x.2.1 (c, ⟨i, hi⟩)))) y) =
    leafValN c x.2.2.1 i y := by
  by_cases h : 2 ≤ i
  · have hh : 2 ≤ i ∧ i < KL := ⟨h, hi⟩
    have e1 : LA (x.2.1 (c, ⟨i, hi⟩)) =
        hidAddr n (tauEquiv n (tauX x)).2 (hiddenN n c ⟨i, hi⟩ h) := by
      unfold hidAddr
      rw [hcN_hiddenN, vals_at]
    have inst : stagedTau (tauX x) x.2.2.1 (LA (x.2.1 (c, ⟨i, hi⟩))) =
        some (x.2.2.1 (hiddenN n c ⟨i, hi⟩ h)) := by
      rw [e1]
      unfold stagedTau stagedT
      exact Round102.install_at (hidAddr n (tauEquiv n (tauX x)).2)
        (hidAddr_injective n _ inj) x.2.2.1 _ _
    rw [inst]
    simp only [leafValN, dif_pos hh]
    rfl
  · have hh : ¬ (2 ≤ i ∧ i < KL) := fun hh => h hh.1
    have o1 : ∀ j : Fin (Bc n), hidAddr n (tauEquiv n (tauX x)).2 j ≠
        LA (x.2.1 (c, ⟨i, hi⟩)) := by
      intro j hj
      have h1 := LA_injective hj
      rw [← vals_at x c ⟨i, hi⟩] at h1
      have h2 := inj h1
      have v := congrArg Fin.val h2
      rw [hcN_val, finProdFinEquiv_apply_val] at v
      have := j.isLt
      have : j.val % 262142 < 262142 := Nat.mod_lt _ (by norm_num)
      simp only [KK] at v
      omega
    have o2 : ∀ c' : Fin (n * KK), addrFin (tapeOf (tauX x)) c' ≠
        LA (x.2.1 (c, ⟨i, hi⟩)) := by
      intro c' hc'
      have l := congrArg List.length hc'
      rw [addrFin_length, LA_length] at l
      omega
    have none_ : stagedTau (tauX x) x.2.2.1 (LA (x.2.1 (c, ⟨i, hi⟩))) = none := by
      unfold stagedTau stagedT
      rw [Round102.install_outside _ _ _ _ o1, Round102.install_outside _ _ _ _ o2]
      rfl
    rw [none_]
    simp only [leafValN, dif_neg hh]
    rfl

theorem tree_log_danger_staged {n : Nat} (x : XN n TT)
    (inj : Function.Injective (tauEquiv n (tauX x)).2) (c : Fin n) (a : Nat → Bytes)
    (ha : ∀ i (hi : i < KL), a i = LA (x.2.1 (c, ⟨i, hi⟩)))
    (hi : internal TT = 262143)
    (e : Bytes × State)
    (he : e ∈ PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 c))) :
    DangerN TT x e.1 := by
  have lt : ∀ i ∈ TT.leaves, i < KL := by
    intro i hmem
    have : i ∈ List.range' (0 * 2 ^ 18) (2 ^ 18) := by
      rw [← perfect_leaves_range]; exact hmem
    simp only [List.mem_range'_1] at this
    simp only [KL]
    omega
  refine tree_log_danger x c a (stagedTau (tauX x) x.2.2.1) ?_ ?_ hi e he
  · intro i hmem y
    have hl := lt i hmem
    rw [ha i hl]
    exact staged_leaf_cell x inj c i hl y
  · intro i hmem
    have hl := lt i hmem
    refine ⟨i, hl, ?_⟩
    rw [ha i hl, nth_saltListN _ _ _ hl]

#print axioms staged_leaf_cell
#print axioms tree_log_danger_staged
end AspisRR.Round210
end
