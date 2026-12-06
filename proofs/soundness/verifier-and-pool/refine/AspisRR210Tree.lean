import AspisRR210First

/-! Round 210, item 3 (census of one tree log, generic part).

For a tree `tree`, an address function `a`, a table `t` and a leaf value function `lv`, if the
value of leaf `i` that the tree reads from the sample `projS a t tree f` is `lv i` (hypothesis
`hlv` (on the leaves of the tree): the installed answer if there is one, the sample otherwise, as in round 197's
`leafValN` for the staged table), then

* `root_projS`: the root read from `projS a t tree f` is round 186's `rootG lv tree f`;
* `log_keys`: every entry of the log of the tree has as address either `a i` for a leaf `i` of
  the tree, or `nodeAddress v r` where `v` is entry `k < internal tree` of
  `childListG lv tree f` and `r` is some state;
* `tree_log_danger`: with `lv` and the tree sample of call `c` of a carrier point `x`, and if
  every leaf address of the tree is the leaf address of the `e`-th salt of call `c`
  (`e < 262144`), every address of the log is a danger input of `x` (`dict_salt`,
  `dict_node`).

The identification of the leaf addresses of the chain's tree stages with the salts of `x` (the
invariant on the run state) is not proved here. Nothing here constrains what the adversary
submits or queries. -/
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

theorem root_projS (a : Nat → Bytes) (t : Table Bytes State) (lv : Nat → State → State)
    :
    ∀ (tree : Round176.HashTree),
      (∀ i ∈ tree.leaves, ∀ (x : State),
        PartialTree.answer (t (a i)) (projCell (t (a i)) x) = lv i x) →
      ∀ (f : FullTree tree), PartialTree.root a t tree (projS a t tree f) = rootG lv tree f
  | .leaf i, hlv, x => hlv i (by simp [Round176.HashTree.leaves]) x
  | .node _ _, _, _ => rfl

theorem log_keys (a : Nat → Bytes) (t : Table Bytes State) (lv : Nat → State → State) :
    ∀ (tree : Round176.HashTree),
      (∀ i ∈ tree.leaves, ∀ (x : State),
        PartialTree.answer (t (a i)) (projCell (t (a i)) x) = lv i x) →
      ∀ (f : FullTree tree) (e : Bytes × State),
      e ∈ PartialTree.log a t tree (projS a t tree f) →
      (∃ i ∈ tree.leaves, e.1 = a i) ∨
      ∃ k, k < internal tree ∧ ∃ r : State, e.1 = Fixed.nodeAddress (nth (childListG lv tree f) k) r
  | .leaf i, hlv, x, e, he => by
    left
    simp only [PartialTree.log, List.mem_singleton] at he
    exact ⟨i, by simp [Round176.HashTree.leaves], by rw [he]⟩
  | .node l r, hlv, f, e, he => by
    simp only [PartialTree.log, projS, List.mem_append, List.mem_singleton] at he
    have hA : (childListG lv l f.1).length = internal l := child_listG_length _ l _
    have hB : (childListG lv r f.2.1).length = internal r := child_listG_length _ r _
    rcases he with (he | he) | he
    · rcases log_keys a t lv l (fun i hi => hlv i (List.mem_append_left _ hi)) f.1 e he with ⟨i, hi, h⟩ | ⟨k, hk, r', h⟩
      · left; exact ⟨i, List.mem_append_left _ hi, h⟩
      · right
        have key : nth (childListG lv (.node l r) f) k = nth (childListG lv l f.1) k := by
          show nth (childListG lv l f.1 ++ childListG lv r f.2.1 ++ [rootG lv l f.1]) k = _
          rw [nth_append_left _ _ k (by simp only [List.length_append, hA, hB]; omega),
            nth_append_left _ _ k (by rw [hA]; exact hk)]
        exact ⟨k, by simp only [internal]; omega, r', by rw [h, key]⟩
    · rcases log_keys a t lv r (fun i hi => hlv i (List.mem_append_right _ hi)) f.2.1 e he with ⟨i, hi, h⟩ | ⟨k, hk, r', h⟩
      · left; exact ⟨i, List.mem_append_right _ hi, h⟩
      · right
        have key : nth (childListG lv (.node l r) f) (internal l + k) =
            nth (childListG lv r f.2.1) k := by
          show nth (childListG lv l f.1 ++ childListG lv r f.2.1 ++ [rootG lv l f.1])
            (internal l + k) = _
          rw [nth_append_left _ _ (internal l + k) (by simp only [List.length_append, hA, hB]; omega),
            nth_append_right _ _ (internal l + k) (by rw [hA]; omega), hA]
          congr 1
          omega
        exact ⟨internal l + k, by simp only [internal]; omega, r', by rw [h, key]⟩
    · right
      refine ⟨internal l + internal r, by simp only [internal]; omega,
        PartialTree.root a t r (projS a t r f.2.1), ?_⟩
      rw [he]
      show Fixed.nodeAddress _ _ = _
      congr 1
      rw [root_projS a t lv l (fun i hi => hlv i (List.mem_append_left _ hi)) f.1]
      simp only [childListG]
      rw [nth_append_right _ _ (internal l + internal r)
        (by simp only [List.length_append, hA, hB]; omega)]
      simp only [List.length_append, hA, hB, Nat.sub_self]
      rfl

theorem tree_log_danger {n : Nat} (x : XN n TT) (c : Fin n) (a : Nat → Bytes)
    (t : Table Bytes State)
    (hlv : ∀ i ∈ TT.leaves, ∀ (y : State),
      PartialTree.answer (t (a i)) (projCell (t (a i)) y) = leafValN c x.2.2.1 i y)
    (haddr : ∀ i ∈ TT.leaves, ∃ e, ∃ he : e < KL, a i = LA (nth (saltListN x.2.1 c) e))
    (hi : internal TT = 262143)
    (e : Bytes × State)
    (he : e ∈ PartialTree.log a t TT (projS a t TT (x.2.2.2 c))) :
    DangerN TT x e.1 := by
  rcases log_keys a t _ TT hlv (x.2.2.2 c) e he with ⟨i, hi', h⟩ | ⟨k, hk, r, h⟩
  · obtain ⟨e', he', h'⟩ := haddr i hi'
    rw [h, h']
    exact dict_salt x c e' he'
  · rw [h]
    exact dict_node x c k (by rw [← hi]; exact hk) r

#print axioms root_projS
#print axioms log_keys
#print axioms tree_log_danger
end AspisRR.Round210
end
