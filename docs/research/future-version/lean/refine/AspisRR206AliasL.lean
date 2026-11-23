import AspisRR206AliasP

/-! Round 206, item 3 (link part): an address occurring twice in the tree log forces a repeated
vertex value.

For a tree whose leaves are distinct, whose leaf addresses are injective on the leaves and do not
have the 65 bytes of a node address:

* `vall a st tree s`: the values of all vertices (post-order); `vall_perm`: it is a permutation of
  `vn ++ vi`.
* `keys_cases`: every key of the tree log is a leaf address, or `nodeAddress vl vr` with `vr` the
  value of a vertex of the tree other than the root.
* `dup_vall`: if the keys of the tree log are not distinct, the vertex values are not distinct.
* `alias_bad`: round 205's `ALe` implies `Bad` or a repeated installed leaf value.
No program, table or tree is restricted beyond the three leaf hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round206
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204 AspisRR.Round205
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem nodeAddress_snd_inj (l r l' r' : State)
    (h : Fixed.nodeAddress l r = Fixed.nodeAddress l' r') : r = r' := by
  have := congrArg AspisRR.Round123.seedSuffix h
  rw [AspisRR.Round200.suffix_node, AspisRR.Round200.suffix_node] at this
  exact ReadScope.bytes_injective this

section Link
variable (a : Nat → Bytes) (st : Table Bytes State)

def vall : (tree : Round176.HashTree) → PartialTree.Samples a st tree → List State
  | .leaf i, s => [PartialTree.answer (st (a i)) s]
  | .node l r, s => vall l s.1 ++ vall r s.2.1 ++ [s.2.2]

def vinit : (tree : Round176.HashTree) → PartialTree.Samples a st tree → List State
  | .leaf _, _ => []
  | .node l r, s => vall a st l s.1 ++ vall a st r s.2.1

theorem vall_eq : ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a st tree),
    vall a st tree s = vinit a st tree s ++ [PartialTree.root a st tree s]
  | .leaf i, s => rfl
  | .node l r, s => rfl

theorem root_mem (tree : Round176.HashTree) (s : PartialTree.Samples a st tree) :
    PartialTree.root a st tree s ∈ vall a st tree s := by
  rw [vall_eq]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem vinit_sub (tree : Round176.HashTree) (s : PartialTree.Samples a st tree) :
    ∀ y ∈ vinit a st tree s, y ∈ vall a st tree s := by
  intro y hy
  rw [vall_eq]
  exact List.mem_append_left _ hy

theorem leaf_perm (v : Option State) (x : PartialTree.Cell v) :
    [PartialTree.answer v x].Perm (leafN v x ++ leafI v) := by
  cases v with
  | some w => simp [PartialTree.answer, leafN, leafI]
  | none => exact List.Perm.refl _

theorem vall_perm : ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a st tree),
    (vall a st tree s).Perm (vn a st tree s ++ vi a st tree)
  | .leaf i, s => leaf_perm (st (a i)) s
  | .node l r, s => by
    have h1 := vall_perm l s.1
    have h2 := vall_perm r s.2.1
    simp only [vall, vn, vi]
    rw [List.perm_iff_count]
    intro x
    have c1 := h1.count_eq x
    have c2 := h2.count_eq x
    simp only [List.count_append] at c1 c2 ⊢
    omega

theorem keys_cases : ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a st tree) (x : Bytes),
    x ∈ (PartialTree.log a st tree s).map Prod.fst →
      (∃ p ∈ tree.leaves, x = a p) ∨
      (∃ vl vr : State, x = Fixed.nodeAddress vl vr ∧ vr ∈ vinit a st tree s)
  | .leaf i, s, x, hx => by
    simp only [PartialTree.log, List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact Or.inl ⟨i, by simp [Round176.HashTree.leaves], hx⟩
  | .node l r, s, x, hx => by
    simp only [PartialTree.log, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · rcases keys_cases l s.1 x hx with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv⟩
      · exact Or.inl ⟨p, by simp only [Round176.HashTree.leaves]; exact List.mem_append_left _ hp, e⟩
      · exact Or.inr ⟨vl, vr, e, List.mem_append_left _ (vinit_sub a st l s.1 vr hv)⟩
    · rcases keys_cases r s.2.1 x hx with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv⟩
      · exact Or.inl ⟨p, by simp only [Round176.HashTree.leaves]; exact List.mem_append_right _ hp, e⟩
      · exact Or.inr ⟨vl, vr, e, List.mem_append_right _ (vinit_sub a st r s.2.1 vr hv)⟩
    · exact Or.inr ⟨_, _, hx, List.mem_append_right _ (root_mem a st r s.2.1)⟩

theorem dup_vall : ∀ (tree : Round176.HashTree),
    tree.leaves.Nodup → (∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q) →
    (∀ p ∈ tree.leaves, (a p).length ≠ 65) →
    ∀ s : PartialTree.Samples a st tree,
      ¬ ((PartialTree.log a st tree s).map Prod.fst).Nodup → ¬ (vall a st tree s).Nodup
  | .leaf i, _, _, _, s, hd => by
    exfalso
    apply hd
    simp [PartialTree.log]
  | .node l r, hnd, hinj, hlen, s, hd => by
    intro hv
    apply hd
    have hl : l.leaves.Nodup := (List.nodup_append.mp hnd).1
    have hr : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
    have hlr : ∀ p ∈ l.leaves, ∀ q ∈ r.leaves, p ≠ q := (List.nodup_append.mp hnd).2.2
    have hinjl : ∀ p ∈ l.leaves, ∀ q ∈ l.leaves, a p = a q → p = q :=
      fun p hp q hq => hinj p (List.mem_append_left _ hp) q (List.mem_append_left _ hq)
    have hinjr : ∀ p ∈ r.leaves, ∀ q ∈ r.leaves, a p = a q → p = q :=
      fun p hp q hq => hinj p (List.mem_append_right _ hp) q (List.mem_append_right _ hq)
    have hlenl : ∀ p ∈ l.leaves, (a p).length ≠ 65 := fun p hp => hlen p (List.mem_append_left _ hp)
    have hlenr : ∀ p ∈ r.leaves, (a p).length ≠ 65 := fun p hp => hlen p (List.mem_append_right _ hp)
    have hv' : (vall a st l s.1 ++ vall a st r s.2.1 ++ [s.2.2]).Nodup := hv
    obtain ⟨hv1, -, -⟩ := List.nodup_append.mp hv'
    obtain ⟨hvl, hvr, hvlr⟩ := List.nodup_append.mp hv1
    have nl : ((PartialTree.log a st l s.1).map Prod.fst).Nodup := by
      by_contra h
      exact (dup_vall l hl hinjl hlenl s.1 h) hvl
    have nr : ((PartialTree.log a st r s.2.1).map Prod.fst).Nodup := by
      by_contra h
      exact (dup_vall r hr hinjr hlenr s.2.1 h) hvr
    have root_not_init : PartialTree.root a st r s.2.1 ∉ vinit a st r s.2.1 := by
      intro hin
      have := hvr
      rw [vall_eq] at this
      exact (List.nodup_append.mp this).2.2 _ hin _ (List.mem_singleton_self _) rfl
    have disj : ∀ x ∈ (PartialTree.log a st l s.1).map Prod.fst,
        ∀ y ∈ (PartialTree.log a st r s.2.1).map Prod.fst, x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      rcases keys_cases a st l s.1 x hx with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv1'⟩
      · rcases keys_cases a st r s.2.1 x hy with ⟨q, hq, e'⟩ | ⟨vl', vr', e', hv2'⟩
        · exact hlr p hp q hq (hinj p (List.mem_append_left _ hp) q (List.mem_append_right _ hq)
            (e.symm.trans e'))
        · apply hlenl p hp
          rw [← e, e']
          simp [Fixed.nodeAddress, bytes_length]
      · rcases keys_cases a st r s.2.1 x hy with ⟨q, hq, e'⟩ | ⟨vl', vr', e', hv2'⟩
        · apply hlenr q hq
          rw [← e', e]
          simp [Fixed.nodeAddress, bytes_length]
        · have := nodeAddress_snd_inj _ _ _ _ (e.symm.trans e')
          exact hvlr _ (vinit_sub a st l s.1 vr hv1') _ (vinit_sub a st r s.2.1 vr' hv2') this
    have top : Fixed.nodeAddress (PartialTree.root a st l s.1) (PartialTree.root a st r s.2.1) ∉
        (PartialTree.log a st l s.1).map Prod.fst ++ (PartialTree.log a st r s.2.1).map Prod.fst := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases keys_cases a st l s.1 _ hm with ⟨p, hp, e⟩ | ⟨vl, vr, e, hv1'⟩
        · apply hlenl p hp
          rw [← e]
          simp [Fixed.nodeAddress, bytes_length]
        · have := nodeAddress_snd_inj _ _ _ _ e
          exact hvlr _ (vinit_sub a st l s.1 vr hv1') _ (root_mem a st r s.2.1) (by rw [this])
      · rcases keys_cases a st r s.2.1 _ hm with ⟨q, hq, e⟩ | ⟨vl, vr, e, hv2'⟩
        · apply hlenr q hq
          rw [← e]
          simp [Fixed.nodeAddress, bytes_length]
        · have := nodeAddress_snd_inj _ _ _ _ e
          exact root_not_init (by rw [this]; exact hv2')
    simp only [PartialTree.log, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨nl, nr, disj⟩, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy
    exact top (by rw [← hxy]; exact List.mem_append.mpr (by simpa using hx))


theorem ale_not_nodup (tree : Round176.HashTree) (s : PartialTree.Samples a st tree)
    (h : ∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
      PartialTree.log a st tree s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst) :
    ¬ ((PartialTree.log a st tree s).map Prod.fst).Nodup := by
  obtain ⟨L1, e, L2, hL, hm⟩ := h
  intro hnd
  rw [hL] at hnd
  simp only [List.map_append, List.map_cons] at hnd
  exact (List.nodup_append.mp hnd).2.2 e.1 hm e.1 List.mem_cons_self rfl

/-- An address occurring twice in the tree log forces a repeated installed leaf value, a repeated
non-installed vertex value, or a non-installed vertex value equal to an installed one. -/
theorem alias_bad (tree : Round176.HashTree) (hnd : tree.leaves.Nodup)
    (hinj : ∀ p ∈ tree.leaves, ∀ q ∈ tree.leaves, a p = a q → p = q)
    (hlen : ∀ p ∈ tree.leaves, (a p).length ≠ 65) (s : PartialTree.Samples a st tree)
    (h : ∃ (L1 : List (Bytes × State)) (e : Bytes × State) (L2 : List (Bytes × State)),
      PartialTree.log a st tree s = L1 ++ e :: L2 ∧ e.1 ∈ L1.map Prod.fst) :
    ¬ (vi a st tree).Nodup ∨ Bad a st tree s := by
  have h1 := dup_vall a st tree hnd hinj hlen s (ale_not_nodup a st tree s h)
  rw [(vall_perm a st tree s).nodup_iff] at h1
  by_contra hc
  push_neg at hc
  obtain ⟨hvi, hb⟩ := hc
  unfold Bad at hb
  push_neg at hb
  obtain ⟨hvn, hdisj⟩ := hb
  exact h1 (List.nodup_append.mpr ⟨hvn, hvi, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩)

end Link
#print axioms nodeAddress_snd_inj
#print axioms vall_perm
#print axioms keys_cases
#print axioms dup_vall
#print axioms alias_bad
end AspisRR.Round206
end
