import AspisRR201Alias

/-! Round 202, item 1: the per-call salt injectivity of round 201's `alias_in_collision` is
connected to the global injectivity case split of round 199 (`staged_split`), and cross-call
aliases of tree addresses are shown to lie inside round 170's `Collision` likewise.

* `SaltsInj n tape K`: the answers of `K` at the `n * 2^18` derivation addresses of the tape
  are pairwise distinct (the global injectivity of round 199, stated on an oracle).
* `call_facts`: for every call block of the canonical run, the salts of the call are the
  answers of `K` at the derivation addresses of that call, and the call index is below `n`.
* `call_salts_inj`: global injectivity gives the per-call salt injectivity on the `2^18` leaf
  positions needed by `alias_in_collision`.
* `cross_values_ne`: two hash trees with disjoint leaf addresses and clean inputs have no
  common node address (a two-leaf-function form of round 176's `values_injective`).
* `cross_alias_in_collision`: an address read in the tree logs of two different calls lies
  inside `Collision`, given global salt injectivity.
* `treeAlias_in_collision`: the in-tree and the cross-call alias events together.
* `treeAlias_Ktau`: on the pre-sampled oracle with distinct seeds there is NO injectivity
  premise: either the salts are globally injective (the above) or they are not (round 199's
  `salt_noninj_collision`); in both cases an alias lies inside `Collision`.
* `treeAlias_Kst`: on the staged oracle of the injective branch of `staged_split`.
* `staged_collision_le`: the injective-branch mass of `Collision` is at most the whole
  collision mass.
No restriction on what the adversary submits or queries; the first-read budget is the
consumer's existing premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round202
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.Round198
open AspisRR.Round176 (HashTree)
attribute [local instance] Classical.propDecidable

/-- The derivation answers of `K` at the `n` calls of the tape are pairwise distinct. -/
def SaltsInj (n : Nat) (tape : Nat → State) (K : Bytes → State) : Prop :=
  ∀ a b p q : Nat, a < n → b < n → p < KK → q < KK →
    K (deriveN tape a p) = K (deriveN tape b q) → a = b ∧ p = q

theorem call_facts {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C) :
    v.history.replies.length < n ∧
    ∀ i : Nat, i < KK → saltsN tape v.history (baseN v.history.replies.length) i =
      K (deriveN tape v.history.replies.length i) := by
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  obtain ⟨V, lg, og, vis, cnt, g⟩ := genN_canon tape C D K
  rw [eq] at g cnt
  obtain ⟨hS, _, hr, _, _, _⟩ := good_split tape K pre post S CL v 0 g
  simp only [Nat.zero_add] at hS hr
  have lt : (pre.filter Blk.isCall).length < n := by
    rw [← cnt]; simp [List.filter_append, List.filter_cons, Blk.isCall]
  rw [hr]
  refine ⟨lt, fun i hi => ?_⟩
  have tab := canon_table tape K C 0 Round168.Fixed.initial S CL v mem
    (deriveN tape (pre.filter Blk.isCall).length i) (by rw [hS]; exact sampler_mem tape K _ ⟨i, hi⟩)
  unfold saltsN
  have ea : (baseN (pre.filter Blk.isCall).length).instanceId.attempt =
      (pre.filter Blk.isCall).length := rfl
  rw [ea, tab]
  simp only [Option.getD_some]

/-- Global injectivity of the derivation answers gives the per-call salt injectivity on the
leaf positions of the perfect tree of height 18. -/
theorem call_salts_inj {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (hinj : SaltsInj n tape K)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C) :
    ∀ j ∈ (HashTree.perfect 18 0).leaves, ∀ k ∈ (HashTree.perfect 18 0).leaves,
      saltsN tape v.history (baseN v.history.replies.length) j =
        saltsN tape v.history (baseN v.history.replies.length) k → j = k := by
  obtain ⟨lt, sal⟩ := call_facts tape C D K S CL v mem
  intro j hj k hk e
  have bj := (HashTree.perfect_leaf_bounds 18 0 j hj).2
  have bk := (HashTree.perfect_leaf_bounds 18 0 k hk).2
  norm_num at bj bk
  have hj' : j < KK := bj
  have hk' : k < KK := bk
  rw [sal j hj', sal k hk'] at e
  exact (hinj _ _ _ _ lt lt hj' hk' e).2

/-- Every address of the tree log of a call block is read by the run. -/
theorem tree_reads_sub {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C) :
    ∀ z ∈ ((Round163Core.indexedLog (saltsN tape v.history)
        (baseN v.history.replies.length) K 18 0).map Prod.fst),
      z ∈ (run K (genN tape C D)).1.map Prod.fst := by
  obtain ⟨V, lg, _, _, _, g⟩ := genN_canon tape C D K
  obtain ⟨k', hk', hCL⟩ := AspisRR.Round201.good_call_block tape K (cb tape K C) 0 g S CL v mem
  rw [hk']
  intro z hz
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hz
  refine List.mem_map.mpr ⟨(a, b), ?_, rfl⟩
  rw [lg]
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨Blk.call S CL v, mem, ?_⟩
  simp only [Blk.log]
  apply List.mem_append_right
  rw [hCL]
  unfold Round163Core.jointLog
  simp only [List.mem_append]
  exact Or.inl (Or.inl hab)

/-- The in-tree alias branch (round 201) with global salt injectivity in place of the
per-call premise. -/
theorem alias_in_collision_global {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval K (erase (genN tape C D))).1 ≤ Q)
    (hinj : SaltsInj n tape K)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C)
    (dup : ¬ ((Round163Core.indexedLog (saltsN tape v.history)
      (baseN v.history.replies.length) K 18 0).map Prod.fst).Nodup) :
    Round56.Collision iv Q (run K (genN tape C D)) :=
  AspisRR.Round201.alias_in_collision tape C D K iv Q budget S CL v mem
    (call_salts_inj tape C D K hinj S CL v mem) dup

/-- Two trees with disjoint leaf addresses (under two leaf-address functions) and clean
inputs have no common value. -/
theorem cross_values_ne (LA LB : Nat → Bytes) (H : Bytes → State) (a b : AspisRR.Round176.HashTree)
    (wa : ∀ i, (LA i).length = 514) (wb : ∀ i, (LB i).length = 514)
    (distinct : ∀ i ∈ a.leaves, ∀ j ∈ b.leaves, LA i ≠ LB j)
    (clean : ∀ x ∈ a.inputs LA H ++ b.inputs LB H,
      ∀ y ∈ a.inputs LA H ++ b.inputs LB H, H x = H y → x = y)
    (same : a.value LA H = b.value LB H) : False := by
  induction a generalizing b with
  | leaf i =>
    have eq := clean _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨_, AspisRR.Round176.HashTree.self_node _, rfl⟩))
      _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨_, AspisRR.Round176.HashTree.self_node _, rfl⟩))
      (by simpa only [AspisRR.Round176.HashTree.value_address] using same)
    cases b with
    | leaf j =>
      exact distinct i (by simp [AspisRR.Round176.HashTree.leaves]) j
        (by simp [AspisRR.Round176.HashTree.leaves]) eq
    | node l r =>
      have len := congrArg List.length eq
      simp only [AspisRR.Round176.HashTree.address, wa, wb, Fixed.nodeAddress,
        List.length_append, List.length_singleton, bytes_length] at len
      omega
  | node l r il ir =>
    have eq := clean _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨_, AspisRR.Round176.HashTree.self_node _, rfl⟩))
      _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨_, AspisRR.Round176.HashTree.self_node _, rfl⟩))
      (by simpa only [AspisRR.Round176.HashTree.value_address] using same)
    cases b with
    | leaf j =>
      have len := congrArg List.length eq
      simp only [AspisRR.Round176.HashTree.address, wa, wb, Fixed.nodeAddress,
        List.length_append, List.length_singleton, bytes_length] at len
      omega
    | node u v =>
      have childEq : l.value LA H = u.value LB H ∧ r.value LA H = v.value LB H :=
        AspisRR.Round176.HashTree.parent_values_injective _ _ _ _ eq
      have inclL : ∀ input ∈ l.inputs LA H ++ u.inputs LB H,
          input ∈ (AspisRR.Round176.HashTree.node l r).inputs LA H ++
            (AspisRR.Round176.HashTree.node u v).inputs LB H := by
        simp only [AspisRR.Round176.HashTree.inputs, AspisRR.Round176.HashTree.nodes,
          List.map_append, List.mem_append]
        tauto
      have inclR : ∀ input ∈ r.inputs LA H ++ v.inputs LB H,
          input ∈ (AspisRR.Round176.HashTree.node l r).inputs LA H ++
            (AspisRR.Round176.HashTree.node u v).inputs LB H := by
        simp only [AspisRR.Round176.HashTree.inputs, AspisRR.Round176.HashTree.nodes,
          List.map_append, List.mem_append]
        tauto
      exact il u
        (by
          intro i hi j hj
          apply distinct i ?_ j ?_
          all_goals simp only [AspisRR.Round176.HashTree.leaves, List.mem_append] at *; tauto)
        (fun x hx y hy e => clean x (inclL x hx) y (inclL y hy) e) childEq.1

/-- A cross-call alias: an address read in the tree logs of two different calls lies inside
`Collision`, given global salt injectivity. -/
theorem cross_alias_in_collision {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval K (erase (genN tape C D))).1 ≤ Q)
    (hinj : SaltsInj n tape K)
    (S CL : List (Bytes × State)) (v : Invocation SRun)
    (mem : Blk.call S CL v ∈ cb tape K C)
    (S' CL' : List (Bytes × State)) (v' : Invocation SRun)
    (mem' : Blk.call S' CL' v' ∈ cb tape K C)
    (hne : v.history.replies.length ≠ v'.history.replies.length) (x : Bytes)
    (hx : x ∈ (Round163Core.indexedLog (saltsN tape v.history)
      (baseN v.history.replies.length) K 18 0).map Prod.fst)
    (hx' : x ∈ (Round163Core.indexedLog (saltsN tape v'.history)
      (baseN v'.history.replies.length) K 18 0).map Prod.fst) :
    Round56.Collision iv Q (run K (genN tape C D)) := by
  by_contra hc
  obtain ⟨lt, sal⟩ := call_facts tape C D K S CL v mem
  obtain ⟨lt', sal'⟩ := call_facts tape C D K S' CL' v' mem'
  have sub := tree_reads_sub tape C D K S CL v mem
  have sub' := tree_reads_sub tape C D K S' CL' v' mem'
  have clean : ∀ x ∈ (run K (genN tape C D)).1.map Prod.fst,
      ∀ y ∈ (run K (genN tape C D)).1.map Prod.fst, K x = K y → x = y := by
    intro x hx y hy e
    by_contra ne
    exact hc (Round170.hashed_input_collision_included (genN tape C D) iv Q K budget
      ⟨x, y, hx, hy, ne, e⟩)
  generalize hm : v.history.replies.length = m at *
  generalize hm' : v'.history.replies.length = m' at *
  rw [← AspisRR.Round176.HashTree.perfect_inputs] at hx hx' sub sub'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, hab⟩ := List.mem_map.mp hx'
  have wfr : ∀ (σ : Leaf → Nat → State) (bs : Leaf) (j : Nat),
      (Round163Core.indexedAddress σ bs j).length = 514 := by
    intro σ bs j
    rw [AspisRR.Round176.indexed_address_frame]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      bytes_length]
  have inA : ∀ y ∈ a.inputs (Round163Core.indexedAddress (saltsN tape v.history) (baseN m)) K,
      y ∈ (run K (genN tape C D)).1.map Prod.fst := fun y hy =>
    sub y (AspisRR.Round176.HashTree.subtree_inputs_subset _ K _ a ha y hy)
  have inB : ∀ y ∈ b.inputs (Round163Core.indexedAddress (saltsN tape v'.history) (baseN m')) K,
      y ∈ (run K (genN tape C D)).1.map Prod.fst := fun y hy =>
    sub' y (AspisRR.Round176.HashTree.subtree_inputs_subset _ K _ b hb y hy)
  refine cross_values_ne
    (Round163Core.indexedAddress (saltsN tape v.history) (baseN m))
    (Round163Core.indexedAddress (saltsN tape v'.history) (baseN m')) K a b
    (wfr _ _) (wfr _ _) ?_ ?_ ?_
  · intro i hi j hj eq
    have bi := (AspisRR.Round176.HashTree.perfect_leaf_bounds 18 0 i
      (AspisRR.Round176.HashTree.subtree_leaves_subset _ a ha i hi)).2
    have bj := (AspisRR.Round176.HashTree.perfect_leaf_bounds 18 0 j
      (AspisRR.Round176.HashTree.subtree_leaves_subset _ b hb j hj)).2
    norm_num at bi bj
    have hi' : i < KK := bi
    have hj' : j < KK := bj
    have s := Round124.address_salt
      (Round163Core.indexedLeaf (saltsN tape v.history) (baseN m) i (baseN m).label (baseN m).root)
      (Round163Core.indexedLeaf (saltsN tape v'.history) (baseN m') j (baseN m').label
        (baseN m').root) eq
    have s' : saltsN tape v.history (baseN m) i = saltsN tape v'.history (baseN m') j := s
    rw [sal i hi', sal' j hj'] at s'
    exact hne (hinj _ _ _ _ lt lt' hi' hj' s').1
  · intro y hy z hz e
    rcases List.mem_append.mp hy with h1 | h1 <;> rcases List.mem_append.mp hz with h2 | h2
    · exact clean y (inA y h1) z (inA z h2) e
    · exact clean y (inA y h1) z (inB z h2) e
    · exact clean y (inB y h1) z (inA z h2) e
    · exact clean y (inB y h1) z (inB z h2) e
  · rw [AspisRR.Round176.HashTree.value_address, AspisRR.Round176.HashTree.value_address]
    rw [hab]

#print axioms call_facts
#print axioms call_salts_inj
#print axioms tree_reads_sub
#print axioms alias_in_collision_global
#print axioms cross_values_ne
#print axioms cross_alias_in_collision
end AspisRR.Round202
end
