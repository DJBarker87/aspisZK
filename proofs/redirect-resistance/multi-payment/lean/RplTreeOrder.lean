import RplSlotStability

/-! The actual level-ordered tree task list is triangular. This uses symbolic
offset injectivity and the existing pinned tree-size theorem, never reduction
of a complete generated tree. -/
namespace ManySpend.Rpl
open PVSim PVSim.Causal PVSim.Prelude V1Close
open PTOP.ComposeReplayX PTOP.ComposeReadback49cP PTOP.ComposeSeparation36sP
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical
attribute [local irreducible] PModel.offset

/-- Different bounded levels cannot alias, even across the three tree regions. -/
theorem treeSlot_levels_eq (t u : Fin 3) (l k p q : Nat)
    (hl : l ≤ treeHeightX) (hk : k ≤ treeHeightX)
    (hp : p < PModel.width treeHeightX l) (hq : q < PModel.width treeHeightX k)
    (same : treeSlot t l p = treeSlot u k q) : l = k := by
  by_cases ht : t = u
  · subst u
    exact (treeSlot_level_eq t l k p q hp hq same).1
  · exfalso
    have bp := offset_lt49 l p hl hp
    have bq := offset_lt49 k q hk hq
    have count := height18_count36s
    fin_cases t <;> fin_cases u <;>
      simp [treeSlot, rootValueSlots, treeHeightX] at ht same <;> omega

/-- Build triangular lists from blocks with no forward dependency. -/
theorem orderedTasks_append (left right : List Task)
    (hl : OrderedTasks left) (hr : OrderedTasks right)
    (apart : ∀ a ∈ left, ∀ c ∈ a.dependencies, ∀ b ∈ right, c ≠ b.target) :
    OrderedTasks (left ++ right) := by
  induction left with
  | nil => exact hr
  | cons a rest ih =>
    refine ⟨?_, ih hl.2 (fun b hb => apart b (by simp [hb]))⟩
    intro c hc hm
    change c ∈ ((a :: rest) ++ right).map Task.target at hm
    simp only [List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hl.1 c hc hm
    · obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
      exact apart a (by simp) c hc b hb heq.symm

theorem orderedTasks_of_apart (tasks : List Task)
    (apart : ∀ a ∈ tasks, ∀ c ∈ a.dependencies, ∀ b ∈ tasks, c ≠ b.target) :
    OrderedTasks tasks := by
  induction tasks with
  | nil => trivial
  | cons a rest ih =>
    refine ⟨?_, ih (fun b hb c hc d hd => apart b (by simp [hb]) c hc d (by simp [hd]))⟩
    intro c hc hm
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact apart a (by simp) c hc b hb heq.symm

theorem leafTasks_dependencies (p : PVSim.Causal.Publication) (a : Task)
    (ha : a ∈ leafTasks p) : a.dependencies = [] := by
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  rfl

theorem levelTasks_apart (p : PVSim.Causal.Publication) (bounded : OpeningPositionsBounded p)
    (l k : Nat) (hl : 0 < l) (hlk : l ≤ k) (hk : k ≤ treeHeightX)
    (a : Task) (ha : a ∈ levelTasks p l)
    (c : Slot) (hc : c ∈ a.dependencies)
    (b : Task) (hb : b ∈ levelTasks p k) : c ≠ b.target := by
  obtain ⟨qa, hqa, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨ta, hta, rfl⟩ := List.mem_map.mp ha
  obtain ⟨qb, hqb, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp hb
  have hpa := position_div_width treeHeightX l (opening qa ta).position (by omega) (bounded qa hqa ta)
  have hpb := position_div_width treeHeightX k (opening qb tb).position hk (bounded qb hqb tb)
  have hchild := child_width treeHeightX l ((opening qa ta).position / 2^l) hl (by omega) hpa
  simp only [Task.dependencies, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · intro heq
    have levels := treeSlot_levels_eq ta tb (l-1) k _ _ (by omega) hk hchild.1 hpb heq
    omega
  · intro heq
    have levels := treeSlot_levels_eq ta tb (l-1) k _ _ (by omega) hk hchild.2 hpb heq
    omega

theorem levelTasks_ordered (p : PVSim.Causal.Publication) (bounded : OpeningPositionsBounded p)
    (l : Nat) (hl : 0 < l) (hh : l ≤ treeHeightX) : OrderedTasks (levelTasks p l) :=
  orderedTasks_of_apart _ (levelTasks_apart p bounded l l hl le_rfl hh)

/-- Every prefix of whole levels respects child-before-parent order. -/
theorem treeTasks_prefix_ordered (p : PVSim.Causal.Publication) (bounded : OpeningPositionsBounded p)
    (n : Nat) (hn : n < treeHeightX) :
    OrderedTasks (leafTasks p ++ (List.range n).flatMap (fun l => levelTasks p (l+1))) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    apply orderedTasks_of_apart
    intro a ha c hc
    rw [leafTasks_dependencies p a ha] at hc
    contradiction
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← List.append_assoc]
    apply orderedTasks_append _ _ (ih (by omega))
      (levelTasks_ordered p bounded (n+1) (by omega) (by omega))
    intro a ha c hc b hb
    rcases List.mem_append.mp ha with ha | ha
    · rw [leafTasks_dependencies p a ha] at hc
      contradiction
    · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
      have hl' := List.mem_range.mp hl
      exact levelTasks_apart p bounded (l+1) (n+1) (by omega) (by omega) (by omega) a ha c hc b hb

theorem treeTasks_ordered (p : PVSim.Causal.Publication) (bounded : OpeningPositionsBounded p) :
    OrderedTasks (treeTasks p) := by
  apply treeTasks_prefix_ordered p bounded (treeHeightX-1)
  unfold treeHeightX
  omega

theorem treeTasks_triangular (p : PVSim.Causal.Publication) (bounded : OpeningPositionsBounded p) :
    ManySpend.RplOrdered.Triangular Task.target taskAddress (treeTasks p) :=
  orderedTasks_triangular _ (treeTasks_ordered p bounded)

end
end ManySpend.Rpl
#print axioms ManySpend.Rpl.treeSlot_levels_eq
#print axioms ManySpend.Rpl.orderedTasks_append
#print axioms ManySpend.Rpl.orderedTasks_of_apart
#print axioms ManySpend.Rpl.leafTasks_dependencies
#print axioms ManySpend.Rpl.levelTasks_apart
#print axioms ManySpend.Rpl.levelTasks_ordered
#print axioms ManySpend.Rpl.treeTasks_prefix_ordered
#print axioms ManySpend.Rpl.treeTasks_ordered
#print axioms ManySpend.Rpl.treeTasks_triangular
