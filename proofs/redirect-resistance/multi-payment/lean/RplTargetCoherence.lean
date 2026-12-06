import RplPublicationBounds
import RplFieldCoherence

/-! Structural target coherence of the tree reader. Repeated leaf payloads
are an explicit publication property; the sampled-field binding is separate. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open PVSim PVSim.Causal PVSim.Prelude V1Close
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeReplayX PTOP.ComposeReadback49cP PTOP.ComposeSeparation36sP
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] PModel.offset

/-- A bounded slot identifies its tree, level and position. -/
theorem treeSlot_coordinates_eq (t u : Fin 3) (l k p q : Nat)
    (hl : l ≤ treeHeightX) (hk : k ≤ treeHeightX)
    (hp : p < PModel.width treeHeightX l) (hq : q < PModel.width treeHeightX k)
    (same : treeSlot t l p = treeSlot u k q) : t = u ∧ l = k ∧ p = q := by
  by_cases ht : t = u
  · subst u
    exact ⟨rfl, treeSlot_level_eq t l k p q hp hq same⟩
  · exfalso
    have bp := offset_lt49 l p hl hp
    have bq := offset_lt49 k q hk hq
    have count := height18_count36s
    fin_cases t <;> fin_cases u <;>
      simp [treeSlot, rootValueSlots, treeHeightX] at ht same <;> omega

/-- A shared opened position carries the same whole leaf record. -/
def OpeningLeavesCoherent (p : PVSim.Causal.Publication) : Prop :=
  ∀ q ∈ p.openings, ∀ q' ∈ p.openings, ∀ t : Fin 3,
    (opening q t).position = (opening q' t).position →
      (opening q t).leaf = (opening q' t).leaf

theorem leafTasks_targetCoherent (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (leaves : OpeningLeavesCoherent p) :
    TargetCoherent (leafTasks p) := by
  intro a ha b hb same
  obtain ⟨qa, hqa, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨ta, hta, rfl⟩ := List.mem_map.mp ha
  obtain ⟨qb, hqb, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp hb
  have hpa := position_div_width treeHeightX 0 (opening qa ta).position (by omega) (bounded qa hqa ta)
  have hpb := position_div_width treeHeightX 0 (opening qb tb).position (by omega) (bounded qb hqb tb)
  simp only [pow_zero, Nat.div_one] at hpa hpb
  have coords := treeSlot_coordinates_eq ta tb 0 0 _ _ (by omega) (by omega) hpa hpb same
  obtain ⟨rfl, _, hpos⟩ := coords
  have he := leaves qa hqa qb hqb ta hpos
  dsimp only
  rw [hpos, he]

/-- Node targets determine their ordered child slots, across all levels. -/
theorem levelTasks_target_eq (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (l k : Nat)
    (hl : l ≤ treeHeightX) (hk : k ≤ treeHeightX)
    (a : Task) (ha : a ∈ levelTasks p l) (b : Task) (hb : b ∈ levelTasks p k)
    (same : a.target = b.target) : a = b := by
  obtain ⟨qa, hqa, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨ta, hta, rfl⟩ := List.mem_map.mp ha
  obtain ⟨qb, hqb, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp hb
  have hpa := position_div_width treeHeightX l (opening qa ta).position hl (bounded qa hqa ta)
  have hpb := position_div_width treeHeightX k (opening qb tb).position hk (bounded qb hqb tb)
  obtain ⟨rfl, rfl, hpos⟩ := treeSlot_coordinates_eq ta tb l k _ _ hl hk hpa hpb same
  dsimp only
  rw [hpos]

/-- A leaf target cannot alias a positive-level node target. -/
theorem leafTasks_target_ne_levelTasks (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (k : Nat) (hk : 0 < k) (hh : k ≤ treeHeightX)
    (a : Task) (ha : a ∈ leafTasks p) (b : Task) (hb : b ∈ levelTasks p k) :
    a.target ≠ b.target := by
  obtain ⟨qa, hqa, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨ta, hta, rfl⟩ := List.mem_map.mp ha
  obtain ⟨qb, hqb, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp hb
  have hpa := position_div_width treeHeightX 0 (opening qa ta).position (by omega) (bounded qa hqa ta)
  have hpb := position_div_width treeHeightX k (opening qb tb).position hh (bounded qb hqb tb)
  simp only [pow_zero, Nat.div_one] at hpa
  intro same
  have hlevel := treeSlot_levels_eq ta tb 0 k _ _ (by omega) hh hpa hpb same
  omega

theorem treeTasks_targetCoherent (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (leaves : OpeningLeavesCoherent p) :
    TargetCoherent (treeTasks p) := by
  intro a ha b hb same
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact leafTasks_targetCoherent p bounded leaves a ha b hb same
  · obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
    exact False.elim (leafTasks_target_ne_levelTasks p bounded (k+1) (by omega)
      (by have := List.mem_range.mp hk; omega) a ha b hb same)
  · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
    exact False.elim (leafTasks_target_ne_levelTasks p bounded (l+1) (by omega)
      (by have := List.mem_range.mp hl; omega) b hb a ha same.symm)
  · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
    exact levelTasks_target_eq p bounded (l+1) (k+1)
      (by have := List.mem_range.mp hl; omega) (by have := List.mem_range.mp hk; omega)
      a ha b hb same

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.treeSlot_coordinates_eq
#print axioms ManySpend.Rpl.leafTasks_targetCoherent
#print axioms ManySpend.Rpl.levelTasks_target_eq
#print axioms ManySpend.Rpl.leafTasks_target_ne_levelTasks
#print axioms ManySpend.Rpl.treeTasks_targetCoherent
