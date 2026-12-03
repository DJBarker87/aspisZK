import RplTaskReadback

/-! Slot-local address stability for actual leaf/non-top-node tasks.
All layout constants remain behind treeHeightX, treeSlot and PModel.width. -/
namespace ManySpend.Rpl
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeReplayX PTOP.ComposeReadback49cP
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical
attribute [local irreducible] PModel.offset

theorem treeSlot_level_eq (t : Fin 3) (l k p q : Nat)
    (hp : p < PModel.width treeHeightX l)
    (hq : q < PModel.width treeHeightX k)
    (same : treeSlot t l p = treeSlot t k q) : l = k ∧ p = q := by
  have hs := congrArg Prod.snd same
  dsimp only [treeSlot] at hs
  apply offset_inj49 treeHeightX l k p q hp hq
  omega

theorem position_div_width (height level pos : Nat) (hl : level ≤ height)
    (hp : pos < 2^height) : pos / 2^level < PModel.width height level := by
  unfold PModel.width
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  rw [← pow_add, Nat.sub_add_cancel hl]
  exact hp

theorem child_width (height level pos : Nat) (hl : 0 < level) (hh : level ≤ height)
    (hp : pos < PModel.width height level) :
    2*pos < PModel.width height (level-1) ∧
      2*pos+1 < PModel.width height (level-1) := by
  have hw : PModel.width height (level-1) = 2 * PModel.width height level := by
    unfold PModel.width
    have hs : height - (level-1) = (height-level)+1 := by omega
    rw [hs, pow_succ, Nat.mul_comm]
  rw [hw]
  omega

theorem node_target_not_child (t : Fin 3) (level pos : Nat)
    (hl : 0 < level) (hh : level ≤ treeHeightX)
    (hp : pos < PModel.width treeHeightX level) :
    treeSlot t level pos ≠ treeSlot t (level-1) (2*pos) ∧
      treeSlot t level pos ≠ treeSlot t (level-1) (2*pos+1) := by
  have hc := child_width treeHeightX level pos hl hh hp
  constructor
  · intro same
    have heq := (treeSlot_level_eq t level (level-1) pos (2*pos) hp hc.1 same).1
    omega
  · intro same
    have heq := (treeSlot_level_eq t level (level-1) pos (2*pos+1) hp hc.2 same).1
    omega

/-- A malformed arbitrary publication need not obey the pinned tree range. -/
def OpeningPositionsBounded (p : PVSim.Causal.Publication) : Prop :=
  ∀ q ∈ p.openings, ∀ t : Fin 3, (opening q t).position < 2^treeHeightX

theorem treeTasks_target_not_dependency (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (a : Task) (ha : a ∈ treeTasks p) :
    a.target ∉ a.dependencies := by
  simp only [treeTasks, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    simp only [Task.dependencies, List.not_mem_nil, not_false_eq_true]
  · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have hl' := List.mem_range.mp hl
    have hh : l+1 ≤ treeHeightX := by omega
    have hp := position_div_width treeHeightX (l+1) (opening q t).position hh (bounded q hq t)
    have hc := node_target_not_child t (l+1) ((opening q t).position / 2^(l+1))
      (by omega) hh hp
    simpa only [Task.target, Task.dependencies, List.mem_cons, List.mem_singleton,
      not_or, List.not_mem_nil, not_false_eq_true, and_true] using hc

/-- This discharges the local address-before-own-label premise for every
actual task under the explicit position bound, without any oracle premise. -/
theorem treeTasks_address_setLabel (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (a : Task) (ha : a ∈ treeTasks p)
    (tr : TreeReader) (answer : State) :
    a.address (setLabel tr a.target answer) = a.address tr :=
  a.address_setLabel tr answer (treeTasks_target_not_dependency p bounded a ha)

end
end ManySpend.Rpl
#print axioms ManySpend.Rpl.treeSlot_level_eq
#print axioms ManySpend.Rpl.position_div_width
#print axioms ManySpend.Rpl.child_width
#print axioms ManySpend.Rpl.node_target_not_child
#print axioms ManySpend.Rpl.treeTasks_target_not_dependency
#print axioms ManySpend.Rpl.treeTasks_address_setLabel
