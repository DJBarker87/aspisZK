import RplTaskCarrier

/-! Tree-reader targets lie strictly below roots and outside every opened
salt coordinate. These are structural facts needed to freeze task selection. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] PModel.offset

def saltSlot (t : Fin 3) (pos : Nat) : Slot :=
  if t = 0 then (.c1Salts,2*pos+1) else
    if t = 1 then (.c2Salts,2*pos+1) else (.opening,10+(2*pos+1))

theorem treeTasks_target_shape (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (a : Task) (ha : a ∈ treeTasks p) :
    ∃ t : Fin 3, ∃ l pos : Nat, l < treeHeightX ∧
      pos < PModel.width treeHeightX l ∧ a.target = treeSlot t l pos := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    refine ⟨t,0,(opening q t).position,?_,?_,rfl⟩
    · unfold treeHeightX; omega
    · simpa only [pow_zero, Nat.div_one] using
        position_div_width treeHeightX 0 (opening q t).position (by omega) (bounded q hq t)
  · obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have hlevel : j+1 < treeHeightX := by have := List.mem_range.mp hj; omega
    exact ⟨t,j+1,(opening q t).position/2^(j+1),hlevel,
      position_div_width treeHeightX (j+1) _ (by omega) (bounded q hq t),rfl⟩

theorem treeTasks_target_ne_root (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (a : Task) (ha : a ∈ treeTasks p) (u : Fin 3) :
    a.target ≠ treeSlot u treeHeightX 0 := by
  obtain ⟨t,l,pos,hl,hpos,htarget⟩ := treeTasks_target_shape p bounded a ha
  rw [htarget]
  intro same
  have hroot : 0 < PModel.width treeHeightX treeHeightX := by simp [PModel.width]
  have he := treeSlot_levels_eq t u l treeHeightX pos 0 (by omega) le_rfl hpos hroot same
  omega

/-- The folded salt region ends before the folded tree-value region. -/
theorem treeSlot_ne_saltSlot (t u : Fin 3) (l pos saltPos : Nat)
    (hsalt : saltPos < 2^treeHeightX) : treeSlot t l pos ≠ saltSlot u saltPos := by
  change saltPos < 2^18 at hsalt
  fin_cases t <;> fin_cases u <;>
    simp [treeSlot, rootValueSlots, saltSlot, treeHeightX] <;> omega

theorem treeTasks_target_ne_salt (p : PVSim.Causal.Publication)
    (bounded : OpeningPositionsBounded p) (a : Task) (ha : a ∈ treeTasks p)
    (q : QueryOpening8) (hq : q ∈ p.openings) (u : Fin 3) :
    a.target ≠ saltSlot u (opening q u).position := by
  obtain ⟨t,l,pos,hl,hpos,htarget⟩ := treeTasks_target_shape p bounded a ha
  rw [htarget]
  exact treeSlot_ne_saltSlot t u l pos _ (bounded q hq u)

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.treeTasks_target_shape
#print axioms ManySpend.Rpl.treeTasks_target_ne_root
#print axioms ManySpend.Rpl.treeSlot_ne_saltSlot
#print axioms ManySpend.Rpl.treeTasks_target_ne_salt
