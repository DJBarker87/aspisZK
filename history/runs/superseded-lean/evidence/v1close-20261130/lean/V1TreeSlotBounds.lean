import V1ReplayFootprint

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeReadback49cP PTOP.ComposeSeparation36sP PTOP.ComposeReplayX
open PTOP.ComposeFactor33P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] PModel.offset

theorem parent_position_bound (level pos : Nat) (hl : level < 18)
    (hp : pos < PModel.width 18 level) : pos/2 < PModel.width 18 (level+1) := by
  have hw : PModel.width 18 level = 2*PModel.width 18 (level+1) := by
    unfold PModel.width
    have h : 18-level = (18-(level+1))+1 := by omega
    rw [h,pow_succ,Nat.mul_comm]
  rw [hw] at hp
  omega

/-- All replay parents stay inside the full tree, including its root. -/
theorem parent_slots_bounded (b : Block33) (base level pos n : Nat)
    (hl : level+n ≤ 18) (hp : pos < PModel.width 18 level)
    (q : Block33 × Nat) (hq : q ∈ parentSlots b base level pos n) :
    ∃ j, j < PModel.offset 18 19 ∧ q = (b,base+j) := by
  induction n generalizing level pos with
  | zero => simp only [parentSlots,List.not_mem_nil] at hq
  | succ n ih =>
    have hpos := parent_position_bound level pos (by omega) hp
    simp only [parentSlots,List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨PModel.offset 18 (level+1)+pos/2,offset_lt49 _ _ (by omega) hpos,?_⟩
      simp only [treeHeightX,Nat.add_assoc]
    · exact ih (level+1) (pos/2) (by omega) hpos hq

/-- Leaf and sibling reads stay inside the full tree. -/
theorem path_value_slots_bounded (b : Block33) (base pos : Nat) (hp : pos < 2^18)
    (q : Block33 × Nat) (hq : q ∈ pathValueSlots b base pos) :
    ∃ j, j < PModel.offset 18 19 ∧ q = (b,base+j) := by
  simp only [pathValueSlots,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at hq
  rcases hq with rfl | ⟨l,hl,rfl⟩
  · refine ⟨pos,?_,rfl⟩
    have count := height18_count36s
    omega
  · exact ⟨PModel.offset 18 l+siblingIndex8 (pos/2^l),
      offset_lt49 l _ (by omega) (sib_lt49 pos l hl hp),rfl⟩

#print axioms parent_position_bound
#print axioms parent_slots_bounded
#print axioms path_value_slots_bounded
end V1Close
