import AspisPrivacyCertificate63_70kk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The pure ordinal form of an arbitrary parent-reader support list.
This is a list-coordinate calculation, not another native transcript induction. -/
theorem parent_coordinate_form70 (block : Block33) (base : Nat) (n : Nat) :
    ∀ (level pos : Nat) (c : Block33 × Nat), c ∈ parentCoordinates70 block base level pos n →
      ∃ j, j < n ∧ c = (block,base+PModel.offset treeHeightX (level+j+1)+pos/2^(j+1)) := by
  induction n with
  | zero => intro level pos c member; simp only [parentCoordinates70,List.not_mem_nil] at member
  | succ n ih =>
    intro level pos c member
    simp only [parentCoordinates70,List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨0,by omega,by simp only [Nat.add_zero,Nat.zero_add,Nat.pow_one]⟩
    · obtain ⟨j,jb,eq⟩ := ih (level+1) (pos/2) c member
      refine ⟨j+1,by omega,?_⟩
      rw [eq]
      have div : (pos/2)/2^(j+1) = pos/2^((j+1)+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]; congr 1; omega
      rw [div]
      simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

#print axioms parent_coordinate_form70
end PTOP.AspisPrivacyCertificate62
