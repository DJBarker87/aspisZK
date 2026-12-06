import AspisPrivacyCertificate63_70ee

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Every reconstructed semantic row carries both phase reads. -/
theorem semantic_phases_replay70 (x : AspisRR.Public) (g : GamePublication) (r : Nat) (bound_added : r < 27) :
    (challengeInput (g.answer10 (1+3*r)),g.answer10 (2+3*r)) ∈ transcriptReads10 x g ∧
    (advanceInput (g.answer10 (1+3*r)),g.answer10 (3+3*r)) ∈ transcriptReads10 x g := by
  have include_added : ∀ e ∈ (semanticRow10 g r).reads x, e ∈ transcriptReads10 x g := by
    intro e member_added
    have inner_added : e ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x) :=
      List.mem_flatMap.mpr ⟨r,List.mem_range.mpr bound_added,member_added⟩
    simp only [transcriptReads10,List.mem_append]
    tauto
  constructor
  · apply include_added
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · apply include_added
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Every reconstructed opening row carries both phase reads, with the
literal row27..30 answer indices. -/
theorem opening_phases_replay70 (x : AspisRR.Public) (g : GamePublication) (j : Nat) (bound_added : j < 4) :
    (challengeInput (g.answer10 (83+3*j)),g.answer10 (84+3*j)) ∈ transcriptReads10 x g ∧
    (advanceInput (g.answer10 (83+3*j)),g.answer10 (85+3*j)) ∈ transcriptReads10 x g := by
  have include_added : ∀ e ∈ (openingRow10 g (27+j)).reads, e ∈ transcriptReads10 x g := by
    intro e member_added
    have inner_added : e ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads) :=
      List.mem_flatMap.mpr ⟨27+j,List.mem_range'.mpr ⟨by omega,by omega⟩,member_added⟩
    simp only [transcriptReads10,List.mem_append]
    tauto
  have slots_added : (openingRow10 g (27+j)).absorbed = g.answer10 (83+3*j) ∧
      (openingRow10 g (27+j)).squeezed = g.answer10 (84+3*j) ∧
      (openingRow10 g (27+j)).advanced = g.answer10 (85+3*j) := by
    change g.answer10 (3*(27+j)+2) = _ ∧ g.answer10 (3*(27+j)+3) = _ ∧ g.answer10 (3*(27+j)+4) = _
    rw [show 3*(27+j)+2=83+3*j by omega,show 3*(27+j)+3=84+3*j by omega,show 3*(27+j)+4=85+3*j by omega]
    exact ⟨rfl,rfl,rfl⟩
  constructor
  · apply include_added
    rw [← slots_added.1,← slots_added.2.1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · apply include_added
    rw [← slots_added.1,← slots_added.2.2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Scanner absorb answer95 has pair0's literal phase addresses in replay. -/
theorem scanner_phases_replay70 (x : AspisRR.Public) (g : GamePublication) :
    (challengeInput (g.answer10 95),g.answer10 96) ∈ transcriptReads10 x g ∧
    (advanceInput (g.answer10 95),g.answer10 97) ∈ transcriptReads10 x g := by
  have include_added : ∀ e ∈ (scannerPair10 g 0).reads, e ∈ transcriptReads10 x g := by
    intro e member_added
    have pair_added : scannerPair10 g 0 ∈ (scanner10 g).pairs := by
      exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
    have inner_added : e ∈ (scanner10 g).reads := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,pair_added,member_added⟩)
    simp only [transcriptReads10,List.mem_append]
    tauto
  exact ⟨include_added _ List.mem_cons_self,include_added _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Rho absorb answer112 carries both literal phase reads. -/
theorem rho_phases_replay70 (x : AspisRR.Public) (g : GamePublication) :
    (challengeInput (g.answer10 112),g.answer10 113) ∈ transcriptReads10 x g ∧
    (advanceInput (g.answer10 112),g.answer10 114) ∈ transcriptReads10 x g := by
  have include_added : ∀ e ∈ (rhoRow10 g).reads, e ∈ transcriptReads10 x g := by
    intro e member_added
    simp only [transcriptReads10,List.mem_append]
    tauto
  exact ⟨include_added _ (List.mem_cons_of_mem _ List.mem_cons_self),
    include_added _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- Exactly the 27 semantic, four opening, scanner and rho absorb slots. -/
def AbsorbSlot70 (i : Nat) : Prop :=
  (∃ r < 27, i = 1+3*r) ∨ (∃ j < 4, i = 83+3*j) ∨ i = 95 ∨ i = 112

theorem absorb_slot_phases_replay70 (x : AspisRR.Public) (g : GamePublication) (i : Nat)
    (slot_added : AbsorbSlot70 i) :
    (challengeInput (g.answer10 i),g.answer10 (i+1)) ∈ transcriptReads10 x g ∧
    (advanceInput (g.answer10 i),g.answer10 (i+2)) ∈ transcriptReads10 x g := by
  rcases slot_added with ⟨r,bound,rfl⟩ | ⟨j,bound,rfl⟩ | rfl | rfl
  · simpa only [show 1+3*r+1=2+3*r by omega,show 1+3*r+2=3+3*r by omega] using semantic_phases_replay70 x g r bound
  · simpa only [show 83+3*j+1=84+3*j by omega,show 83+3*j+2=85+3*j by omega] using opening_phases_replay70 x g j bound
  · exact scanner_phases_replay70 x g
  · exact rho_phases_replay70 x g

#print axioms semantic_phases_replay70
#print axioms opening_phases_replay70
#print axioms scanner_phases_replay70
#print axioms rho_phases_replay70
#print axioms absorb_slot_phases_replay70
end PTOP.AspisPrivacyCertificate62
