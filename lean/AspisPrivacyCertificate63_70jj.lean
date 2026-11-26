import AspisPrivacyCertificate63_70ha

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Exhaustive static partition for the SAME single chain. No native
transcript induction or per-coordinate theorem is introduced. -/
theorem transcript_chain_partition70 (t : Fin 115) :
    (AbsorbSlot70 t.val ∨ t.val ∈ remainingTranscriptIndices70 ∨
      SqueezeSite70 (site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2)) ∧
    site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2 ≠ .statement ∧
    site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2 ≠ .poolBinding := by
  fin_cases t
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨0,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨1,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨2,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨3,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨4,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨5,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨6,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨7,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨8,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨9,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨10,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨11,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨12,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨13,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨14,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨15,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨16,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨17,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨18,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨19,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨20,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨21,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨22,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨23,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨24,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨25,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inl ⟨26,by omega,rfl⟩)
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inr (Or.inl ⟨0,by omega,rfl⟩))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inr (Or.inl ⟨1,by omega,rfl⟩))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inr (Or.inl ⟨2,by omega,rfl⟩))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inr (Or.inl ⟨3,by omega,rfl⟩))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inr (by norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]
  · refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (by decide))
    all_goals norm_num [transcriptCoordinateX,posPrefix40,A40,B40,site33,prefixSite33,openingSite33,SqueezeSite70]

#print axioms transcript_chain_partition70
end PTOP.AspisPrivacyCertificate62
