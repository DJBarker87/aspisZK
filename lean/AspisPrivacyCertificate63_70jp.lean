import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeChallenge40P
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Exact finite census of the 39 open advances. No source recurrence is evaluated. -/
def publishedAdvanceIndices70 : List Nat :=
  (List.range 27).map (fun r => 3+3*r) ++ [85,88,91,94] ++ (List.range 8).map (fun j => 97+2*j)

theorem published_advance_census70 (t : Fin 115) :
    (t.val ∈ remainingTranscriptIndices70 ∧ t.val ≠ 0 ∧ t.val ≠ 82 ∧ t.val ≠ 114) ↔
      t.val ∈ publishedAdvanceIndices70 := by
  fin_cases t <;> decide

theorem published_advance_sites70 (t : Fin 115) (ht : t.val ∈ publishedAdvanceIndices70) :
    (∃ r : Fin 27, t.val = 3+3*r.val ∧
      site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2 = .semantic r.val 2) ∨
    (∃ r : Fin 4, t.val = 85+3*r.val ∧
      site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2 = .opening (27+r.val) 2) ∨
    (∃ j : Fin 8, t.val = 97+2*j.val ∧
      site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2 = .queryPair j.val 1) := by
  fin_cases t
  · exact False.elim ((by decide : 0 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 1 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 2 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨0,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 4 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 5 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨1,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 7 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 8 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨2,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 10 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 11 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨3,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 13 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 14 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨4,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 16 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 17 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨5,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 19 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 20 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨6,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 22 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 23 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨7,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 25 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 26 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨8,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 28 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 29 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨9,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 31 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 32 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨10,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 34 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 35 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨11,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 37 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 38 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨12,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 40 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 41 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨13,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 43 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 44 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨14,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 46 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 47 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨15,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 49 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 50 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨16,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 52 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 53 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨17,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 55 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 56 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨18,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 58 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 59 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨19,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 61 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 62 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨20,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 64 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 65 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨21,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 67 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 68 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨22,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 70 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 71 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨23,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 73 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 74 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨24,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 76 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 77 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨25,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 79 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 80 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inl ⟨⟨26,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩
  · exact False.elim ((by decide : 82 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 83 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 84 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inl ⟨⟨0,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 86 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 87 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inl ⟨⟨1,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 89 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 90 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inl ⟨⟨2,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 92 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 93 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inl ⟨⟨3,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 95 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 96 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨0,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 98 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨1,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 100 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨2,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 102 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨3,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 104 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨4,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 106 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨5,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 108 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨6,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 110 ∉ publishedAdvanceIndices70) ht)
  · exact Or.inr (Or.inr ⟨⟨7,by decide⟩,rfl,by norm_num [site33,transcriptCoordinateX,posPrefix40,openingSite33,prefixSite33,A40,B40]⟩)
  · exact False.elim ((by decide : 112 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 113 ∉ publishedAdvanceIndices70) ht)
  · exact False.elim ((by decide : 114 ∉ publishedAdvanceIndices70) ht)

#print axioms published_advance_census70
#print axioms published_advance_sites70
end PTOP.AspisPrivacyCertificate62
