import AspisPrivacyCertificate63_70ll
import AspisPrivacyCertificate63_70lk
import AspisPrivacyCertificate63_70fr
import AspisPrivacyCertificate63_70kw
import AspisPrivacyCertificate63_70kn
import AspisPrivacyCertificate63_70f
import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70kq
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback49cP PTOP.ComposeReadback47P
open PTOP.ComposeArithmetic24P PVSim.PreludeJoin AspisRR.Fixed
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

set_option maxRecDepth 4096
/-- The literal support definition has exactly the three segment supports.
This is a list-membership identity; ordering and duplicate replay entries are
retained by the native replay itself. -/
theorem publishing_sites_split70 (k : Nat) (pub : Publication)
    (queries_added : ∀ q ∈ pub.queries, q < 2^18) (site : Nat × Site33) :
    site ∈ publishingReplaySites70 k pub ↔
      site ∈ (List.range 115).map (fun t => (k,site33 (transcriptCoordinateX t).1 (transcriptCoordinateX t).2)) ∨
      (∃ q ∈ pub.queries, site ∈ treePathSites70 k .c1 q ∨ site ∈ treePathSites70 k .c2 q ∨ site ∈ treePathSites70 k .folded (q/4)) ∨
      site ∈ [(k,.precommit),(k,.poolBinding)] := by
  have forest (q : Nat) (qm : q ∈ pub.queries) :
      site ∈ ([(k,.leaf 0 q),(k,.leaf 1 q),(k,.leaf 2 (q/4))] ++
        (List.range 18).flatMap (fun l =>
          [(k,treeSite33 0 (PModel.offset 18 (l+1)+q/2^(l+1))),
           (k,treeSite33 1 (PModel.offset 18 (l+1)+q/2^(l+1))),
           (k,treeSite33 2 (PModel.offset 18 (l+1)+(q/4)/2^(l+1)))])) ↔
      site ∈ treePathSites70 k .c1 q ∨ site ∈ treePathSites70 k .c2 q ∨ site ∈ treePathSites70 k .folded (q/4) := by
    have qb := queries_added q qm
    have fb : q/4 < 2^18 := by omega
    have leaf1 : treeSite33 0 q = .leaf 0 q := if_pos qb
    have leaf2 : treeSite33 1 q = .leaf 1 q := if_pos qb
    have leaf3 : treeSite33 2 (q/4) = .leaf 2 (q/4) := if_pos fb
    simp only [treePathSites70,treeNumber36s,leaf1,leaf2,leaf3,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,List.mem_flatMap,List.mem_map,and_or_left,exists_or]
    aesop
  simp only [List.mem_append,List.mem_flatMap] at forest
  simp only [publishingReplaySites70,List.mem_append,List.mem_flatMap]
  constructor
  · rintro ((transcript | ⟨q,qm,path⟩) | heads)
    · exact Or.inl transcript
    · exact Or.inr (Or.inl ⟨q,qm,(forest q qm).mp path⟩)
    · exact Or.inr (Or.inr heads)
  · rintro (transcript | ⟨q,qm,path⟩ | heads)
    · exact Or.inl (Or.inl transcript)
    · exact Or.inl (Or.inr ⟨q,qm,(forest q qm).mpr path⟩)
    · exact Or.inr heads

/-- Complete one-run native replay census. No census, replay-exposure,
stability or other construction premise remains. -/
theorem native_publishing_replay_site_census70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishingReplaySiteCensus70 s0 store publish0 := by
  intro x u good k pub hp e he ns
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub hp
  have qb (q : Nat) (qm : q ∈ pub.queries) : q < 2^18 := by
    rw [pub_queries47 H s k.val target pub stage] at qm
    exact (queries_bound49 H s k.val target pub stage q qm).1
  have transcript := native_transcript_site_census70 s0 store publish0 guard_added c2width_added x u good k pub hp e he ns
  have forest := native_forest_site_census70 s0 store publish0 guard_added c2width_added x u good k pub hp e he ns
  have heads := native_head_site_census70 s0 store publish0 guard_added c2width_added x u good k pub hp e he ns
  rw [publishing_sites_split70 k.val pub qb]
  constructor
  · rintro ⟨a,am,aa⟩
    simp only [replayLogX,List.mem_append] at am
    rcases am with ((am | am) | am) | am
    · exact Or.inl (transcript.mp ⟨a,am,aa⟩)
    · exact Or.inr (Or.inl (forest.mp ⟨a,leafReadsX_sub_forest _ _ _ _ a am,aa⟩))
    · exact Or.inr (Or.inl (forest.mp ⟨a,am,aa⟩))
    · exact Or.inr (Or.inr (heads.mp ⟨a,am,aa⟩))
  · rintro (tm | fm | hm)
    · obtain ⟨a,am,aa⟩ := transcript.mpr tm
      exact ⟨a,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ am)),aa⟩
    · obtain ⟨a,am,aa⟩ := forest.mpr fm
      exact ⟨a,List.mem_append_left _ (List.mem_append_right _ am),aa⟩
    · obtain ⟨a,am,aa⟩ := heads.mpr hm
      exact ⟨a,List.mem_append_right _ am,aa⟩

#print axioms publishing_sites_split70
#print axioms native_publishing_replay_site_census70
end PTOP.AspisPrivacyCertificate62
