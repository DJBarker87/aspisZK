import AspisPrivacyCertificate63_70jl
import AspisPrivacyCertificate63_70jj
import AspisPrivacyCertificate63_70js
import AspisPrivacyCertificate63_70jo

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

/-- Exactly the source-site range of the original 115 transcript entries. -/
def ChainSite70 : Site33 → Prop
  | .semanticStart | .openingStart | .queryAbsorb => True
  | .semantic row phase => row < 27 ∧ phase < 3
  | .opening row phase => (27 ≤ row ∧ row ≤ 30 ∨ row = 32) ∧ phase < 3
  | .queryPair index phase => index < 8 ∧ phase < 2
  | _ => False

/-- Invert the small static source-site map; no native recurrence or oracle
is evaluated. This single map includes all source consumer kinds. -/
theorem chain_site_witness70 (site : Site33) (member_added : ChainSite70 site) :
    ∃ t : Fin 115, site33 (transcriptCoordinateX t.val).1 (transcriptCoordinateX t.val).2 = site := by
  cases site <;> simp only [ChainSite70] at member_added
  all_goals try contradiction
  case semanticStart => exact ⟨⟨0,by omega⟩,by norm_num [transcriptCoordinateX,site33,prefixSite33,A40,B40]⟩
  case openingStart => exact ⟨⟨82,by omega⟩,by norm_num [transcriptCoordinateX,site33,openingSite33,B40]⟩
  case queryAbsorb => exact ⟨⟨95,by omega⟩,by norm_num [transcriptCoordinateX,site33,openingSite33,B40]⟩
  case semantic row phase =>
    obtain ⟨row_bound,phase_bound⟩ := member_added
    refine ⟨⟨1+3*row+phase,by omega⟩,?_⟩
    interval_cases row <;> interval_cases phase <;>
      norm_num [transcriptCoordinateX,site33,posPrefix40,prefixSite33,A40,B40]
  case opening row phase =>
    have phase_bound := member_added.2
    rcases member_added.1 with ⟨lo,hi⟩ | last
    · refine ⟨⟨83+3*(row-27)+phase,by omega⟩,?_⟩
      interval_cases row <;> interval_cases phase <;>
        norm_num [transcriptCoordinateX,site33,openingSite33,B40]
    · subst row
      refine ⟨⟨112+phase,by omega⟩,?_⟩
      interval_cases phase <;> norm_num [transcriptCoordinateX,site33,openingSite33,B40]
  case queryPair index phase =>
    obtain ⟨index_bound,phase_bound⟩ := member_added
    refine ⟨⟨96+2*index+phase,by omega⟩,?_⟩
    interval_cases index <;> interval_cases phase <;> norm_num [transcriptCoordinateX,site33,openingSite33,B40]

/-- Every actual read at any original publishing transcript source site
is carried. The source-site range is supplied by the previous pure map. -/
theorem native_published_transcript_site_public70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (k : Fin 8) (pub : Publication)
    (hp : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (e : (Occurrence33 × Bytes) × State) (read_added : e ∈ nativeHistory68 s0 store x u)
    (attempt_added : (callSite36s e.1.1).1 = k.val)
    (site_added : ChainSite70 (callSite36s e.1.1).2) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 := by
  obtain ⟨t,site⟩ := chain_site_witness70 _ site_added
  exact native_published_chain_site_public70 s0 store publish0 x u guard_added c2width_added k pub hp t e read_added
    (Prod.ext attempt_added site.symm)

#print axioms chain_site_witness70
#print axioms native_published_transcript_site_public70
end PTOP.AspisPrivacyCertificate62
