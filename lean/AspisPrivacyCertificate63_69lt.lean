import AspisPrivacyCertificate63_69jx
import AspisPrivacyCertificate63_69iv
import AspisPrivacyCertificate63_69jq
import AspisPrivacyCertificate63_69kn
import AspisPrivacyCertificate63_69kg
import AspisPrivacyCertificate63_69kw
import AspisPrivacyCertificate63_69jl
import AspisPrivacyCertificate63_69lf
import AspisPrivacyCertificate63_69lq
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Exhaustive ORIGINAL native coin-free consumer families. -/
def NativeConsumerFamily69 (block : Block33) (ordinal : Nat) : Prop :=
  PreludeBlock50 block ∨ block = .arithmetic ∨
    ForestLabel69 (site33 block ordinal) ∨ site33 block ordinal = .semanticStart ∨
    PrefixSemanticLabel69 (site33 block ordinal) ∨ site33 block ordinal = .openingStart ∨
    OpeningRowLabel69 (site33 block ordinal) ∨ QueryLabel69 (site33 block ordinal) ∨
    RhoLabel69 (site33 block ordinal)

/-- Pure symbolic tree-site recognition; concrete offsets stay opaque at use sites. -/
theorem tree_site_label69 (tree ordinal : Nat) : ForestLabel69 (treeSite33 tree ordinal) := by
  unfold treeSite33
  split_ifs <;> trivial

attribute [local irreducible] treeSite33 ForestLabel69

/-- A pure native-ordinal partition. The only excluded parser branch is the ORIGINAL coin source. -/
theorem native_consumer_family69 (block : Block33) (ordinal : Nat)
    (ordinal_added : ValidOrdinal68 block ordinal)
    (free_added : siteCoin69 (site33 block ordinal) = none) : NativeConsumerFamily69 block ordinal := by
  cases block with
  | statement => exact Or.inl (by simp [PreludeBlock50])
  | precommit => exact Or.inl (by simp [PreludeBlock50])
  | maskSeed => exact Or.inl (by simp [PreludeBlock50])
  | maskStream => exact Or.inl (by simp [PreludeBlock50])
  | sourceBinding => exact Or.inl (by simp [PreludeBlock50])
  | dSeed => exact Or.inl (by simp [PreludeBlock50])
  | dStream => exact Or.inl (by simp [PreludeBlock50])
  | c1Salts => exact Or.inl (by simp [PreludeBlock50])
  | c2Salts => exact Or.inl (by simp [PreludeBlock50])
  | arithmetic => exact Or.inr (Or.inl rfl)
  | prefixTranscript =>
    apply Or.inr; apply Or.inr
    change ForestLabel69 (prefixSite33 ordinal) ∨ prefixSite33 ordinal = .semanticStart ∨
      PrefixSemanticLabel69 (prefixSite33 ordinal) ∨ prefixSite33 ordinal = .openingStart ∨
      OpeningRowLabel69 (prefixSite33 ordinal) ∨ QueryLabel69 (prefixSite33 ordinal) ∨ RhoLabel69 (prefixSite33 ordinal)
    unfold prefixSite33
    split_ifs with a b c d
    · apply Or.inl
      exact tree_site_label69 0 ordinal
    · exact Or.inr (Or.inl rfl)
    · apply Or.inr; apply Or.inr; apply Or.inl
      change (ordinal-2*2^18)/3 < 15
      omega
    · apply Or.inl
      exact tree_site_label69 1 (ordinal-(2*2^18+6))
    · apply Or.inr; apply Or.inr; apply Or.inl
      change 2+(ordinal-(4*2^18+5))/3 < 15
      change ordinal < 4*2^18+44 at ordinal_added
      omega
  | opening =>
    apply Or.inr; apply Or.inr
    change ForestLabel69 (openingSite33 ordinal) ∨ openingSite33 ordinal = .semanticStart ∨
      PrefixSemanticLabel69 (openingSite33 ordinal) ∨ openingSite33 ordinal = .openingStart ∨
      OpeningRowLabel69 (openingSite33 ordinal) ∨ QueryLabel69 (openingSite33 ordinal) ∨ RhoLabel69 (openingSite33 ordinal)
    change siteCoin69 (openingSite33 ordinal) = none at free_added
    unfold openingSite33 at free_added ⊢
    split_ifs with a b c d e f g
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      change 27 ≤ 27+(ordinal-1)/3 ∧ 27+(ordinal-1)/3 < 31
      omega
    · simp only [if_neg a,if_neg b,if_pos c,saltSite33] at free_added
      split_ifs at free_added <;> cases free_added
    · apply Or.inl
      exact tree_site_label69 2 (ordinal-(10+2*2^18))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
#print axioms tree_site_label69
#print axioms native_consumer_family69
end PTOP.AspisPrivacyCertificate62
