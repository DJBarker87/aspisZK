import AspisPrivacyCertificate63_64w13
import AspisPrivacyCertificate63_64x3
import AspisPrivacyCertificate63_64u2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP PTOP.AspisPrivacyCertificate56gP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- No coin coordinate, discarded position or later position accidentally
matches the hidden expansion seed on this concrete tape. -/
theorem collisionTape_seed_iff64 (j : J57) :
    collisionTape64 j = word36s 5 ↔ j = .inl 2 ∨ j = .inl 7 := by
  constructor
  · intro value_added
    have byte := congrFun value_added 0
    cases j with
    | inl t =>
      by_cases selected : t.val = 2 ∨ t.val = 7
      · rcases selected with two | seven
        · left; exact congrArg Sum.inl (Fin.ext two)
        · right; exact congrArg Sum.inl (Fin.ext seven)
      · simp only [collisionTape64,if_neg selected] at byte
        split_ifs at byte <;> norm_num [firstAcceptBlock64,rejectBlock64,word36s] at byte
    | inr cn =>
      obtain ⟨a,field⟩ := cn
      cases field <;> simp only [collisionTape64,collisionCoins64] at byte
      all_goals try split_ifs at byte
      all_goals norm_num [word36s,zero] at byte
  · rintro (rfl | rfl) <;> rfl

#print axioms collisionTape_seed_iff64
end PTOP.AspisPrivacyCertificate62
