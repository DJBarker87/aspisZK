import ComposeCheckZeroConsume

/-! Self-check bound, step 2a. A material returned by prefixMaterial4 comes
from a successful semantic run, so the helper call at its own (lambda, chi)
returned `.ok`. No arithmetic claim is made here. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem semanticFrom3_success_helper (x : AspisRR.Public) (H : Hash) (a : Nat) (c : Coins)
    (store : Store) (r : Ready) (s : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (sem : Semantic.Success)
    (h : (semanticFrom3 x H a c store r s prior helper pad enc mask).outcome = .success sem) :
    ∃ raw, helper sem.lambda sem.chi = .ok raw := by
  unfold semanticFrom3 at h
  dsimp only at h
  split at h
  · cases h
  · rename_i raw he
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨raw, he⟩

theorem prefixMaterial4_helper_ok (d : AttemptData) (x : AspisRR.Public)
    (rs : List (Bytes × State)) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (mat : Material4)
    (h : prefixMaterial4 d x rs helper padding enc mask = some mat) :
    ∃ raw, helper mat.semantic.lambda mat.semantic.chi = .ok raw := by
  unfold prefixMaterial4 at h
  dsimp only at h
  split at h
  · cases h
  · rename_i r hr
    simp only [semanticCode_eval] at h
    split at h
    · cases h
    · rename_i sem hs
      cases h
      exact semanticFrom3_success_helper _ _ _ _ _ _ _ _ _ _ _ _ _ hs

#print axioms semanticFrom3_success_helper
#print axioms prefixMaterial4_helper_ok
end PTOP.ComposeCheckZero
end
