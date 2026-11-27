import AspisPrivacyCertificate63_64s1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The rejected prelude reaches no suffix oracle ask. All local inputs are
named ADDED; the prefix is reconstructed at its actual received-list site. -/
theorem afterPrelude_reservation64 {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (pad : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (rs : List (Bytes × State)) (p : Prelude.Result) (sec : Secrets)
    (entropy_added : getSecrets d.coins d.available = .ok sec)
    (reserved_added : ∃ old ∈ d.store, old.2 = sec.nonce)
    (rejected_added : p.outcome = .Rejected .reservation) :
    ∃ o, afterPrelude33 a d x h helper pad enc mask a4 a5 (rs,p) = .done o := by
  have pm : ∀ qs, prefixMaterial4 d x qs helper pad enc mask = none := by
    intro qs
    simp only [prefixMaterial4,
      prelude_eval_reservation64 _ _ _ _ _ _ sec _ entropy_added reserved_added]
  simp only [afterPrelude33,afterPrelude314m,rejected_added,record33,mark33,
    AspisV8R19.OracleProgramOps.bind,afterPrefix4,pm,afterPrefix6,openingMaterial6]
  exact ⟨_,rfl⟩

#print axioms afterPrelude_reservation64
end PTOP.AspisPrivacyCertificate62
