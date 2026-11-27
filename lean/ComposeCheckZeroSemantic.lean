import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable

theorem padding_success_length (p : Semantic.Padding) (raw hs : List Semantic.Q)
    (padded : Semantic.applyPadding p raw = .ok hs) : hs.length = 1024 := by
  unfold Semantic.applyPadding at padded
  split at padded
  · cases padded
  · rename_i checks
    have hlen : raw.length = 1024 := by
      by_contra h
      exact checks (Or.inl h)
    have he := (Except.ok.inj padded).symm
    rw [he]
    simp [hlen]

theorem semantic_helperLength_impossible (x : AspisRR.Public) (H : Hash)
    (a : Nat) (coins : Coins) (store : Store) (r : Ready) (s : State)
    (prior : List EEvent) (helper : Semantic.Helper) (p : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (semanticFrom3 x H a coins store r s prior helper (Semantic.applyPadding p) enc mask).outcome ≠
      .stopped .helperLength := by
  unfold semanticFrom3
  dsimp only
  split
  · simp
  · split
    · simp
    · rename_i hs hp
      have hl := padding_success_length p _ hs hp
      simp only [hl, ne_eq, not_true_eq_false, ite_false]
      split <;> simp

#print axioms padding_success_length
#print axioms semantic_helperLength_impossible
end PTOP.ComposeCheckZero
end
