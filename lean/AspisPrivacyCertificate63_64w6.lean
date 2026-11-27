import AspisPrivacyCertificate63_64w5

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The first two witness nonces have usable entropy at fill zero. -/
theorem collisionCoins_entropy64 (available : Fin 16 → Bool) (k : Fin 8)
    (attempt_added : k.val = 0 ∨ k.val = 1) (available_added : available 0 = true) :
    getSecrets (coinsOf50 collisionCoins64 k) available =
      .ok ⟨if k.val = 0 then word36s 1 else word36s 2,word36s 3,word36s 4⟩ := by
  have nz1 : nonzero (word36s 1) := ⟨0,by decide⟩
  have nz2 : nonzero (word36s 2) := ⟨0,by decide⟩
  have nz3 : nonzero (word36s 3) := ⟨0,by decide⟩
  have nz4 : nonzero (word36s 4) := ⟨0,by decide⟩
  rcases attempt_added with attempt_added | attempt_added
  all_goals
    simp only [getSecrets,coinsOf50,collisionCoins64,attempt_added,Fin.val_mk,
      Nat.zero_mod,Nat.one_mod,ite_true,ite_false,Nat.zero_ne_one,Nat.one_ne_zero,nz1,nz2,nz3,nz4]
    rw [List.finRange_succ]
    simp only [entropy,available_added,Bool.not_true,Bool.false_eq_true,ite_false,nz3,nz4,and_self,ite_true]

#print axioms collisionCoins_entropy64
end PTOP.AspisPrivacyCertificate62
