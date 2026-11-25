import AspisPrivacyCertificate63_64w8

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The seven distinct address sites of the original ten-read witness. -/
def collisionFrame64 (x : AspisRR.Public) (v : Fin 256) : Fin 7 → ExtraFrame
  | 0 => .statement x.pubBytes
  | 1 => .precommit x.pubBytes v (word36s 7) (word36s 1)
  | 2 => collisionMaskFrame64 (word36s 1)
  | 3 => .expand false (word36s 5) 0
  | 4 => .expand false (word36s 5) 1
  | 5 => .precommit x.pubBytes v (word36s 7) (word36s 2)
  | 6 => collisionMaskFrame64 (word36s 2)

/-- The seven sites have valid native frame shapes on admitted public input. -/
theorem collisionFrame_shape64 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (i : Fin 7) :
    Shape35 x.pubBytes.length (extraKind35 (collisionFrame64 x v i)) (collisionFrame64 x v i).address := by
  apply extra_shape35 x guard_added
  fin_cases i <;> trivial

/-- Address coincidences in the ten-read witness are exactly the intended
repeated statements and expansion reads, not cross-kind or nonce aliases. -/
theorem collisionFrame_injective64 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) :
    Function.Injective (fun i : Fin 7 => (collisionFrame64 x v i).address) := by
  intro i j same_added
  have kinds : extraKind35 (collisionFrame64 x v i) = extraKind35 (collisionFrame64 x v j) := by
    by_contra different_added
    exact different_kinds35 _ (public_guard35 x guard_added).1 _ _ _ _
      (collisionFrame_shape64 x v guard_added i) (collisionFrame_shape64 x v guard_added j)
      different_added same_added
  fin_cases i <;> fin_cases j <;>
    simp only [collisionFrame64,collisionMaskFrame64,extraKind35] at same_added kinds
  all_goals first
    | rfl
    | contradiction
    | exact (collision_nonces_ne64 ((precommit_inputs35 _ _ _ _ _ _ _).mp same_added).2.2).elim
    | exact (collision_nonces_ne64 ((precommit_inputs35 _ _ _ _ _ _ _).mp same_added.symm).2.2).elim
    | exact (collision_nonces_ne64 (mask_nonce35 _ _ _ _ _ _ _ _ same_added)).elim
    | exact (collision_nonces_ne64 (mask_nonce35 _ _ _ _ _ _ _ _ same_added.symm)).elim
    | have index := (expand_inputs35 false (word36s 5) (word36s 5) 0 1 (by decide) (by decide) same_added).2
      omega
    | have index := (expand_inputs35 false (word36s 5) (word36s 5) 0 1 (by decide) (by decide) same_added.symm).2
      omega

#print axioms collisionFrame_shape64
#print axioms collisionFrame_injective64
end PTOP.AspisPrivacyCertificate62
