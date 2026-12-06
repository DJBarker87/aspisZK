import AspisPrivacyCertificate63_66d

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def retryFrame66 (x : AspisRR.Public) (v : Fin 256) : Fin 6 → ExtraFrame
  | 0 => .statement x.pubBytes
  | 1 => .precommit x.pubBytes v (word36s 7) (word36s 1)
  | 2 => .maskSeed (indexState66 1) (word36s 7) (word36s 1) (word36s 3)
  | 3 => .expand false (indexState66 2) 0
  | 4 => .expand false (indexState66 2) 1
  | 5 => .precommit x.pubBytes v (word36s 7) (word36s 2)

theorem retryFrame_shape66 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (i : Fin 6) :
    Shape35 x.pubBytes.length (extraKind35 (retryFrame66 x v i)) (retryFrame66 x v i).address := by
  apply extra_shape35 x guard_added
  fin_cases i <;> trivial

theorem retryFrame_injective66 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) :
    Function.Injective (fun i : Fin 6 => (retryFrame66 x v i).address) := by
  intro i j same_added
  have kinds : extraKind35 (retryFrame66 x v i) = extraKind35 (retryFrame66 x v j) := by
    by_contra different_added
    exact different_kinds35 _ (public_guard35 x guard_added).1 _ _ _ _
      (retryFrame_shape66 x v guard_added i) (retryFrame_shape66 x v guard_added j)
      different_added same_added
  fin_cases i <;> fin_cases j <;> simp only [retryFrame66,extraKind35] at same_added kinds
  all_goals first
    | rfl
    | contradiction
    | exact (collision_nonces_ne64 ((precommit_inputs35 _ _ _ _ _ _ _).mp same_added).2.2).elim
    | exact (collision_nonces_ne64 ((precommit_inputs35 _ _ _ _ _ _ _).mp same_added.symm).2.2).elim
    | have index := (expand_inputs35 false (indexState66 2) (indexState66 2) 0 1 (by decide) (by decide) same_added).2
      omega
    | have index := (expand_inputs35 false (indexState66 2) (indexState66 2) 0 1 (by decide) (by decide) same_added.symm).2
      omega

def retryValue66 : Fin 6 → State
  | 0 => word36s 7
  | 1 => indexState66 1
  | 2 => indexState66 2
  | 3 => rejectBlock64
  | 4 => secondReject66
  | 5 => indexState66 6

def retryHash66 (x : AspisRR.Public) (v : Fin 256) : Hash := fun a =>
  if h : ∃ i, (retryFrame66 x v i).address = a then retryValue66 h.choose else zero

theorem retryHash_values66 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (i : Fin 6) :
    retryHash66 x v (retryFrame66 x v i).address = retryValue66 i := by
  have witness : ∃ j, (retryFrame66 x v j).address = (retryFrame66 x v i).address := ⟨i,rfl⟩
  unfold retryHash66
  rw [dif_pos witness]
  exact congrArg retryValue66 (retryFrame_injective66 x v guard_added witness.choose_spec)

#print axioms retryFrame_shape66
#print axioms retryFrame_injective66
#print axioms retryHash_values66
end PTOP.AspisPrivacyCertificate62
