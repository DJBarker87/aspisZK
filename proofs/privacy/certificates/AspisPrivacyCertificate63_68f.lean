import AspisPrivacyCertificate63_68e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeSeparation34P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Distinct version of the twentieth-pass shape: change only attempt one's
nonce from indexState66 2 to word36s 9. Both endpoints have eight distinct
nonces; the physical tape stays the recorded injective rejection tape. -/
def sanityCoins68 (changed : Bool) : PC50 :=
  if changed then Function.update distinctCoins67 (1,.nonce) (word36s 9) else distinctCoins67

def sanityPoint68 (changed : Bool) : J57 → State
  | .inl i => retryTape66 i
  | .inr cn => sanityCoins68 changed cn

theorem sanityCoins_distinct68 (changed : Bool) : Dc67 (sanityCoins68 changed) := by
  cases changed
  · exact distinctCoins_Dc67
  · intro i j different_added equal_added
    by_cases hi_added : i = 1
    · subst i
      have hj_added : j ≠ 1 := Ne.symm different_added
      have pair_added : (j,CoinField50.nonce) ≠ (1,.nonce) := fun h => hj_added (congrArg Prod.fst h)
      have bad_added : word36s 9 = indexState66 (j.val+1) := by
        simpa [sanityCoins68,Function.update_of_ne pair_added,distinctCoins67] using equal_added
      exact indexState_avoids_nine67 ⟨j.val+1,by have := j.isLt; omega⟩ bad_added.symm
    · have pi_added : (i,CoinField50.nonce) ≠ (1,.nonce) := fun h => hi_added (congrArg Prod.fst h)
      by_cases hj_added : j = 1
      · subst j
        have bad_added : indexState66 (i.val+1) = word36s 9 := by
          simpa [sanityCoins68,Function.update_of_ne pi_added,distinctCoins67] using equal_added
        exact indexState_avoids_nine67 ⟨i.val+1,by have := i.isLt; omega⟩ bad_added
      · have pj_added : (j,CoinField50.nonce) ≠ (1,.nonce) := fun h => hj_added (congrArg Prod.fst h)
        apply distinctCoins_Dc67 i j different_added
        simpa [sanityCoins68,Function.update_of_ne pi_added,Function.update_of_ne pj_added] using equal_added

theorem sanityPoint_good68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (changed : Bool) :
    Good65 s0 store publish0 Dc67 x (sanityPoint68 changed) := by
  refine ⟨?_,sanityCoins_distinct68 changed⟩
  change ¬PTOP.ComposeCollision30P.AnswerCollision30 _ _ _ _ _
  exact injective_no_collision34 _ _ _ _ _ retryTape_injective66

theorem sanityPoint_outside68 (j : J57) (different_added : j ≠ .inr (1,.nonce)) :
    sanityPoint68 false j = sanityPoint68 true j := by
  cases j with
  | inl i => rfl
  | inr cn =>
    have pair_added : cn ≠ (1,.nonce) := fun h => different_added (congrArg Sum.inr h)
    simp [sanityPoint68,sanityCoins68,Function.update_of_ne pair_added]

/-- Native frame table for a failed first mask and a fresh second precommit.
The two second-attempt nonce choices are both distinct from the first nonce. -/
def sanityFrame68 (x : AspisRR.Public) (v : Fin 256) : Fin 7 → ExtraFrame
  | 0 => .statement x.pubBytes
  | 1 => .precommit x.pubBytes v (word36s 7) (indexState66 1)
  | 2 => .maskSeed (indexState66 1) (word36s 7) (indexState66 1) (word36s 3)
  | 3 => .expand false (indexState66 2) 0
  | 4 => .expand false (indexState66 2) 1
  | 5 => .precommit x.pubBytes v (word36s 7) (indexState66 2)
  | 6 => .precommit x.pubBytes v (word36s 7) (word36s 9)

theorem sanityFrame_shape68 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (i : Fin 7) :
    Shape35 x.pubBytes.length (extraKind35 (sanityFrame68 x v i)) (sanityFrame68 x v i).address := by
  apply extra_shape35 x guard_added
  fin_cases i <;> trivial

theorem sanityFrame_injective68 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) :
    Function.Injective (fun i : Fin 7 => (sanityFrame68 x v i).address) := by
  intro i j same_added
  have kinds_added : extraKind35 (sanityFrame68 x v i) = extraKind35 (sanityFrame68 x v j) := by
    by_contra different_added
    exact different_kinds35 _ (public_guard35 x guard_added).1 _ _ _ _
      (sanityFrame_shape68 x v guard_added i) (sanityFrame_shape68 x v guard_added j)
      different_added same_added
  fin_cases i <;> fin_cases j <;> simp only [sanityFrame68,extraKind35] at same_added kinds_added
  all_goals first
    | rfl
    | contradiction
    | have nonce_added := ((precommit_inputs35 _ _ _ _ _ _ _).mp same_added).2.2
      have byte_added := congrArg Fin.val (congrFun nonce_added 0)
      norm_num [indexState66,word36s] at byte_added
    | have index_added := (expand_inputs35 false (indexState66 2) (indexState66 2) 0 1 (by decide) (by decide) same_added).2
      omega
    | have index_added := (expand_inputs35 false (indexState66 2) (indexState66 2) 0 1 (by decide) (by decide) same_added.symm).2
      omega

def sanityValue68 : Fin 7 → State
  | 0 => word36s 7
  | 1 => indexState66 1
  | 2 => indexState66 2
  | 3 => rejectBlock64
  | 4 => secondReject66
  | _ => indexState66 6

def sanityHash68 (x : AspisRR.Public) (v : Fin 256) : Hash := fun a =>
  if h : ∃ i, (sanityFrame68 x v i).address = a then sanityValue68 h.choose else zero

theorem sanityHash_values68 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (i : Fin 7) :
    sanityHash68 x v (sanityFrame68 x v i).address = sanityValue68 i := by
  have witness_added : ∃ j, (sanityFrame68 x v j).address = (sanityFrame68 x v i).address := ⟨i,rfl⟩
  unfold sanityHash68
  rw [dif_pos witness_added]
  exact congrArg sanityValue68 (sanityFrame_injective68 x v guard_added witness_added.choose_spec)

#print axioms sanityCoins_distinct68
#print axioms sanityPoint_good68
#print axioms sanityPoint_outside68
#print axioms sanityFrame_shape68
#print axioms sanityFrame_injective68
#print axioms sanityHash_values68
end PTOP.AspisPrivacyCertificate62
