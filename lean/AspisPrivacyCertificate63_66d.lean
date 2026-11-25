import AspisPrivacyCertificate63_66c

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeSeparation36sP PTOP.ComposeSeparation34P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def retryBaseCoins66 : PC50 := fun cn => match cn.2 with
  | .nonce => if cn.1.val < 2 then word36s 1 else zero
  | .root _ => word36s 3
  | .saltSeed _ => word36s 4

def retryBase66 : J57 → State
  | .inl i => retryTape66 i
  | .inr cn => retryBaseCoins66 cn

def retryPoint66 (changed : Bool) : J57 → State :=
  if changed then Function.update retryBase66 (.inr (1,.nonce)) (word36s 2) else retryBase66

theorem retryPoint_outside66 (j : J57) (different_added : j ≠ .inr (1,.nonce)) :
    retryPoint66 false j = retryPoint66 true j := by
  simp only [retryPoint66,Bool.false_eq_true,ite_false,ite_true,
    Function.update_of_ne different_added]

theorem retryPoint_unique_nonce66 (j : J57)
    (value_added : retryPoint66 true j = word36s 2) : j = .inr (1,.nonce) := by
  by_contra different_added
  have old : retryBase66 j = word36s 2 := by
    simpa only [retryPoint66,ite_true,Function.update_of_ne different_added] using value_added
  cases j with
  | inl i => exact retryTape_avoids_nonce66 i old
  | inr cn =>
    rcases cn with ⟨k,field⟩
    have byte := congrArg Fin.val (congrFun old 0)
    cases field <;> simp only [retryBase66,retryBaseCoins66] at byte
    all_goals try split_ifs at byte
    all_goals norm_num [word36s,zero] at byte

/-- The witness endpoints are in the actual, unconditioned good set for
EVERY input and publisher. Injectivity excludes the exact charged event. -/
theorem retryPoint_good66 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (changed : Bool) :
    Good65 s0 store publish0 (fun _ => True) x (retryPoint66 changed) := by
  refine ⟨?_,True.intro⟩
  change ¬PTOP.ComposeCollision30P.AnswerCollision30 _ _ _ _ _
  apply injective_no_collision34
  have tape : (fun t => retryPoint66 changed (.inl t)) = retryTape66 := by
    funext t
    cases changed <;> simp [retryPoint66,retryBase66]
  rw [tape]
  exact retryTape_injective66

theorem retryPoint_entropy66 (available : Fin 16 → Bool)
    (available_added : available 0 = true) (changed : Bool) (k : Fin 8)
    (attempt_added : k.val < 2) :
    getSecrets (coinsOf50 (jointCoins62 (retryPoint66 changed)) k) available =
      .ok ⟨if changed && decide (k = 1) then word36s 2 else word36s 1,
        word36s 3,word36s 4⟩ := by
  have nz1 : nonzero (word36s 1) := ⟨0,by decide⟩
  have nz2 : nonzero (word36s 2) := ⟨0,by decide⟩
  have nz3 : nonzero (word36s 3) := ⟨0,by decide⟩
  have nz4 : nonzero (word36s 4) := ⟨0,by decide⟩
  have cases_k : k = 0 ∨ k = 1 := by
    have range := k.isLt
    have split_added : k.val = 0 ∨ k.val = 1 := by omega
    rcases split_added with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases cases_k with rfl | rfl
  all_goals cases changed
  all_goals
    simp only [coinsOf50,jointCoins62,retryPoint66,retryBase66,retryBaseCoins66,
      Bool.false_eq_true,ite_false,ite_true,Function.update,Fin.val_mk]
    simp only [getSecrets,nz1,nz2,ite_true]
    rw [List.finRange_succ]
    norm_num [entropy,available_added,nz1,nz2,nz3,nz4]

#print axioms retryPoint_outside66
#print axioms retryPoint_unique_nonce66
#print axioms retryPoint_good66
#print axioms retryPoint_entropy66
end PTOP.AspisPrivacyCertificate62
