import AspisPrivacyCertificate63_67b

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP PTOP.ComposeSeparation34P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The named distinct event binds only the eight nonce coordinates. -/
def Dc67 : PC50 → Prop := NonceDistinct65

def distinctCoins67 : PC50 := fun cn => match cn.2 with
  | .nonce => indexState66 (cn.1.val + 1)
  | .root _ => word36s 3
  | .saltSeed _ => word36s 4

theorem distinctCoins_Dc67 : Dc67 distinctCoins67 := by
  intro i j different_added equal_added
  apply different_added
  have encoded : indexState66 (i.val + 1) = indexState66 (j.val + 1) := equal_added
  have eq := indexState_injective66 (a₁ := ⟨i.val + 1,by omega⟩)
    (a₂ := ⟨j.val + 1,by omega⟩) encoded
  apply Fin.ext
  have values := congrArg Fin.val eq
  change i.val + 1 = j.val + 1 at values
  omega

/-- Candidate pair for the cached-binding test. Only the original binding
answer at physical position 2676 varies; no wallet key changes. -/
def bindingTestTape67 (changed : Bool) : Fin 28427056 → State :=
  if changed then Function.update (fun i => indexState66 i.val) 2676 (word36s 9)
  else fun i => indexState66 i.val

def bindingTestPoint67 (changed : Bool) : J57 → State
  | .inl i => bindingTestTape67 changed i
  | .inr cn => distinctCoins67 cn

theorem indexState_avoids_nine67 (i : Fin 28427056) :
    indexState66 i.val ≠ word36s 9 := by
  intro equal_added
  have last := congrArg Fin.val (congrFun equal_added 31)
  norm_num [indexState66,word36s] at last

theorem bindingTestTape_injective67 (changed : Bool) :
    Function.Injective (bindingTestTape67 changed) := by
  cases changed
  · exact indexState_injective66
  · intro i j equal_added
    by_cases hi : i = 2676
    · subst i
      by_cases hj : j = 2676
      · exact hj.symm
      · have e : word36s 9 = indexState66 j.val := by
          simpa [bindingTestTape67,
            Function.update_of_ne hj] using equal_added
        exact False.elim (indexState_avoids_nine67 j e.symm)
    · by_cases hj : j = 2676
      · subst j
        have e : indexState66 i.val = word36s 9 := by
          simpa [bindingTestTape67,
            Function.update_of_ne hi] using equal_added
        exact False.elim (indexState_avoids_nine67 i e)
      · apply indexState_injective66
        simpa [bindingTestTape67,Function.update_of_ne hi,
          Function.update_of_ne hj] using equal_added

/-- Both test points belong to the exact distinct good set for every input,
store, publisher and shared table. This does not assert their call shapes. -/
theorem bindingTestPoint_good67 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (changed : Bool) :
    Good65 s0 store publish0 Dc67 x (bindingTestPoint67 changed) := by
  refine ⟨?_,distinctCoins_Dc67⟩
  change ¬PTOP.ComposeCollision30P.AnswerCollision30 _ _ _ _ _
  exact injective_no_collision34 _ _ _ _ _ (bindingTestTape_injective67 changed)

theorem bindingTestPoint_outside67 (j : J57)
    (different_added : j ≠ .inl 2676) :
    bindingTestPoint67 false j = bindingTestPoint67 true j := by
  cases j with
  | inl i =>
    have hi : i ≠ 2676 := fun equal_added => different_added (congrArg Sum.inl equal_added)
    simp [bindingTestPoint67,bindingTestTape67,Function.update_of_ne hi]
  | inr cn => rfl

#print axioms distinctCoins_Dc67
#print axioms indexState_avoids_nine67
#print axioms bindingTestTape_injective67
#print axioms bindingTestPoint_good67
#print axioms bindingTestPoint_outside67
end PTOP.AspisPrivacyCertificate62
