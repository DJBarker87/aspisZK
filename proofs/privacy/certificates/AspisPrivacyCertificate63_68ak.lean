import AspisPrivacyCertificate63_68aj

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeSeparation34P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Change an actually used private root coordinate; the eight nonces and
all other joint coordinates stay fixed at the recorded distinct point. -/
def publicationCoins68 (changed : Bool) : PC50 :=
  if changed then Function.update distinctCoins67 (0,.root 0) (word36s 9) else distinctCoins67

def publicationPoint68 (changed : Bool) : J57 → State
  | .inl i => indexState66 i.val
  | .inr c => publicationCoins68 changed c

theorem publicationCoins_nonce68 (changed : Bool) (i : Fin 8) :
    publicationCoins68 changed (i,.nonce) = distinctCoins67 (i,.nonce) := by
  cases changed <;> simp [publicationCoins68,Function.update_apply]

theorem publicationCoins_distinct68 (changed : Bool) : Dc67 (publicationCoins68 changed) := by
  intro i j different_added same_added
  exact distinctCoins_Dc67 i j different_added
    (by simpa only [publicationCoins_nonce68] using same_added)

theorem publicationPoint_good68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (changed : Bool) :
    Good65 s0 store publish0 Dc67 x (publicationPoint68 changed) := by
  refine ⟨?_,publicationCoins_distinct68 changed⟩
  change ¬PTOP.ComposeCollision30P.AnswerCollision30 _ _ _ _ _
  exact injective_no_collision34 _ _ _ _ _ indexState_injective66

theorem publicationPoint_outside68 (j : J57) (different_added : j ≠ .inr (0,.root 0)) :
    publicationPoint68 false j = publicationPoint68 true j := by
  cases j with
  | inl i => rfl
  | inr cn =>
    have pair_added : cn ≠ (0,CoinField50.root 0) := fun h => different_added (congrArg Sum.inr h)
    simp [publicationPoint68,publicationCoins68,Function.update_of_ne pair_added]

theorem publication_entropy68 (available : Fin 16 → Bool)
    (available_added : available 0 = true) (changed : Bool) :
    getSecrets (coinsOf50 (publicationCoins68 changed) 0) available =
      .ok ⟨indexState66 1,(if changed then word36s 9 else word36s 3),word36s 4⟩ := by
  have nonce_added : nonzero (indexState66 1) := ⟨0,by decide⟩
  have root3_added : nonzero (word36s 3) := ⟨0,by decide⟩
  have root9_added : nonzero (word36s 9) := ⟨0,by decide⟩
  have salt_added : nonzero (word36s 4) := ⟨0,by decide⟩
  simp only [getSecrets,coinsOf50,publicationCoins_nonce68,distinctCoins67,nonce_added,ite_true]
  rw [List.finRange_succ]
  cases changed <;> norm_num [entropy,publicationCoins68,distinctCoins67,available_added,
    Function.update_apply,nonce_added,root3_added,root9_added,salt_added]

/-- The actual first native prelude reaches material success at both root
choices, on the source first-touch hash. Publication remains a later gate. -/
theorem publication_prelude68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let coins := publicationCoins68 changed
    let s := withCoins50 t coins
    let H := plainHash68 t [] coins
    ∃ ready, (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
      H (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted ready := by
  let t := publicationFixture68 s0 enabled
  let coins := publicationCoins68 changed
  let s := withCoins50 t coins
  let H := plainHash68 t [] coins
  have secrets_added : getSecrets (s.data 0).coins (s.data 0).available =
      .ok ⟨indexState66 1,(if changed then word36s 9 else word36s 3),word36s 4⟩ :=
    publication_entropy68 (s0.data 0).available available_added changed
  let c : Context := ⟨answer H (.statement s.publicInput.pubBytes),
    answer H (.precommit s.publicInput.pubBytes s.variant
      (answer H (.statement s.publicInput.pubBytes)) (indexState66 1)),indexState66 1⟩
  have material_added := material_success67 H (eraseEncoder (s.data 0).encoder)
    (s.data 0).witness c ⟨indexState66 1,(if changed then word36s 9 else word36s 3),word36s 4⟩
    [(answer H (.statement s.publicInput.pubBytes),indexState66 1)] (plainHash_safe68 t [] coins)
  change ∃ ready, (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    H (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted ready
  simpa only [prelude,secrets_added,reserve,List.not_mem_nil,false_and,exists_false,
    not_false_eq_true,ite_false,List.nil_append,c] using material_added

#print axioms publicationCoins_nonce68
#print axioms publicationCoins_distinct68
#print axioms publicationPoint_good68
#print axioms publicationPoint_outside68
#print axioms publication_entropy68
#print axioms publication_prelude68
end PTOP.AspisPrivacyCertificate62
