import AspisPrivacyCertificate63_68ak
import AspisPrivacyCertificate63_68al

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

def switchedPoint68 (changed : Bool) : J57 → State
  | .inl i => switchedTape68 i
  | .inr c => publicationCoins68 changed c

def switchedHash68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (changed : Bool) : Hash :=
  sourceHash35 (withCoins50 s0 (publicationCoins68 changed)) store (cut38 store)
    switchedTape68 (fun _ => zero)

theorem switchedPoint_good68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (changed : Bool) :
    Good65 s0 store publish0 Dc67 x (switchedPoint68 changed) := by
  refine ⟨?_,publicationCoins_distinct68 changed⟩
  change ¬PTOP.ComposeCollision30P.AnswerCollision30 _ _ _ _ _
  exact injective_no_collision34 _ _ _ _ _ switchedTape_injective68

theorem switchedPoint_outside68 (j : J57) (different_added : j ≠ .inr (0,.root 0)) :
    switchedPoint68 false j = switchedPoint68 true j := by
  cases j with
  | inl i => rfl
  | inr cn =>
    have pair_added : cn ≠ (0,CoinField50.root 0) := fun h => different_added (congrArg Sum.inr h)
    simp [switchedPoint68,publicationCoins68,Function.update_of_ne pair_added]

theorem switchedHash_safe68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (changed : Bool) (a : Bytes) :
    SafeBlock67 (switchedHash68 s0 store changed a) := by
  unfold switchedHash68 sourceHash35
  exact firstTouchHash_pred67 _ _ _ _ _ _ _ SafeBlock67
    switchedTape_safe68 (fun _ => safe_zero67) safe_zero67 _

theorem switched_prelude68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let coins := publicationCoins68 changed
    let s := withCoins50 t coins
    let H := switchedHash68 t [] changed
    ∃ ready, (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
      H (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted ready := by
  let t := publicationFixture68 s0 enabled
  let coins := publicationCoins68 changed
  let s := withCoins50 t coins
  let H := switchedHash68 t [] changed
  have secrets_added : getSecrets (s.data 0).coins (s.data 0).available =
      .ok ⟨indexState66 1,(if changed then word36s 9 else word36s 3),word36s 4⟩ :=
    publication_entropy68 (s0.data 0).available available_added changed
  let c : Context := ⟨answer H (.statement s.publicInput.pubBytes),
    answer H (.precommit s.publicInput.pubBytes s.variant
      (answer H (.statement s.publicInput.pubBytes)) (indexState66 1)),indexState66 1⟩
  have material_added := material_success67 H (eraseEncoder (s.data 0).encoder)
    (s.data 0).witness c ⟨indexState66 1,(if changed then word36s 9 else word36s 3),word36s 4⟩
    [(answer H (.statement s.publicInput.pubBytes),indexState66 1)] (switchedHash_safe68 t [] changed)
  change ∃ ready, (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    H (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted ready
  simpa only [prelude,secrets_added,reserve,List.not_mem_nil,false_and,exists_false,
    not_false_eq_true,ite_false,List.nil_append,c] using material_added

/-- Exact OPEN native obligation, not a theorem or adopted row. Input
validity and availability are to be supplied at the fixture application. -/
def PublicationSanityRemaining68 {C D : Type} (s0 : CallInputs21 C D) : Prop :=
  ∀ changed, ∃ pub,
    (eval (switchedHash68 (publicationFixture68 s0 true) [] changed)
      (honestCallGuarded21 (withCoins50 (publicationFixture68 s0 true)
        (publicationCoins68 changed)) [])).2.outcome = .published 0 pub

#print axioms switchedPoint_good68
#print axioms switchedPoint_outside68
#print axioms switchedHash_safe68
#print axioms switched_prelude68
#check PublicationSanityRemaining68
end PTOP.AspisPrivacyCertificate62
