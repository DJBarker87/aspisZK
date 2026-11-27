import AspisPrivacyCertificate63_67e

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeSeparation36sP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Actual source first-touch hash at the explicit distinct test point. -/
def bindingTestHash67 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (changed : Bool) : Hash :=
  let s := withCoins50 s0 distinctCoins67
  sourceHash35 s store (cut38 store) (bindingTestTape67 changed) (fun _ => word36s 7)

theorem bindingTestHash_safe67 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (changed : Bool) (a : Bytes) : SafeBlock67 (bindingTestHash67 s0 store changed a) := by
  unfold bindingTestHash67 sourceHash35
  exact firstTouchHash_pred67 _ _ _ _ _ _ _ SafeBlock67
    (bindingTestTape_safe67 changed) (fun _ => safe_word67 7 (by decide)) safe_zero67 _

theorem distinctCoins_entropy67 (available : Fin 16 → Bool)
    (available_added : available 0 = true) (k : Fin 8) :
    getSecrets (coinsOf50 distinctCoins67 k) available =
      .ok ⟨indexState66 (k.val+1),word36s 3,word36s 4⟩ := by
  have nonce_added : nonzero (indexState66 (k.val+1)) := by
    refine ⟨0,?_⟩
    intro equal_added
    have val := congrArg Fin.val equal_added
    norm_num [indexState66] at val
    have bound_added := k.isLt
    omega
  have root_added : nonzero (word36s 3) := ⟨0,by decide⟩
  have salt_added : nonzero (word36s 4) := ⟨0,by decide⟩
  simp only [coinsOf50,distinctCoins67,getSecrets,nonce_added,ite_true]
  rw [List.finRange_succ]
  norm_num [entropy,available_added,nonce_added,root_added,salt_added]

/-- Under the local candidate invariant both required streams succeed.
No salt loop is unfolded. ADDED range_added is a deterministic oracle fact. -/
theorem material_success67 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (range_added : ∀ a, SafeBlock67 (H a)) :
    ∃ ready, (material H enc w c sec store).outcome = .Accepted ready := by
  obtain ⟨ms,mask_added⟩ := stream_safe67 H false (answer H (maskFrame c sec.root))
    (fun _ => range_added _) 21375 initial safe_zero67 (by decide)
  obtain ⟨ds,d_added⟩ := stream_safe67 H true
    (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c sec.root))))
    (fun _ => range_added _) 4096 initial safe_zero67 (by decide)
  simp only [material,mask_added,d_added]
  exact ⟨_,rfl⟩

/-- An admitted first fill at the empty reservation store reaches accepted
material for this explicit distinct point, irrespective of later call exits. -/
theorem bindingTest_prelude67 {C D : Type} (s0 : CallInputs21 C D) (changed : Bool)
    (available_added : (s0.data 0).available 0 = true) :
    let s := withCoins50 s0 distinctCoins67
    let H := bindingTestHash67 s0 [] changed
    ∃ ready, (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
      H (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted ready := by
  let s := withCoins50 s0 distinctCoins67
  let H := bindingTestHash67 s0 [] changed
  have secrets_added : getSecrets (s.data 0).coins (s.data 0).available =
      .ok ⟨indexState66 1,word36s 3,word36s 4⟩ :=
    distinctCoins_entropy67 (s0.data 0).available available_added 0
  let c : Context := ⟨answer H (.statement s.publicInput.pubBytes),
    answer H (.precommit s.publicInput.pubBytes s.variant
      (answer H (.statement s.publicInput.pubBytes)) (indexState66 1)),indexState66 1⟩
  have material_added := material_success67 H (eraseEncoder (s.data 0).encoder)
    (s.data 0).witness c ⟨indexState66 1,word36s 3,word36s 4⟩
    [(answer H (.statement s.publicInput.pubBytes),indexState66 1)]
    (bindingTestHash_safe67 s0 [] changed)
  change ∃ ready, (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    H (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted ready
  simpa only [prelude,secrets_added,reserve,List.not_mem_nil,false_and,exists_false,
    not_false_eq_true,ite_false,List.nil_append,c] using material_added

#print axioms bindingTestHash_safe67
#print axioms distinctCoins_entropy67
#print axioms material_success67
#print axioms bindingTest_prelude67
end PTOP.AspisPrivacyCertificate62
