import AspisPrivacyCertificate63_69r
import AspisPrivacyCertificate63_69s

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Both nonce-origin addresses of the published attempt occur in the
literal carried replay. ADDED facts name the publication branch and origin. -/
theorem published_nonce_replay69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k : Fin 8) (p : Publication) (a : Bytes) (w : State)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k.val p)
    (origin_added : CoinReadOrigin65 H s store a w (k,.nonce)) :
    ∃ e ∈ replayLogX s.publicInput p s.variant (H s.publicInput.pubBytes) (s.data k.val).coins.1
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k.val)
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k.val), e.1 = a := by
  let tr := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k.val
  let pre := (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes)
    (s.data k.val).coins.1).address
  have first_added : H pre = tr .precommit 0 :=
    (native_head63 s store H k.val p published_added
      (pre,tr .precommit 0) (by simp [pre,headReadsX,tr])).1
  obtain ⟨sec,entropy_added,address_added⟩ := coin_nonce_address69 H s store k a w origin_added
  have nonce_added := get_secrets_nonce36s _ _ _ entropy_added
  have in_head_added : ∃ e ∈ headReadsX s.publicInput s.variant (H s.publicInput.pubBytes)
      (s.data k.val).coins.1 tr, e.1 = a := by
    rcases address_added with address_added | address_added
    · refine ⟨(pre,tr .precommit 0),by simp [headReadsX,pre],?_⟩
      simpa only [pre,answer,ExtraFrame.address,nonce_added] using address_added.symm
    · refine ⟨((ExtraFrame.attemptBinding (tr .precommit 0) (H s.publicInput.pubBytes)
        (s.data k.val).coins.1).address,tr .sourceBinding 1),by simp [headReadsX],?_⟩
      simpa only [bindingFrame,answer,show (ExtraFrame.statement s.publicInput.pubBytes).address = s.publicInput.pubBytes from rfl,nonce_added,first_added,pre] using address_added.symm
  obtain ⟨e,member_added,address_added⟩ := in_head_added
  exact ⟨e,List.mem_append_right _ member_added,address_added⟩

/-- Actual publishing output with the original ordered replay list. -/
theorem sim_published_replay69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (p : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 =
      some (.inr (some (k,(publish0 p,
        replayLogX s0.publicInput p s0.variant (nativeHash68 s0 store x u s0.publicInput.pubBytes)
          (u (.inr (k,.nonce))) (nativeReader62 (nativeHistory68 s0 store x u) k.val)
          (nativeReader62 (nativeHistory68 s0 store x u) k.val))))) := by
  rw [sim_native_emission69]
  simp only [nativeEmitX62,published_added]
  rw [dif_pos (show k.val < CallLawPivot.K from k.isLt)]
  rw [withCoins_coins50]
  rfl

/-- The fixed common inventory never selects the published attempt's nonce.
All actual nonce origins are in the replay; no distinctness, Good, stability
or output-equality construction premise is needed. -/
theorem published_nonce_unselected69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (p : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val p) :
    Sum.inr (k,CoinField50.nonce) ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  have selected_role_added := (coinFillClosure_nonce65 _ k).mp selected_added
  obtain ⟨a,hidden_added,origin_added,tag_added⟩ := (Finset.mem_filter.mp selected_role_added).2
  obtain ⟨e,member_added,address_added⟩ := published_nonce_replay69 (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store k p a (u (.inr (k,.nonce))) published_added origin_added.2
  have absent_added := hidden_added.2.2
  rw [sim_published_replay69 s0 store publish0 x u k p published_added] at absent_added
  apply absent_added e _ address_added
  rw [withCoins_coins50] at member_added
  convert member_added using 1 <;> rfl

#print axioms published_nonce_replay69
#print axioms sim_published_replay69
#print axioms published_nonce_unselected69
end PTOP.AspisPrivacyCertificate62
