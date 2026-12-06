import AspisPrivacyCertificate63_69q

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The two nonce-origin frames of a prelude, with all context operands
retained. ADDED facts are local entropy success, read membership and role. -/
theorem prelude_nonce_frame69 (H : Hash) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (f : ExtraFrame)
    (entropy_added : getSecrets coins available = .ok sec)
    (read_added : f ∈ (prelude st w coins H enc available store).trace)
    (role_added : frameCoinRole65 f = some .nonce) :
    f = .precommit st.pub.pubBytes st.variant (answer H (.statement st.pub.pubBytes)) sec.nonce ∨
    f = bindingFrame ⟨answer H (.statement st.pub.pubBytes),
      answer H (.precommit st.pub.pubBytes st.variant (answer H (.statement st.pub.pubBytes)) sec.nonce),
      sec.nonce⟩ := by
  unfold prelude at read_added
  rw [entropy_added] at read_added
  dsimp only at read_added
  split at read_added
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at read_added
    rcases read_added with rfl | rfl
    · simp [frameCoinRole65] at role_added
    · exact Or.inl rfl
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at read_added
    rcases read_added with (rfl | rfl) | material_added
    · simp [frameCoinRole65] at role_added
    · exact Or.inl rfl
    · exact Or.inr (material_nonce_frame69 H enc w _ sec _ f material_added role_added)

/-- A nonce origin has one of the two actual same-attempt addresses.
No Good, distinctness, output equality or new construction premise. -/
theorem coin_nonce_address69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (k : Fin 8) (a : Bytes) (value : State)
    (origin_added : CoinReadOrigin65 H s store a value (k,.nonce)) :
    ∃ sec, getSecrets (s.data k.val).coins (s.data k.val).available = .ok sec ∧
      (a = (ExtraFrame.precommit s.publicInput.pubBytes s.variant
        (answer H (.statement s.publicInput.pubBytes)) sec.nonce).address ∨
      a = (bindingFrame ⟨answer H (.statement s.publicInput.pubBytes),
        answer H (.precommit s.publicInput.pubBytes s.variant
          (answer H (.statement s.publicInput.pubBytes)) sec.nonce),sec.nonce⟩).address) := by
  cases origin_added with
  | prelude source_added =>
    obtain ⟨target,sec,f,role,i,reached_added,entropy_added,fill_added,
      member_added,address_added,role_added,field_added,value_added⟩ := source_added
    have nonce_role_added : role = .nonce := by
      cases role <;> simp_all [roleField65]
    subst role
    have frames_added := prelude_nonce_frame69 H
      ⟨s.publicInput,(attemptData7 (backbone21 s).data k.val target).variant⟩
      _ _ _ _ _ sec f entropy_added member_added role_added
    refine ⟨sec,entropy_added,?_⟩
    rcases frames_added with frame_added | frame_added
    · exact Or.inl (address_added.symm.trans (congrArg ExtraFrame.address frame_added))
    · exact Or.inr (address_added.symm.trans (congrArg ExtraFrame.address frame_added))
  | binding e range_added =>
    refine ⟨e.entry.sec,e.entry.secrets,Or.inr ?_⟩
    rfl

#print axioms prelude_nonce_frame69
#print axioms coin_nonce_address69
end PTOP.AspisPrivacyCertificate62
