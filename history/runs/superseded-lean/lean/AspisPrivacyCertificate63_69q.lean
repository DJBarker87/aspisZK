import AspisPrivacyCertificate63_69l

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A sampler block never originates a nonce, independently of its answers. -/
theorem stream_nonce_absent69 (H : Hash) (source : Bool) (seed : State)
    (n : Nat) (cursor : Cursor) (f : ExtraFrame)
    (read_added : f ∈ (stream H source seed n cursor).trace) :
    frameCoinRole65 f ≠ some .nonce := by
  obtain ⟨i,rfl⟩ := stream_trace50 H source seed n cursor f read_added
  cases source <;> simp [frameCoinRole65]

/-- Every nonce-role material read is the canonical same-attempt binding.
This removes value coincidences from this part of the common inventory. -/
theorem material_nonce_frame69 (H : Hash) (enc : Encoder) (w : Witness)
    (c : Context) (sec : Secrets) (store : Store) (f : ExtraFrame)
    (read_added : f ∈ (material H enc w c sec store).trace)
    (role_added : frameCoinRole65 f = some .nonce) : f = bindingFrame c := by
  have salt_added (tag : Fin 256)
      (member_added : f ∈ saltTrace H c sec.saltSeed tag) : f = bindingFrame c := by
    rcases saltTrace_mem50 H c sec.saltSeed tag f member_added with same_added | ⟨i,rfl⟩
    · exact same_added
    · simp [saltFrame,frameCoinRole65] at role_added
  rw [material_events] at read_added
  dsimp only at read_added
  cases hm_added : (stream H false (answer H (maskFrame c sec.root)) 21375 initial).value with
  | none =>
    simp only [hm_added,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at read_added
    rcases read_added with rfl | member_added
    · simp [maskFrame,frameCoinRole65] at role_added
    · exact False.elim (stream_nonce_absent69 _ _ _ _ _ f member_added role_added)
  | some ms =>
    cases hd_added : (stream H true (answer H (.dSeed (answer H (bindingFrame c))
      (answer H (sourceFrame c sec.root)))) 4096 initial).value
    all_goals
      simp only [hm_added,hd_added,List.append_nil,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,or_assoc] at read_added
      rcases read_added with rfl | member_added | rfl | rfl | rfl | member_added
      · simp [maskFrame,frameCoinRole65] at role_added
      · exact False.elim (stream_nonce_absent69 _ _ _ _ _ f member_added role_added)
      · simp [sourceFrame,frameCoinRole65] at role_added
      · rfl
      · simp [frameCoinRole65] at role_added
    · exact False.elim (stream_nonce_absent69 _ _ _ _ _ f member_added role_added)
    · rcases member_added with member_added | member_added | member_added
      · exact False.elim (stream_nonce_absent69 _ _ _ _ _ f member_added role_added)
      · exact salt_added _ member_added
      · exact salt_added _ member_added

#print axioms stream_nonce_absent69
#print axioms material_nonce_frame69
end PTOP.AspisPrivacyCertificate62
