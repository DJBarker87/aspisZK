import AspisPrivacyCertificate63_69ai

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A non-nonce secret-role read cannot occur before material entry.
ADDED facts are local entropy, read membership, role and role inequality. -/
theorem prelude_non_nonce_entry69 (H : Hash) (d : AttemptData) (pub : AspisRR.Public)
    (sec : Secrets) (f : ExtraFrame) (role : SecretRole65)
    (entropy_added : getSecrets d.coins d.available = .ok sec)
    (read_added : f ∈ (prelude ⟨pub,d.variant⟩ d.witness d.coins H
      (eraseEncoder d.encoder) d.available d.store).trace)
    (role_added : frameCoinRole65 f = some role) (non_nonce_added : role ≠ .nonce) :
    Nonempty (MaterialEntry35 H d pub) := by
  cases reservation_added : reserve (answer H (.statement pub.pubBytes)) sec.nonce d.store with
  | some nextStore => exact ⟨⟨sec,nextStore,entropy_added,reservation_added⟩⟩
  | none =>
    unfold prelude at read_added
    rw [entropy_added] at read_added
    dsimp only at read_added
    rw [reservation_added] at read_added
    simp only [List.mem_cons,List.not_mem_nil,or_false] at read_added
    rcases read_added with rfl | rfl
    · simp [frameCoinRole65] at role_added
    · exact False.elim (non_nonce_added (Option.some.inj role_added).symm)

/-- Every actual non-nonce origin retains a reached native material entry.
No Good, distinctness or output hypothesis is needed. ADDED facts are the
origin and the field inequality. -/
theorem coin_non_nonce_material69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (a : Bytes) (value : State) (k : Fin 8) (field : CoinField50)
    (origin_added : CoinReadOrigin65 H s store a value (k,field))
    (non_nonce_added : field ≠ .nonce) :
    ∃ target, Reached35 H s 8 0 store k.val target ∧
      Nonempty (MaterialEntry35 H (attemptData7 (backbone21 s).data k.val target) s.publicInput) := by
  cases origin_added with
  | prelude source_added =>
    obtain ⟨target,sec,f,role,i,reached_added,entropy_added,fill_added,
      member_added,address_added,role_added,field_added,value_added⟩ := source_added
    refine ⟨target,reached_added,prelude_non_nonce_entry69 H _ _ sec f role entropy_added member_added role_added ?_⟩
    intro nonce_role_added
    rw [nonce_role_added] at field_added
    exact non_nonce_added field_added
  | salt e range_added tree j bound_added i fill_added =>
    exact ⟨e.target,e.reached,⟨e.entry⟩⟩
  | binding e range_added => exact False.elim (non_nonce_added rfl)

#print axioms prelude_non_nonce_entry69
#print axioms coin_non_nonce_material69
end PTOP.AspisPrivacyCertificate62
