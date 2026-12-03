import ReservationLocalPrefix
import AspisPrivacyCertificate50P

/-! Pure native prelude provenance. Large sampling programs remain opaque;
only the result matches and reservation constructor are inspected. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.NativeProvenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
attribute [local irreducible] stream

theorem material_store (H : Hash) (enc : Encoder) (w : PVSim.Prelude.Witness) (c : Context)
    (sec : Secrets) (st : Store) : (material H enc w c sec st).store = st := by
  unfold material
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- One attempt retains its incoming reservations and adds at most its own
nonce, even when material generation later rejects or exhausts. -/
theorem prelude_store (statement : Statement) (w : PVSim.Prelude.Witness) (coins : Coins)
    (H : Hash) (enc : Encoder) (available : Fin 16 → Bool) (st : Store) :
    (prelude statement w coins H enc available st).store = st ∨
      ∃ digest, (prelude statement w coins H enc available st).store = st ++ [(digest,coins.1)] := by
  unfold prelude
  cases hg : getSecrets coins available with
  | error os => exact Or.inl rfl
  | ok sec =>
    have nonce := (get_secrets_fields50 coins available sec hg).1
    dsimp only
    cases hr : reserve (answer H (.statement statement.pub.pubBytes)) sec.nonce st with
    | none => exact Or.inl rfl
    | some ns =>
      right
      refine ⟨answer H (.statement statement.pub.pubBytes),?_⟩
      dsimp only
      rw [material_store]
      unfold reserve at hr
      split at hr
      · contradiction
      · have hn := Option.some.inj hr
        rw [← hn,nonce]

end ManySpend.NativeProvenance
end
#print axioms ManySpend.NativeProvenance.material_store
#print axioms ManySpend.NativeProvenance.prelude_store
