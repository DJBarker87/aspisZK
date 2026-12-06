import AspisPublicationVerifier
import AspisPrivacyCertificate51P

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Fixed
open PVSim.Prelude
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate49P
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Small pure core: a finite list cannot contain the injective image of a
strictly larger finite type. No oracle or native recurrence is evaluated. -/
theorem missing_injective_image {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (injective : Function.Injective f) (xs : List B)
    (short : xs.length < Fintype.card A) : ∃ a, f a ∉ xs := by
  by_contra h
  have all : ∀ a, f a ∈ xs := by simpa only [not_exists,not_not] using h
  have subset : Finset.univ.image f ⊆ xs.toFinset := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact List.mem_toFinset.mpr (all a)
  have lower : Fintype.card A ≤ xs.toFinset.card := by
    calc
      Fintype.card A = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ injective,Finset.card_univ]
      _ ≤ xs.toFinset.card := Finset.card_le_card subset
  have upper := List.toFinset_card_le xs
  omega

theorem precommit_address_injective (x : AspisRR.Public)
    (variant : PVSim.Prelude.Byte) (pv : State) :
    Function.Injective (fun n => (precommitFrame51 x variant pv n).address) := by
  intro n m h
  have enc : bytes n = bytes m := by
    simpa only [precommitFrame51,ExtraFrame.address,contextBytes,
      List.append_assoc,List.append_cancel_left_eq,List.append_cancel_right_eq] using h
  exact List.ofFn_injective enc

/-- Reconstruction-domain regression. Holding the core verifier inputs fixed,
its finite read list cannot cover the extended precommit for EVERY nonce.
This does NOT assert an accepting run for the missing nonce and fixed proof.
A proposed native exposure join must use actual publication consistency. -/
theorem full_verifier_not_all_nonce_heads (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : FullProofParser) (H : Bytes → State) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv : State) :
    ∃ nonce, (precommitFrame51 p.statement variant pv nonce).address ∉
      verifierExposedAt D parse H p := by
  apply missing_injective_image _ (precommit_address_injective p.statement variant pv)
  have budget := verifier_budget D parse H p
  have len : (verifierExposedAt D parse H p).length = (verifierReplay D parse H p).length := by
    simp only [verifierExposedAt,List.length_map]
  rw [len,state_bits49]
  exact lt_of_le_of_lt budget (by norm_num)

#print axioms missing_injective_image
#print axioms precommit_address_injective
#print axioms full_verifier_not_all_nonce_heads
end ManySpend2.AspisPublication
