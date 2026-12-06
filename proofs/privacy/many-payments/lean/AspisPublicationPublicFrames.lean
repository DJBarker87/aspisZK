import AspisPublicationPatches
import AspisPrivacyCertificate63_69ce

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeWidths35P
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Exactly the byte-level consequences of the selected public guard,
independent of which call supplies those public bytes. -/
def PublicShape (a : Bytes) : Prop :=
  a.length % 4 = 0 ∧ (a.head?.getD 0).val ≤ 1

theorem public_shape (x : AspisRR.Public) (guard : sourcePublicCheck x = true) :
    PublicShape x.pubBytes := by
  obtain ⟨len,head⟩ := public_guard35 x guard
  exact ⟨len,by rcases head with h | h <;> omega⟩

/-- The named shape census separates EVERY nonstatement frame from EVERY
valid public statement, even when their public byte lengths differ. -/
theorem nonstatement_not_public (P : Nat) (publicWidth : P % 4 = 0)
    (k : Kind35) (a : Bytes) (shape : Shape35 P k a) (different : k ≠ .statement) :
    ¬ PublicShape a := by
  intro pub
  obtain ⟨mod,head⟩ := pub
  obtain ⟨len,h0,h1,h32,h33,hs⟩ := shape
  cases k <;>
    simp_all [length35,head35,second35,marker35,rowMarker35,test35,
      List.head?_eq_getElem?] <;> omega

/-- Raw leaves need no payload-width hypothesis for public separation. -/
theorem leaf_not_public (tag : Fin 256) (payload : Bytes) (salt : State) :
    ¬ PublicShape (AspisRR.Fixed.saltedLeafAddress tag payload salt) := by
  intro h
  have head := h.2
  simp [AspisRR.Fixed.saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput] at head

/-- Aligned payload rows use their named length lemmas; no address is
unfolded against a concrete recurrence or complete proof. -/
theorem semantic_not_public (s : State) (r : Nat) (tag : Fin 256) (payload : Bytes)
    (aligned : payload.length % 4 = 0) :
    ¬ PublicShape (AspisRR.Fixed.semanticAbsorbAddress s r tag payload) := by
  intro h
  have len := h.1
  rw [semantic_length35] at len
  omega

theorem opening_not_public (s : State) (r : Nat) (payload : Bytes)
    (aligned : payload.length % 4 = 0) :
    ¬ PublicShape (OpeningFrame5.absorb s r payload).address := by
  intro h
  have len := h.1
  rw [source_opening_length35] at len
  omega

#print axioms public_shape
#print axioms nonstatement_not_public
#print axioms leaf_not_public
#print axioms semantic_not_public
#print axioms opening_not_public
end ManySpend2.AspisPublication
