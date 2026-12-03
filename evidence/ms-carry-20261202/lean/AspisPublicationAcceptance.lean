import AspisPublicationPatches
import HonestCallProgrammed

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal
open HonestCall.Rev2
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The precise read-program join still needed from the complete verifier.
It includes its terminal/certificate rows, not just the X replay prefix. -/
def ReadSupport (H : (Bytes → State)) (verifier : Program Bytes State Bool)
    (anchor : Bytes) (rs : List (Bytes × State)) : Prop :=
  ∀ e ∈ (eval H verifier).1,
    e.1 = anchor ∨ ∃ f ∈ rs, f.1 = e.1

/-- Successful installation, stated in the interpreter's ACTUAL patch table.
An absence-of-bad-events theorem must supply this; an intended list alone
cannot imply an installed answer in the drop-and-charge semantics. -/
def Installed (ps : List (Bytes × State × Nat)) (owner : Nat)
    (anchor : Bytes) (rs : List (Bytes × State)) : Prop :=
  ∀ e ∈ rs, e.1 ≠ anchor → findPatch ps e.1 = some (e.2,owner)

/-- Every covered verifier read is either unchanged public data or an actual
installed own patch. No assumption is made about unused oracle points. -/
theorem reads_programmed_or_public (H : (Bytes → State)) (verifier : Program Bytes State Bool)
    (anchor : Bytes) (rs : List (Bytes × State)) (ps : List (Bytes × State × Nat))
    (owner : Nat) (support : ReadSupport H verifier anchor rs)
    (installed : Installed ps owner anchor rs) :
    ∀ e ∈ (eval H verifier).1,
      e.1 = anchor ∨ ∃ answer, findPatch ps e.1 = some (answer,owner) := by
  intro e he
  rcases support e he with hp | ⟨f,hf,eq⟩
  · exact Or.inl hp
  · by_cases hp : e.1 = anchor
    · exact Or.inl hp
    · exact Or.inr ⟨f.2,eq ▸ installed f hf (by simpa only [eq] using hp)⟩

/-- Deterministic acceptance transport on the SAME effective oracle used by
revision 2. The read-support and native-acceptance hypotheses are kept
separate and explicit: replay consistency is not a proof of either one. -/
theorem acceptance_on_effective (H base : (Bytes → State)) (verifier : Program Bytes State Bool)
    (anchor : Bytes) (rs : List (Bytes × State)) (ps : List (Bytes × State × Nat))
    (owner : Nat)
    (support : ReadSupport H verifier anchor rs)
    (accepted : (eval H verifier).2 = true)
    (faithful : ∀ e ∈ rs, H e.1 = e.2)
    (installed : Installed ps owner anchor rs)
    (publicUnpatched : findPatch ps anchor = none)
    (publicAnswer : H anchor = base anchor) :
    eval (effective ps base) verifier = eval H verifier ∧
      (eval (effective ps base) verifier).2 = true := by
  have agree : ∀ e ∈ (eval H verifier).1, effective ps base e.1 = H e.1 := by
    intro e he
    by_cases hp : e.1 = anchor
    · simp only [hp,effective,publicUnpatched,← publicAnswer]
    · obtain ⟨f,hf,eq⟩ := (support e he).resolve_left hp
      have hit := installed f hf (by simpa only [eq] using hp)
      rw [eq] at hit
      simp only [effective,hit]
      rw [← faithful f hf,eq]
  have eq := eval_agree8 H (effective ps base) verifier agree
  exact ⟨eq,by rw [eq]; exact accepted⟩

#print axioms reads_programmed_or_public
#print axioms acceptance_on_effective
end ManySpend2.AspisPublication
