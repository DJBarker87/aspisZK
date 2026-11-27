import AspisPrivacyCertificate62u2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Exactly the hidden-address condition used by the selected cover. -/
def hiddenRead64 {Pi : Type} (pub : Bytes)
    (r : List (Bytes × State) × Option (Observation31 (Pi × List (Bytes × State))))
    (a : Bytes) : Prop :=
  a ≠ pub ∧ AspisRR.Round139.freshCache (fun b => b = pub) r.1 a ≠ none ∧
    (match r.2 with | none => True | some o => ∀ e ∈ outputReads62 o, e.1 ≠ a)

/-- Candidate inventory obtained by retaining the whole-call cover's operand
witnesses. This definition asserts neither stability nor AddressOnly. -/
def operandInventory64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Finset J57 :=
  Finset.univ.filter fun j => ∃ a,
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a ∧
      u j ∈ windows57 s0.publicInput.pubBytes.length j a

/-- The candidate retains a witness for every hidden address. Input validity
premises `guard_added` and `c2width_added` are named ADDED. -/
theorem selectedCover_operand64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128) :
    SelectedCoverRemaining62 s0 store publish0 (operandInventory64 s0 store publish0) := by
  intro x u a hs hc ho
  obtain ⟨j, _, hj⟩ := wholeCallCover62 s0 store publish0 guard_added c2width_added outputReads62
    (sharedHash62 s0 store x) u a hs hc ho
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
  refine ⟨a, ⟨hs, hc, ?_⟩, hj⟩
  cases hr : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
  | none => trivial
  | some o =>
    simp only [hr] at ho ⊢
    exact ho

#print axioms selectedCover_operand64
end PTOP.AspisPrivacyCertificate62
