import AspisPrivacyCertificate63_69hg
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33
/-- On an actual native read, cache membership is supplied by the run.
Hiddenness reduces to the original nonstatement label and output exposure.
ADDED read membership and original validity/width inputs are local facts. -/
theorem native_hidden_iff_unexposed69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ nativeHistory68 s0 store x u) :
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ↔
      (callSite36s e.1.1).2 ≠ .statement ∧
      (match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
        | none => True | some o => ∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) := by
  have shared_added := native_shared_iff68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added e read_added
  constructor
  · intro hidden_added
    exact ⟨fun statement_added => hidden_added.1 (shared_added.mpr statement_added),hidden_added.2.2⟩
  · rintro ⟨nonstatement_added,unexposed_added⟩
    have nonshared_added : e.1.2 ≠ s0.publicInput.pubBytes := fun same_added =>
      nonstatement_added (shared_added.mp same_added)
    refine ⟨nonshared_added,?_,unexposed_added⟩
    simp only [AspisRR.Round139.freshCache,if_neg nonshared_added]
    apply (AspisRR.Round147.cache_domain _ _).mpr
    refine ⟨e.2,?_⟩
    rw [sim_native_history68]
    exact List.mem_map.mpr ⟨e,read_added,rfl⟩
#print axioms native_hidden_iff_unexposed69
end PTOP.AspisPrivacyCertificate62
