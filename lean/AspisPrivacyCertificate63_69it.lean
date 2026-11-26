import AspisPrivacyCertificate63_69ih
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every original nonpublishing view has no output exposure. -/
theorem nonpublished_view_reads_nil69 {Pi : Type} (outcome : CallOutcome21) :
    outputReads62 (nonpublishedView69 (Pi := Pi) outcome) = [] := by
  cases outcome <;> rfl

/-- COMPLETE hiddenness supplier on every nonpublishing native branch.
The actual native output identity supplies outputReads nonexposure;
actual read membership supplies cache membership. No Good, two-run output
or output-construction premise is required. -/
theorem native_nonpublished_hidden69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (nonpublished_added : ∀ k p, (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome ≠ .published k p)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ nativeHistory68 s0 store x u) :
    hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ↔
      (callSite36s e.1.1).2 ≠ .statement := by
  rw [native_hidden_iff_unexposed69 s0 store publish0 x u guard_added precheck_added c2width_added e read_added,
    native_nonpublished_sim69 s0 store publish0 x u nonpublished_added]
  simp only [nonpublished_view_reads_nil69,List.not_mem_nil,false_implies,implies_true,and_true]
#print axioms nonpublished_view_reads_nil69
#print axioms native_nonpublished_hidden69
end PTOP.AspisPrivacyCertificate62
