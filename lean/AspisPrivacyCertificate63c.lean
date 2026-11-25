import AspisPrivacyCertificate63b
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Oracle evaluation records the value actually returned at every read. -/
theorem eval_value63 {A B O : Type} (H : A → B) (p : Program A B O)
    (e : A × B) (member_added : e ∈ (eval H p).1) : H e.1 = e.2 := by
  induction p with
  | done o => simp only [eval, List.not_mem_nil] at member_added
  | ask a k ih =>
    simp only [eval, List.mem_cons] at member_added
    rcases member_added with rfl | hm
    · rfl
    · exact ih (H a) hm

/-- The trace oracle is faithful on every native run, with no collision exclusion. -/
theorem traceHash_native_mem63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (e : (Occurrence33 × Bytes) × State)
    (member_added : e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1) :
    traceHash62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 e.1.2 = e.2 := by
  apply traceHash_mem62 H _ _ e member_added
  intro a ha
  exact eval_value63 (nativeLabelHash36s H) (guarded33 s store) a ha

/-- Both emissions agree on every branch without a published attempt.
ADDED `unpublished_added` names this branch condition. -/
theorem nativeEmission_unpublished63 {C D Pi : Type} (s : CallInputs21 C D)
    (publish0 : Publication → Pi) (H : Hash) (r : Trace62 × CallResult21)
    (unpublished_added : ∀ k p, r.2.outcome ≠ .published k p) :
    emit62 s publish0 r = nativeEmitX62 s publish0 H r := by
  cases branch : r.2.outcome <;> simp only [emit62,nativeEmitX62,branch]
  exact (unpublished_added _ _ branch).elim

#print axioms eval_value63
#print axioms traceHash_native_mem63
#print axioms nativeEmission_unpublished63
end PTOP.AspisPrivacyCertificate62
