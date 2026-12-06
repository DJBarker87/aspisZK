import AspisPrivacyCertificate62u3
import AspisPrivacyCertificate62ac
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

/-- Native application: labels are unique without a Glob38 premise.
ADDED `member_added` names only the chosen native event's membership. -/
theorem nativeReader_mem63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (e : (Occurrence33 × Bytes) × State)
    (member_added : e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1) :
    nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1
      e.1.1.1 e.1.1.2.1 e.1.1.2.2 = e.2 := by
  have core := readLabel_nodup62 zero (fun a : (Occurrence33 × Bytes) × State => a.1.1) Prod.snd _
    (eval_roles_nodup33 (guarded33 s store) (nativeLabelHash36s H) (guarded_range33 s store).2)
    e member_added
  have predicate_core :
      (fun a : (Occurrence33 × Bytes) × State => decide (a.1.1 = (e.1.1.1,e.1.1.2.1,e.1.1.2.2))) =
      (fun a : (Occurrence33 × Bytes) × State => @decide (a.1.1 = e.1.1) (Classical.decEq Occurrence33 a.1.1 e.1.1)) := by
    funext a
    by_cases he : a.1.1 = e.1.1 <;> simp [he]
  unfold nativeReader62
  rw [predicate_core]
  exact core

#print axioms nativeReader_mem63
end PTOP.AspisPrivacyCertificate62
