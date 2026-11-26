import AspisPrivacyCertificate62u3
import AspisPrivacyCertificate62ac
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- Deciding the same proposition is independent of its chosen instance. -/
theorem decide_instances69 (p : Prop) (a b : Decidable p) : @decide p a = @decide p b := by
  cases a <;> cases b <;> simp_all
/-- Literal reader binding using its actual empty-reader default. -/
theorem native_reader_readLabel69 (es : Trace62) (k : Nat) (block : Block33) (ordinal : Nat) :
    nativeReader62 es k block ordinal =
      readLabel62 (nativeReader62 [] k block ordinal)
        (fun e : (Occurrence33 × Bytes) × State => e.1.1) Prod.snd es (k,block,ordinal) := by
  unfold nativeReader62 readLabel62
  simp only [List.find?_nil,Option.map_none,Option.getD_none]
  congr 3
  funext e
  exact decide_instances69 _ _ _
#print axioms decide_instances69
#print axioms native_reader_readLabel69
end PTOP.AspisPrivacyCertificate62
