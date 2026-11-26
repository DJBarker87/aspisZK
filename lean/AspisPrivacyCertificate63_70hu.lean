import AspisPrivacyCertificate63_69do

namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false

/-- Pure optional-segment layout. Both stream lists remain arbitrary opaque
lists; no sampler or concrete salt forest is evaluated to associate the suffix. -/
theorem material_option_segment_layout70 {A B : Type} (a : Nat)
    (ms mb sb ds db c1 c2 : List (Bytes × State)) (mask : Option A) (source : Option B) :
    materialOptionReads36s a ms mb sb ds db c1 c2 mask source =
      markReads36s a .maskSeed 0 ms ++ markReads36s a .maskStream 0 mb ++
      (match mask with
       | none => []
       | some _ => (markReads36s a .sourceBinding 0 sb ++ markReads36s a .dSeed 0 ds) ++
         markReads36s a .dStream 0 db ++
         (match source with
          | none => []
          | some _ => markReads36s a .c1Salts 0 c1 ++ markReads36s a .c2Salts 0 c2)) := by
  cases mask <;> cases source <;>
    simp only [materialOptionReads36s,List.append_assoc]

#print axioms material_option_segment_layout70
end PTOP.AspisPrivacyCertificate62
