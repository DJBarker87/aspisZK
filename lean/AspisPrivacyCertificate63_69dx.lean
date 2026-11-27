import AspisPrivacyCertificate63_69dt

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- Pure nested segment join. ADDED equalities describe lists only. -/
theorem segment_refine69 {A : Type} (whole before middle after front target tail : List A)
    (outer_added : whole = before ++ middle ++ after)
    (inner_added : middle = front ++ target ++ tail) :
    whole = (before ++ front) ++ target ++ (tail ++ after) := by
  rw [outer_added,inner_added]
  simp only [List.append_assoc]

/-- Abstract source-phase segment core; no execution or protocol premise.
The optional salt tail is selected by cases rather than reconstructed. -/
theorem material_option_source_segment69 {A B : Type} (k : Nat)
    (ms mb sb ds db c1 c2 : List (Bytes × State)) (mask : A) (source : Option B) :
    ∃ after, materialOptionReads36s k ms mb sb ds db c1 c2 (some mask) source =
      (markReads36s k .maskSeed 0 ms ++ markReads36s k .maskStream 0 mb ++
       markReads36s k .sourceBinding 0 sb ++ markReads36s k .dSeed 0 ds) ++
       markReads36s k .dStream 0 db ++ after := by
  cases source with
  | none => exact ⟨[],by simp only [materialOptionReads36s,List.append_assoc]⟩
  | some source => exact ⟨markReads36s k .c1Salts 0 c1 ++ markReads36s k .c2Salts 0 c2,
      by simp only [materialOptionReads36s,List.append_assoc]⟩

#print axioms segment_refine69
#print axioms material_option_source_segment69
end PTOP.AspisPrivacyCertificate62
