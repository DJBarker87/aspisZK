import AspisPrivacyCertificate63_69hg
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
/-- The mask-window predecessor is an actual labelled material read. -/
theorem material_mask_source_read69 (H : Hash) (k : Nat) (enc : Encoder480)
    (w : Witness) (ctx : Context) (sec : Secrets) (store : Store) :
    (((k,.maskSeed,0),(maskFrame ctx sec.root).address),H (maskFrame ctx sec.root).address) ∈
      (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1 := by
  obtain ⟨after,segment_added⟩ := material_mask_segment69 H k enc w ctx sec store
  rw [segment_added]
  simp only [List.mem_append,markReads36s,List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true]

/-- The source and d-seed predecessors are actual labelled material reads.
ADDED mask success is the original local branch, including later source
failure/exhaustion; no assumed answer or cross-run equality. -/
theorem material_derivation_source_reads69 (H : Hash) (k : Nat) (enc : Encoder480)
    (w : Witness) (ctx : Context) (sec : Secrets) (store : Store) (ms : List Nat)
    (mask_added : (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21375 initial)).2.value = some ms) :
    ((((k,.sourceBinding,0),(sourceFrame ctx sec.root).address),H (sourceFrame ctx sec.root).address) ∈
      (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1) ∧
    ((((k,.dSeed,0),(ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address),
      H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address) ∈
      (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1) := by
  obtain ⟨after,segment_added⟩ := material_source_segment69 H k enc w ctx sec store ms mask_added
  rw [segment_added]
  constructor <;>
    simp only [List.mem_append,markReads36s,List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true]
#print axioms material_mask_source_read69
#print axioms material_derivation_source_reads69
end PTOP.AspisPrivacyCertificate62
