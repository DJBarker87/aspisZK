import AspisPrivacyCertificate63_70iz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Eval-to-stream conversion at symbolic counts. No concrete stream is
normalized in a native callback-input proof. This is the pure replacement
for the concrete projection that exhausted the interpreter memory threshold. -/
theorem native_material_segment_results70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (kU kV : Nat) (encU encV : Encoder480) (wU wV : Witness) (cU cV : Context) (secU secV : Secrets) (maskCount sourceCount : Nat)
    (beforeU afterU beforeV afterV : List ((Occurrence33 × Bytes) × State))
    (segmentU_added : nativeHistory68 s0 store x u = beforeU ++
      materialReadsAt36s (nativeHash68 s0 store x u) kU encU wU cU secU maskCount sourceCount ++ afterU)
    (segmentV_added : nativeHistory68 s0 store x v = beforeV ++
      materialReadsAt36s (nativeHash68 s0 store x v) kV encV wV cV secV maskCount sourceCount ++ afterV)
    (offset_added : beforeU.length = beforeV.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    let HU := nativeHash68 s0 store x u
    let HV := nativeHash68 s0 store x v
    let mfU := (maskFrame cU secU.root).address
    let mfV := (maskFrame cV secV.root).address
    let dfU := (ExtraFrame.dSeed (HU (bindingFrame cU).address) (HU (sourceFrame cU secU.root).address)).address
    let dfV := (ExtraFrame.dSeed (HV (bindingFrame cV).address) (HV (sourceFrame cV secV.root).address)).address
    (stream HU false (HU mfU) maskCount initial).value = (stream HV false (HV mfV) maskCount initial).value ∧
    ((stream HU false (HU mfU) maskCount initial).value ≠ none →
      (stream HU true (HU dfU) sourceCount initial).value = (stream HV true (HV dfV) sourceCount initial).value) := by
  have pair := native_material_segment_views70 s0 store publish0 x u v guard_added precheck_added
    c2width_added goodU_added goodV_added kU kV encU encV wU wV cU cV secU secV maskCount sourceCount
    beforeU afterU beforeV afterV segmentU_added segmentV_added offset_added overlap_added
  simpa only [streamCode_eval] using pair

#print axioms native_material_segment_results70
end PTOP.AspisPrivacyCertificate62
