import AspisPrivacyCertificate63_70ho
import AspisPrivacyCertificate63_70hu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Synchronize the COMPLETE native material segment, including both rejection
streams at arbitrary symbolic counts and both salt forests. Only the entered material segment's physical
starting offset is ADDED; individual stream attachments and the second stream's
offset are supplied internally. This is a predecessor-length component of the
single transcript step, not a new transcript coordinate or family lemma. -/
theorem native_material_segment_length70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    (materialReadsAt36s (nativeHash68 s0 store x u) kU encU wU cU secU maskCount sourceCount).length =
      (materialReadsAt36s (nativeHash68 s0 store x v) kV encV wV cV secV maskCount sourceCount).length := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let mfU := (maskFrame cU secU.root).address
  let mfV := (maskFrame cV secV.root).address
  let dfU := (ExtraFrame.dSeed (HU (bindingFrame cU).address) (HU (sourceFrame cU secU.root).address)).address
  let dfV := (ExtraFrame.dSeed (HV (bindingFrame cV).address) (HV (sourceFrame cV secV.root).address)).address
  let maskU := eval HU (streamCode false (HU mfU) maskCount initial)
  let maskV := eval HV (streamCode false (HV mfV) maskCount initial)
  let sourceU := eval HU (streamCode true (HU dfU) sourceCount initial)
  let sourceV := eval HV (streamCode true (HV dfV) sourceCount initial)
  let headU := markReads36s kU .maskSeed 0 [(mfU,HU mfU)]
  let headV := markReads36s kV .maskSeed 0 [(mfV,HV mfV)]
  let middleU := markReads36s kU .sourceBinding 0
    [((sourceFrame cU secU.root).address,HU (sourceFrame cU secU.root).address),
     ((bindingFrame cU).address,HU (bindingFrame cU).address)] ++ markReads36s kU .dSeed 0 [(dfU,HU dfU)]
  let middleV := markReads36s kV .sourceBinding 0
    [((sourceFrame cV secV.root).address,HV (sourceFrame cV secV.root).address),
     ((bindingFrame cV).address,HV (bindingFrame cV).address)] ++ markReads36s kV .dSeed 0 [(dfV,HV dfV)]
  let saltsU := markReads36s kU .c1Salts 0 (eval HU (saltsCode cU secU.saltSeed 0x71 (List.range (2^18)))).1 ++
    markReads36s kU .c2Salts 0 (eval HU (saltsCode cU secU.saltSeed 0xf1 (List.range (2^18)))).1
  let saltsV := markReads36s kV .c1Salts 0 (eval HV (saltsCode cV secV.saltSeed 0x71 (List.range (2^18)))).1 ++
    markReads36s kV .c2Salts 0 (eval HV (saltsCode cV secV.saltSeed 0xf1 (List.range (2^18)))).1
  let suffixU := match maskU.2.value with
    | none => [] | some _ => middleU ++ markReads36s kU .dStream 0 sourceU.1 ++
      (match sourceU.2.value with | none => [] | some _ => saltsU)
  let suffixV := match maskV.2.value with
    | none => [] | some _ => middleV ++ markReads36s kV .dStream 0 sourceV.1 ++
      (match sourceV.2.value with | none => [] | some _ => saltsV)
  have shapeU : materialReadsAt36s HU kU encU wU cU secU maskCount sourceCount =
      headU ++ markReads36s kU .maskStream 0 maskU.1 ++ suffixU := by
    have layout := material_option_segment_layout70 kU
      [(mfU,HU mfU)] maskU.1
      [((sourceFrame cU secU.root).address,HU (sourceFrame cU secU.root).address),
       ((bindingFrame cU).address,HU (bindingFrame cU).address)]
      [(dfU,HU dfU)] sourceU.1
      (eval HU (saltsCode cU secU.saltSeed 0x71 (List.range (2^18)))).1
      (eval HU (saltsCode cU secU.saltSeed 0xf1 (List.range (2^18)))).1
      maskU.2.value sourceU.2.value
    cases hm : maskU.2.value <;> cases hd : sourceU.2.value <;>
      simpa only [materialReadsAt36s,headU,suffixU,middleU,saltsU,
        hm,hd,maskU,sourceU,dfU,mfU,List.append_assoc] using layout
  have shapeV : materialReadsAt36s HV kV encV wV cV secV maskCount sourceCount =
      headV ++ markReads36s kV .maskStream 0 maskV.1 ++ suffixV := by
    have layout := material_option_segment_layout70 kV
      [(mfV,HV mfV)] maskV.1
      [((sourceFrame cV secV.root).address,HV (sourceFrame cV secV.root).address),
       ((bindingFrame cV).address,HV (bindingFrame cV).address)]
      [(dfV,HV dfV)] sourceV.1
      (eval HV (saltsCode cV secV.saltSeed 0x71 (List.range (2^18)))).1
      (eval HV (saltsCode cV secV.saltSeed 0xf1 (List.range (2^18)))).1
      maskV.2.value sourceV.2.value
    cases hm : maskV.2.value <;> cases hd : sourceV.2.value <;>
      simpa only [materialReadsAt36s,headV,suffixV,middleV,saltsV,
        hm,hd,maskV,sourceV,dfV,mfV,List.append_assoc] using layout
  have maskSegmentU : nativeHistory68 s0 store x u = (beforeU ++ headU) ++
      markReads36s kU .maskStream 0 maskU.1 ++ (suffixU ++ afterU) := by
    rw [shapeU] at segmentU_added
    simpa only [List.append_assoc] using segmentU_added
  have maskSegmentV : nativeHistory68 s0 store x v = (beforeV ++ headV) ++
      markReads36s kV .maskStream 0 maskV.1 ++ (suffixV ++ afterV) := by
    rw [shapeV] at segmentV_added
    simpa only [List.append_assoc] using segmentV_added
  have headCount : headU.length = headV.length := by
    simp only [headU,headV,mark_reads_length36s,List.length_cons,List.length_nil]
  have maskPair := native_stream_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    goodU_added goodV_added false false (HU mfU) (HV mfV) maskCount initial
    (beforeU ++ headU) (suffixU ++ afterU) (beforeV ++ headV) (suffixV ++ afterV)
    kU kV .maskStream .maskStream 0 0 (Or.inl rfl) (Or.inl rfl) maskSegmentU maskSegmentV
    (by simp only [List.length_append,offset_added,headCount]) overlap_added
  have maskCount : maskU.1.length = maskV.1.length := by
    have lengths := congrArg List.length maskPair.2
    simpa only [List.length_map] using lengths
  have maskValue : maskU.2.value = maskV.2.value := congrArg Prod.fst maskPair.1
  have suffixCount : suffixU.length = suffixV.length := by
    cases mu : maskU.2.value with
    | none => simp only [suffixU,suffixV,mu,← maskValue]
    | some ms =>
      have mv : maskV.2.value = some ms := maskValue.symm.trans mu
      have suffixShapeU : suffixU = middleU ++ markReads36s kU .dStream 0 sourceU.1 ++
          (match sourceU.2.value with | none => [] | some _ => saltsU) := by simp only [suffixU,mu]
      have suffixShapeV : suffixV = middleV ++ markReads36s kV .dStream 0 sourceV.1 ++
          (match sourceV.2.value with | none => [] | some _ => saltsV) := by simp only [suffixV,mv]
      let preU := beforeU ++ headU ++ markReads36s kU .maskStream 0 maskU.1 ++ middleU
      let preV := beforeV ++ headV ++ markReads36s kV .maskStream 0 maskV.1 ++ middleV
      let postU := (match sourceU.2.value with | none => [] | some _ => saltsU) ++ afterU
      let postV := (match sourceV.2.value with | none => [] | some _ => saltsV) ++ afterV
      have sourceSegmentU : nativeHistory68 s0 store x u = preU ++ markReads36s kU .dStream 0 sourceU.1 ++ postU := by
        rw [shapeU,suffixShapeU] at segmentU_added
        simpa only [preU,postU,List.append_assoc] using segmentU_added
      have sourceSegmentV : nativeHistory68 s0 store x v = preV ++ markReads36s kV .dStream 0 sourceV.1 ++ postV := by
        rw [shapeV,suffixShapeV] at segmentV_added
        simpa only [preV,postV,List.append_assoc] using segmentV_added
      have middleCount : middleU.length = middleV.length := by
        simp only [middleU,middleV,List.length_append,mark_reads_length36s,List.length_cons,List.length_nil]
      have preCount : preU.length = preV.length := by
        simp only [preU,preV,List.length_append,mark_reads_length36s,offset_added,headCount,maskCount,middleCount]
      have sourcePair := native_stream_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
        goodU_added goodV_added true true (HU dfU) (HV dfV) sourceCount initial
        preU postU preV postV kU kV .dStream .dStream 0 0 (Or.inr rfl) (Or.inr rfl)
        sourceSegmentU sourceSegmentV preCount overlap_added
      have sourceCount : sourceU.1.length = sourceV.1.length := by
        have lengths := congrArg List.length sourcePair.2
        simpa only [List.length_map] using lengths
      have sourceValue : sourceU.2.value = sourceV.2.value := congrArg Prod.fst sourcePair.1
      have saltCount : saltsU.length = saltsV.length := by
        simp only [saltsU,saltsV,List.length_append,mark_reads_length36s,salts_native_length36s]
      rw [suffixShapeU,suffixShapeV]
      simp only [List.length_append,mark_reads_length36s,middleCount,sourceCount,← sourceValue]
      cases sourceU.2.value <;> simp only [List.length_nil,saltCount]
  rw [shapeU,shapeV]
  simp only [List.length_append,mark_reads_length36s,headCount,maskCount,suffixCount]

#print axioms native_material_segment_length70
end PTOP.AspisPrivacyCertificate62
