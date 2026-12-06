import AspisPrivacyCertificate63_70hp

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Entered native preludes synchronize their COMPLETE physical lengths from
one matched attempt-entry offset. Material entry is the original source receipt;
all stream offsets and attachments are constructed inside this proof. No
post-prelude, output-equality or selected-answer premise occurs. -/
theorem native_entered_prelude_length70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (kU kV : Nat) (targetU targetV : Store)
    (entryU_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data kU targetU) s0.publicInput)
    (entryV_added : MaterialEntry35 (nativeHash68 s0 store x v)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data kV targetV) s0.publicInput)
    (beforeU afterU beforeV afterV : List ((Occurrence33 × Bytes) × State))
    (segmentU_added : nativeHistory68 s0 store x u = beforeU ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) kU targetU)).1 ++ afterU)
    (segmentV_added : nativeHistory68 s0 store x v = beforeV ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
        (labelledPrelude36s (withCoins50 s0 (jointCoins62 v)) kV targetV)).1 ++ afterV)
    (offset_added : beforeU.length = beforeV.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) kU targetU)).1.length =
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (labelledPrelude36s (withCoins50 s0 (jointCoins62 v)) kV targetV)).1.length := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  let dU := attemptData7 (backbone21 sU).data kU targetU
  let dV := attemptData7 (backbone21 sV).data kV targetV
  let ctxU := entryContext35 HU dU s0.publicInput entryU_added
  let ctxV := entryContext35 HV dV s0.publicInput entryV_added
  let headU : List ((Occurrence33 × Bytes) × State) :=
    [(((kU,Block33.statement,0),s0.publicInput.pubBytes),HU s0.publicInput.pubBytes),
     (((kU,Block33.precommit,0),(ExtraFrame.precommit s0.publicInput.pubBytes dU.variant
       (HU s0.publicInput.pubBytes) entryU_added.sec.nonce).address),
       HU (ExtraFrame.precommit s0.publicInput.pubBytes dU.variant
         (HU s0.publicInput.pubBytes) entryU_added.sec.nonce).address)]
  let headV : List ((Occurrence33 × Bytes) × State) :=
    [(((kV,Block33.statement,0),s0.publicInput.pubBytes),HV s0.publicInput.pubBytes),
     (((kV,Block33.precommit,0),(ExtraFrame.precommit s0.publicInput.pubBytes dV.variant
       (HV s0.publicInput.pubBytes) entryV_added.sec.nonce).address),
       HV (ExtraFrame.precommit s0.publicInput.pubBytes dV.variant
         (HV s0.publicInput.pubBytes) entryV_added.sec.nonce).address)]
  have shapeU : (eval (nativeLabelHash36s HU) (labelledPrelude36s sU kU targetU)).1 =
      headU ++ materialReads36s HU kU dU.encoder dU.witness ctxU entryU_added.sec := by
    have reserved := entryU_added.reservation
    change reserve (HU sU.publicInput.pubBytes) entryU_added.sec.nonce
      (attemptData7 (backbone21 sU).data kU targetU).store = some entryU_added.nextStore at reserved
    rw [labelledPrelude36s,labelled_prelude_reads36s,entryU_added.secrets]
    dsimp only
    rw [reserved]
    simpa only [labelled_material_reads36s,ctxU,entry_context_values36s,headU,dU,sU,
      (withCoins_public50 s0 (jointCoins62 u)).1]
  have shapeV : (eval (nativeLabelHash36s HV) (labelledPrelude36s sV kV targetV)).1 =
      headV ++ materialReads36s HV kV dV.encoder dV.witness ctxV entryV_added.sec := by
    have reserved := entryV_added.reservation
    change reserve (HV sV.publicInput.pubBytes) entryV_added.sec.nonce
      (attemptData7 (backbone21 sV).data kV targetV).store = some entryV_added.nextStore at reserved
    rw [labelledPrelude36s,labelled_prelude_reads36s,entryV_added.secrets]
    dsimp only
    rw [reserved]
    simpa only [labelled_material_reads36s,ctxV,entry_context_values36s,headV,dV,sV,
      (withCoins_public50 s0 (jointCoins62 v)).1]
  have materialU : nativeHistory68 s0 store x u = (beforeU ++ headU) ++
      materialReads36s HU kU dU.encoder dU.witness ctxU entryU_added.sec ++ afterU := by
    rw [shapeU] at segmentU_added
    simpa only [List.append_assoc] using segmentU_added
  have materialV : nativeHistory68 s0 store x v = (beforeV ++ headV) ++
      materialReads36s HV kV dV.encoder dV.witness ctxV entryV_added.sec ++ afterV := by
    rw [shapeV] at segmentV_added
    simpa only [List.append_assoc] using segmentV_added
  have materialCount := native_material_segment_length70 s0 store publish0 x u v guard_added precheck_added
    c2width_added goodU_added goodV_added kU kV dU.encoder dV.encoder dU.witness dV.witness ctxU ctxV
    entryU_added.sec entryV_added.sec 21375 4096 (beforeU ++ headU) afterU (beforeV ++ headV) afterV materialU materialV
    (by simp only [List.length_append,headU,headV,List.length_cons,List.length_nil,offset_added]) overlap_added
  change (materialReads36s HU kU dU.encoder dU.witness ctxU entryU_added.sec).length =
    (materialReads36s HV kV dV.encoder dV.witness ctxV entryV_added.sec).length at materialCount
  rw [shapeU,shapeV]
  simp only [List.length_append,headU,headV,List.length_cons,List.length_nil,materialCount]

#print axioms native_entered_prelude_length70
end PTOP.AspisPrivacyCertificate62
