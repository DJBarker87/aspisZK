import AspisPrivacyCertificate63_70kp
import AspisPrivacyCertificate63_70ec
import AspisPrivacyCertificate63_70iu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeArithmetic27P PTOP.ComposeFactor38P PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic25P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] guarded33 sim62 stream

/-- Original successful material ends in its two literal salt blocks. -/
theorem material_salt_tail70 (H : Hash) (k : Nat) (enc : Encoder480) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (raw : Ready)
    (accepted_added : (material H (eraseEncoder enc) w ctx sec store).outcome = .Accepted raw) :
    ∃ before, materialReads36s H k enc w ctx sec = before ++
      markReads36s k .c1Salts 0 (eval H (saltsCode ctx sec.saltSeed 0x71 (List.range (2^18)))).1 ++
      markReads36s k .c2Salts 0 (eval H (saltsCode ctx sec.saltSeed 0xf1 (List.range (2^18)))).1 := by
  have streams := material_accepted25 H (eraseEncoder enc) w ctx sec store raw accepted_added
  simp only [maskSeedOf17,dSeedOf17,answer] at streams
  unfold materialReads36s materialReadsAt36s materialOptionReads36s
  simp only [streamCode_eval,streams.1,streams.2.1]
  refine ⟨markReads36s k .maskSeed 0 [((maskFrame ctx sec.root).address,H (maskFrame ctx sec.root).address)] ++
    markReads36s k .maskStream 0 (eval H (streamCode false (H (maskFrame ctx sec.root).address) 21375 initial)).1 ++
    markReads36s k .sourceBinding 0 [((sourceFrame ctx sec.root).address,H (sourceFrame ctx sec.root).address),
      ((bindingFrame ctx).address,H (bindingFrame ctx).address)] ++
    markReads36s k .dSeed 0 [((ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address,
      H (ExtraFrame.dSeed (H (bindingFrame ctx).address) (H (sourceFrame ctx sec.root).address)).address)] ++
    markReads36s k .dStream 0 (eval H (streamCode true (H (ExtraFrame.dSeed (H (bindingFrame ctx).address)
      (H (sourceFrame ctx sec.root).address)).address) 4096 initial)).1,?_⟩
  simp only [streamCode_eval,List.append_assoc]

theorem native_material_salt_alignment70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (kU kV : Nat) (encU encV : Encoder480) (wU wV : Witness) (cU cV : Context) (secU secV : Secrets) 
    (beforeU afterU beforeV afterV : List ((Occurrence33 × Bytes) × State))
    (segmentU_added : nativeHistory68 s0 store x u = beforeU ++
      materialReadsAt36s (nativeHash68 s0 store x u) kU encU wU cU secU 21375 4096 ++ afterU)
    (segmentV_added : nativeHistory68 s0 store x v = beforeV ++
      materialReadsAt36s (nativeHash68 s0 store x v) kV encV wV cV secV 21375 4096 ++ afterV)
    (offset_added : beforeU.length = beforeV.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (storeU storeV : Store) (rawU rawV : Ready)
    (acceptedU_added : (material (nativeHash68 s0 store x u) (eraseEncoder encU) wU cU secU storeU).outcome = .Accepted rawU)
    (acceptedV_added : (material (nativeHash68 s0 store x v) (eraseEncoder encV) wV cV secV storeV).outcome = .Accepted rawV)
    (second : Bool) (ordinal : Nat) (a b : Bytes × State)
    (slotU_added : (eval (nativeHash68 s0 store x u) (saltsCode cU secU.saltSeed (if second then 0xf1 else 0x71) (List.range (2^18)))).1[ordinal]? = some a)
    (slotV_added : (eval (nativeHash68 s0 store x v) (saltsCode cV secV.saltSeed (if second then 0xf1 else 0x71) (List.range (2^18)))).1[ordinal]? = some b) :
    ∃ i : Fin 28427056,
      (nativeHistory68 s0 store x u)[i.val]? = some (((kU,if second then Block33.c2Salts else .c1Salts,ordinal),a.1),a.2) ∧
      (nativeHistory68 s0 store x v)[i.val]? = some (((kV,if second then Block33.c2Salts else .c1Salts,ordinal),b.1),b.2) := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  obtain ⟨prefixU,tailU⟩ := material_salt_tail70 HU kU encU wU cU secU storeU rawU acceptedU_added
  obtain ⟨prefixV,tailV⟩ := material_salt_tail70 HV kV encV wV cV secV storeV rawV acceptedV_added
  have length := native_material_segment_length70 s0 store publish0 x u v guard_added precheck_added c2width_added
    goodU_added goodV_added kU kV encU encV wU wV cU cV secU secV 21375 4096
    beforeU afterU beforeV afterV segmentU_added segmentV_added offset_added overlap_added
  change (materialReads36s HU kU encU wU cU secU).length = (materialReads36s HV kV encV wV cV secV).length at length
  rw [tailU,tailV] at length
  simp only [List.length_append,mark_reads_length36s,salts_native_length36s] at length
  have prefixCount : prefixU.length = prefixV.length := by omega
  change nativeHistory68 s0 store x u = beforeU ++ materialReads36s HU kU encU wU cU secU ++ afterU at segmentU_added
  change nativeHistory68 s0 store x v = beforeV ++ materialReads36s HV kV encV wV cV secV ++ afterV at segmentV_added
  rw [tailU] at segmentU_added
  rw [tailV] at segmentV_added
  cases second with
  | false =>
    have su : nativeHistory68 s0 store x u = (beforeU ++ prefixU) ++ markReads36s kU .c1Salts 0
        (eval HU (saltsCode cU secU.saltSeed 0x71 (List.range (2^18)))).1 ++
        (markReads36s kU .c2Salts 0 (eval HU (saltsCode cU secU.saltSeed 0xf1 (List.range (2^18)))).1 ++ afterU) := by
      simpa only [List.append_assoc] using segmentU_added
    have sv : nativeHistory68 s0 store x v = (beforeV ++ prefixV) ++ markReads36s kV .c1Salts 0
        (eval HV (saltsCode cV secV.saltSeed 0x71 (List.range (2^18)))).1 ++
        (markReads36s kV .c2Salts 0 (eval HV (saltsCode cV secV.saltSeed 0xf1 (List.range (2^18)))).1 ++ afterV) := by
      simpa only [List.append_assoc] using segmentV_added
    have ha := marked_read_index70 _ _ _ _ _ _ _ su ordinal a slotU_added
    have hb := marked_read_index70 _ _ _ _ _ _ _ sv ordinal b slotV_added
    simp only [Nat.zero_add,List.length_append,offset_added,prefixCount] at ha hb
    exact ⟨⟨_,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 (native_history_length69 s0 store x u)⟩,ha,hb⟩
  | true =>
    have su : nativeHistory68 s0 store x u = (beforeU ++ prefixU ++ markReads36s kU .c1Salts 0
        (eval HU (saltsCode cU secU.saltSeed 0x71 (List.range (2^18)))).1) ++ markReads36s kU .c2Salts 0
        (eval HU (saltsCode cU secU.saltSeed 0xf1 (List.range (2^18)))).1 ++ afterU := by
      simpa only [List.append_assoc] using segmentU_added
    have sv : nativeHistory68 s0 store x v = (beforeV ++ prefixV ++ markReads36s kV .c1Salts 0
        (eval HV (saltsCode cV secV.saltSeed 0x71 (List.range (2^18)))).1) ++ markReads36s kV .c2Salts 0
        (eval HV (saltsCode cV secV.saltSeed 0xf1 (List.range (2^18)))).1 ++ afterV := by
      simpa only [List.append_assoc] using segmentV_added
    have ha := marked_read_index70 _ _ _ _ _ _ _ su ordinal a slotU_added
    have hb := marked_read_index70 _ _ _ _ _ _ _ sv ordinal b slotV_added
    simp only [Nat.zero_add,List.length_append,mark_reads_length36s,salts_native_length36s,offset_added,prefixCount] at ha hb
    exact ⟨⟨_,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 (native_history_length69 s0 store x u)⟩,ha,hb⟩

#print axioms material_salt_tail70
#print axioms native_material_salt_alignment70
end PTOP.AspisPrivacyCertificate62
