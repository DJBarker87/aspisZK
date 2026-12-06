import AspisPrivacyCertificate63_70hr
import AspisPrivacyCertificate63_70hq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33

/-- Whole-chain physical alignment from matched ACTUAL attempt entries.
All predecessor material and sampler lengths are supplied internally. The one
ADDED entry-offset equality remains explicit; it is the retry-prefix obligation,
not an assumption of equal published-transcript offsets or answers. -/
theorem native_entered_chain_alignment70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (k : Fin 8) (pubU pubV : Publication) (targetU targetV : Store)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (reachedU_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val targetU)
    (reachedV_added : Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k.val targetV)
    (entryU_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val targetU) s0.publicInput)
    (entryV_added : MaterialEntry35 (nativeHash68 s0 store x v)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k.val targetV) s0.publicInput)
    (beforeU afterU beforeV afterV : List ((Occurrence33 × Bytes) × State))
    (segmentU_added : nativeHistory68 s0 store x u = beforeU ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (attempt33 (withCoins50 s0 (jointCoins62 u)) k.val targetU)).1 ++ afterU)
    (segmentV_added : nativeHistory68 s0 store x v = beforeV ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
        (attempt33 (withCoins50 s0 (jointCoins62 v)) k.val targetV)).1 ++ afterV)
    (entry_offset_added : beforeU.length = beforeV.length)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    ∀ t : Fin 115, ∃ (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧
      (nativeHistory68 s0 store x v)[i.val]? = some b ∧
      a.1.1 = (k.val,transcriptCoordinateX t.val) ∧ b.1.1 = (k.val,transcriptCoordinateX t.val) := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  let preU := (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k.val targetU)).1
  let preV := (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k.val targetV)).1
  have preSegmentU : nativeHistory68 s0 store x u = beforeU ++ preU ++
      ((eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k.val targetU)).1 ++ afterU) := by
    rw [labelled_attempt_reads36s] at segmentU_added
    simpa only [List.append_assoc] using segmentU_added
  have preSegmentV : nativeHistory68 s0 store x v = beforeV ++ preV ++
      ((eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k.val targetV)).1 ++ afterV) := by
    rw [labelled_attempt_reads36s] at segmentV_added
    simpa only [List.append_assoc] using segmentV_added
  have preCount := native_entered_prelude_length70 s0 store publish0 x u v guard_added precheck_added
    c2width_added goodU_added goodV_added k.val k.val targetU targetV entryU_added entryV_added
    beforeU _ beforeV _ preSegmentU preSegmentV entry_offset_added overlap_added
  change preU.length = preV.length at preCount
  have offset : (beforeU ++ preU).length = (beforeV ++ preV).length := by
    simp only [List.length_append,entry_offset_added,preCount]
  obtain ⟨targetA,reachedA,slotsU⟩ := native_published_chain_coordinate70 s0 store x u k pubU publishedU_added
  obtain ⟨targetB,reachedB,slotsV⟩ := native_published_chain_coordinate70 s0 store x v k pubV publishedV_added
  have targetsU : targetA = targetU := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 HU sU 8 0 store k.val targetA reachedA
    obtain ⟨n,hn,sn⟩ := reached_threaded35 HU sU 8 0 store k.val targetU reachedU_added
    have same : m = n := by omega
    rw [same] at sm
    exact sm.trans sn.symm
  have targetsV : targetB = targetV := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 HV sV 8 0 store k.val targetB reachedB
    obtain ⟨n,hn,sn⟩ := reached_threaded35 HV sV 8 0 store k.val targetV reachedV_added
    have same : m = n := by omega
    rw [same] at sm
    exact sm.trans sn.symm
  rw [targetsU] at slotsU
  rw [targetsV] at slotsV
  obtain ⟨_,a,_,_,slotU,_⟩ := slotsU ⟨0,by omega⟩
  obtain ⟨_,b,_,_,slotV,_⟩ := slotsV ⟨0,by omega⟩
  simp only [Fin.isValue,transcriptCoordinateX,if_true] at slotU slotV
  rw [← A40_eq] at slotU slotV
  have segmentU := native_attempt_postprelude_segment70 s0 store x u k.val targetU beforeU afterU segmentU_added
  have segmentV := native_attempt_postprelude_segment70 s0 store x v k.val targetV beforeV afterV segmentV_added
  let restU := markReads36s k.val .arithmetic 0 (nativeAfterBlock36s HU sU k.val targetU .arithmetic) ++
    markReads36s k.val .opening 0 (nativeAfterBlock36s HU sU k.val targetU .opening) ++ afterU
  let restV := markReads36s k.val .arithmetic 0 (nativeAfterBlock36s HV sV k.val targetV .arithmetic) ++
    markReads36s k.val .opening 0 (nativeAfterBlock36s HV sV k.val targetV .opening) ++ afterV
  have literalU : nativeHistory68 s0 store x u = (beforeU ++ preU) ++
      markReads36s k.val .prefixTranscript 0 (nativeAfterBlock36s HU sU k.val targetU .prefixTranscript) ++ restU := by
    simpa only [restU,List.append_assoc] using segmentU
  have literalV : nativeHistory68 s0 store x v = (beforeV ++ preV) ++
      markReads36s k.val .prefixTranscript 0 (nativeAfterBlock36s HV sV k.val targetV .prefixTranscript) ++ restV := by
    simpa only [restV,List.append_assoc] using segmentV
  have ia := marked_read_index70 _ (beforeU ++ preU) restU k.val .prefixTranscript 0 _ literalU _ (a.1.2,a.2) slotU
  have ib := marked_read_index70 _ (beforeV ++ preV) restV k.val .prefixTranscript 0 _ literalV _ (b.1.2,b.2) slotV
  rw [← offset] at ib
  have bound : (beforeU ++ preU).length + (A40-1) < 28423216 :=
    lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ia).1 (native_history_length69 s0 store x u)
  apply native_whole_chain_alignment70 s0 store x u v k pubU pubV publishedU_added publishedV_added
    ⟨0,by omega⟩ ⟨(beforeU ++ preU).length+(A40-1),bound⟩ _ _ ia ib
  · simp only [transcriptCoordinateX,if_true,A40_eq,Nat.zero_add]
  · simp only [transcriptCoordinateX,if_true,A40_eq,Nat.zero_add]

#print axioms native_entered_chain_alignment70
end PTOP.AspisPrivacyCertificate62
