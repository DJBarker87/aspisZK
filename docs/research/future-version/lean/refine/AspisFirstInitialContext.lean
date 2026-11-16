import AspisFirstContextScans
import AspisFirstContextWord
import AspisFirstMixedDecode
import AspisCollisionConsistency

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
open AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

/-- The physical initial lanes are Context's W. Authentication and the single
LeafDupColl exclusion identify repeated occurrences for both initial trees. -/
theorem first_initial_context
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings) (hlen : 18304 ≤ openings.val.length)
    (authenticated : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q) :
    FirstInitialRepresentation openings hlen q i.data := by
  intro j l s
  let base := firstQuery480 openings j (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)
  let ext := firstQuery608 openings j (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)
  let b := codecModelBytes (Array.to_slice ext)
  have hb : b.length = 608 := by simp [b,codecModelBytes]
  have hc := first_context_prefix_canonical D X pub proof H mpub parsed p g q i ctx geometry openings fc hlen j
  obtain ⟨_,_,mb,me⟩ := first_native_initial_cells openings hlen j hc
  have eb : codecModelBytes (Array.to_slice base) = b.take 480 := by
    simp only [base,ext,b,firstQuery480,firstQuery608,Array.to_slice,Array.from_val,
      codecModelBytes,Parser.byteSlice,Slice.from_val,List.map_take,List.map_drop,
      List.take_take,Nat.min_eq_left (by decide : 480 ≤ 608)]
  have bb (a : Fin 26) (t : Fin 4) :
      codecModelBytes (Array.to_slice (firstBaseBytes4 base (120*t.val+4*a.val))) =
        slice b (120*t.val+4*a.val) 4 := by
    rw [first_base_bytes_slice _ _ (by have := a.isLt;have := t.isLt;omega)]
    have ee : codecModelBytes (Parser.byteSlice (Array.to_slice base) (120*t.val+4*a.val) 4) =
        slice (codecModelBytes (Array.to_slice base)) (120*t.val+4*a.val) 4 := by
      simp only [codecModelBytes,Parser.byteSlice,Slice.from_val,slice,List.map_take,List.map_drop]
    rw [ee,eb]
    change slice (slice b 0 480) _ _ = _
    rw [Parser.slice_slice _ _ _ _ _ (by have := a.isLt;have := t.isLt;omega),Nat.zero_add]
  have ee (w : Fin 3) (t : Fin 4) :
      codecModelBytes (firstRawBytes ext (firstExtensionOffset w.val t.val)) =
        slice b (firstExtensionOffset w.val t.val) 16 := by
    have bound : firstExtensionOffset w.val t.val+16 ≤ 608 := by
      unfold firstExtensionOffset
      split <;> have := w.isLt <;> have := t.isLt <;> omega
    rw [first_raw_bytes_slice _ _ bound]
    simp only [b,codecModelBytes,Parser.byteSlice,Slice.from_val,slice,List.map_take,List.map_drop]
  let fb : Fin 26 → Fin 4 → M31Exact := fun a t => ((firstBaseLaneWord base a t).val : M31Exact)
  let fe : Fin 3 → Fin 4 → QM31Exact := fun w t => absQM31 (firstExtensionK ext w.val t)
  have mb' : ∀ a t, ExactLeafFieldCodec.decodeM31 (slice b (120*t.val+4*a.val) 4) = some (fb a t) := by
    intro a t
    rw [← bb a t]
    exact mb a t
  have me' : ∀ w t, ExactLeafFieldCodec.decodeQM31 (slice b (firstExtensionOffset w.val t.val) 16) = some (fe w t) := by
    intro w t
    rw [← ee w t]
    exact me w t
  obtain ⟨dc1,dc2⟩ := first_mixed_decode b hb fb fe mb' me'
  have record := first_context_record_bytes D X pub proof H mpub parsed p g q i ctx geometry openings fc j
  have be : b = (opening parsed j.val).take 608 := by
    exact (first_prefix608_bytes openings hlen j).trans (congrArg (List.take 608) record)
  have accepted0 : (eval H (AspisOneTx.verifyMerged parsed q 0)).2 = true :=
    AspisOneTx.short_accepted H _ authenticated _ (AspisOneTx.merged_member parsed q 0 (by decide))
  have accepted1 : (eval H (AspisOneTx.verifyMerged parsed q 1)).2 = true :=
    AspisOneTx.short_accepted H _ authenticated _ (AspisOneTx.merged_member parsed q 1 (by decide))
  have packed0 := Collision.packed_at_occurrence H (codecModelBytes proof) parsed ctx.2.1 q
    ⟨0,by decide⟩ j accepted0 clean
  have packed1 := Collision.packed_at_occurrence H (codecModelBytes proof) parsed ctx.2.1 q
    ⟨1,by decide⟩ j accepted1 clean
  have p0 : packed parsed q 0 (q j).val = some (b.take 480) := by
    simpa [index,be,OraclePortPackedChoiceC4.payload,ite_true,
      Nat.mod_eq_of_lt j.isLt,List.take_take,Nat.min_eq_left (by decide : 480 ≤ 608)] using packed0
  have p1 : packed parsed q 1 (q j).val = some (slice b 480 128) := by
    have sliceEq : slice b 480 128 = slice (opening parsed j.val) 480 128 := by
      rw [be]
      change slice (slice _ 0 608) 480 128 = _
      rw [Parser.slice_slice _ _ _ _ _ (by decide),Nat.zero_add]
      rfl
    simpa [index,OraclePortPackedChoiceC4.payload,ite_true,
      Nat.mod_eq_of_lt j.isLt,sliceEq] using packed1
  have leaf : TypedRecoveredWords.queryLeaf (AspisV5ComponentCConcreteFoldLinearity.childIndex (q j) s) = q j := by
    apply Fin.ext
    simp only [TypedRecoveredWords.queryLeaf,AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
    have := s.isLt
    omega
  have slot : TypedRecoveredWords.querySlot (AspisV5ComponentCConcreteFoldLinearity.childIndex (q j) s) = s := by
    apply Fin.ext
    simp only [TypedRecoveredWords.querySlot,AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
    have := s.isLt
    omega
  rw [first_context_word D X pub proof H mpub parsed p g q i ctx]
  simp only [TypedRecoveredWords.word,TypedRecoveredWords.c1Value,TypedRecoveredWords.c2Value,
    TypedRecoveredWords.decodeC1At,TypedRecoveredWords.decodeC2At,leaf,p0,p1,
    Option.bind_some,dc1,dc2,Option.getD_some,slot]
  by_cases hl : l.val < 26
  · simp only [firstPhysicalWord,hl,_root_.dite_true]
    rfl
  · have hcases : l.val = 26 ∨ l.val = 27 ∨ l.val = 28 := by have := l.isLt;omega
    rcases hcases with he | he | he <;>
      simp [firstPhysicalWord,he,fe,fb,base,ext]

#print axioms first_initial_context
end AspisRefine.Join
end
