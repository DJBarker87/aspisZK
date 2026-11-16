import AspisCollisionConsistency
import AspisJoinInterfaceOC
import AspisSecondContextCells
import AspisFirstBatchModel

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

/-- The authenticated tree-2 reader supplies every physical right slot, including
repeated parents. No uniqueness of query parents is required. -/
theorem first_selected_context
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings)
    (authenticated : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true)
    (clean : ¬ Collision.LeafDupColl H parsed q)
    (hq : ∀ j : Fin 22, (p.queries.val[j.val]'(by simp)).val = (q j).val) :
    (∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832)) ∧
      FirstSelectedRepresentation openings p.queries q i.data := by
  have consistent : secondPayloadConsistent parsed q := by
    intro a b same
    have accepted2 : (eval H (AspisOneTx.verifyMerged parsed q 2)).2 = true :=
      AspisOneTx.short_accepted H _ authenticated _ (AspisOneTx.merged_member parsed q 2 (by decide))
    have he := Collision.merged_duplicate_payload H (codecModelBytes proof) parsed ctx.2.1 q
      ⟨2,by decide⟩ a b accepted2 clean
      (by simpa only [index,ite_true,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using same)
    simpa only [OraclePortPackedChoiceC4.payload,show ¬(2:Nat)=0 by decide,
      show ¬(2:Nat)=1 by decide,ite_false] using he
  have cells := FinalRows.context_second_cells D X pub proof H mpub parsed p g q i ctx
    geometry openings fc
    consistent
  have hd (j : Fin 22) (k : Fin 4) : FoldedLeafCodec.decodeWide
      (codecModelBytes (Relation.fieldChunk
        (Parser.byteSlice (Parser.byteSlice openings (j.val*832) 832) 672 128) k.val)) =
      some (i.data.V (childIndex (parentIndex (n := 65536) (q j)) k)) := by
    simpa only [finalMessageCell,finalSecondLeaf,finalSecondRecord,
      Relation.fieldChunk,Parser.byteSlice,Slice.from_val,List.slice,Nat.add_mul,Nat.one_mul,
      Nat.add_sub_cancel_left,Nat.reduceSub] using cells j k
  constructor
  · intro j k
    exact ⟨_,hd j k⟩
  · intro j
    let k : Fin 4 := ⟨(p.queries.val[j.val]'(by simp)).val%4,Nat.mod_lt _ (by decide)⟩
    have same : childIndex (parentIndex (n := 65536) (q j)) k = q j := by
      apply Fin.ext
      simp only [childIndex_val,parentIndex,k,hq]
      omega
    change (FoldedLeafCodec.decodeWide _).getD 0 = _
    rw [hd j k,Option.getD_some,same]

#print axioms first_selected_context
end AspisRefine.Join
end
