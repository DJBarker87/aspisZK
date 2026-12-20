import E2EHarvestRichPositionFold
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.FinalRows AspisRefine.Join
def positionWord (parsed : Parsed) (j : Fin 22) (u : Fin 262144) : AspisWideTower.WideExact :=
  ((FoldedLeafCodec.decodeFolded (slice (opening parsed j.val) 672 128)).getD (fun _ => 0))
    (FoldedRecoveredWord.foldedSlot u)

theorem position_cells
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : Join.FoldContext proof p geometry openings)
    :
    ∀ j : Fin 22, ∀ k : Fin 4, FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings j.val)) k.val)) =
      some (positionWord parsed j (childIndex (parentIndex (n := 65536) (q j)) k)) := by
  intro j k
  let leaf := finalSecondLeaf (finalSecondRecord openings j.val)
  have eb := context_second_leaf_bytes D X pub proof H mpub parsed p g q i ctx geometry openings fc j
  have hlmodel := (AspisOneTx.opening_fields_summed _ _ ctx.2.1 j.val j.isLt).2.2.2.2.1
  have hl : leaf.val.length = 128 := by
    have he := congrArg List.length eb
    simpa only [codecModelBytes,List.length_map,hlmodel] using he
  have hc : canonical (codecModelBytes leaf) := by
    rw [eb]
    have hs := (Parser.parseSummed_some_iff _ _).mp ctx.2.1
    have h := (hs.2.1.2.2.2 j.val (List.mem_range.mpr j.isLt)).2
    simpa only [opening,hs.2.2.2] using h
  obtain ⟨f,hf⟩ := folded_decode_native leaf hl hc
  have childSlot : FoldedRecoveredWord.foldedSlot (childIndex (parentIndex (n := 65536) (q j)) k) = k := by
    apply Fin.ext
    simp only [FoldedRecoveredWord.foldedSlot,childIndex_val]
    have := k.isLt
    omega
  have ef : positionWord parsed j (childIndex (parentIndex (n := 65536) (q j)) k) = f k := by
    unfold positionWord
    rw [← eb,hf,Option.getD_some,childSlot]
  rw [ef]
  have hd := FoldedLeafCodec.decodeFolded_slot (codecModelBytes leaf) f hf k
  simpa only [leaf,codecModelBytes,finalMessageCell,Slice.from_val,List.slice,
    List.map_take,List.map_drop,Nat.add_sub_cancel_left] using hd

theorem position_rhs
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : Join.FoldContext proof p geometry openings)

    (sums : verifier.candidate.one_tx.FoldSums)
    (hsums : verifier.candidate.one_tx.fold_sums openings p.queries p.rho p.alpha g geometry .NONE = .ok (.Ok sums)) :
    CanonE sums.rhs2 ∧ absE sums.rhs2 =
      positionalRhs i.data q (positionWord parsed) (SelectedChallengeMap.rhoOf i.rho) := by
  have cr := context_rho_canonical D X pub proof H mpub parsed p g q i ctx
  have er := (Messages.context_saved_state_rho D X pub proof H mpub parsed p g q i ctx).2
  have geo := context_geometry Messages.DigFact_queryIdentity D X pub proof H mpub parsed p g q i ctx geometry openings fc
  have cells := position_cells D X pub proof H mpub parsed p g q i ctx
    geometry openings fc
  obtain ⟨_,view,hview⟩ := weights_context_readers D X pub proof H mpub parsed p g q i ctx
  obtain ⟨_,_,_,_,_,ea,_⟩ := Messages.DigFact_preparedAlignment D X pub proof H mpub parsed p g q i ctx view hview
  have ca := (weights_context_native_inputs D X pub proof H mpub parsed p g q i ctx).2.2
  have hlen : openings.val.length = 22*832 := by
    rw [FinalRows.fold_context_openings proof p geometry openings fc]
    have hl := AspisOneTx.parsedSummed_length _ _ ctx.2.1
    rw [(AspisOneTx.parseSummed_header _ _ ctx.2.1).2] at hl
    have hp : proof.val.length = 55815 := by simpa [codecModelBytes] using hl
    exact Parser.byteSlice_length _ _ _ (by omega)

  have result := positional_fold_rhs openings p.queries p.rho cr p.alpha g geometry .NONE q i.data (positionWord parsed)
    hlen geo cells (by simpa [Relation.arrayAt] using ca ⟨1,by scalar_tac⟩)
    (by simpa [Relation.arrayAt] using ea) sums hsums
  simpa only [er] using result


#print axioms position_rhs

end AspisE2E.PortH.G1.Labelled
