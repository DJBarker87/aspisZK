import AspisRR257RowUnion
import AspisRR263Selected
import AspisRR263Collision
import AspisRR265Table
import AspisRR260Checks

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round266
open FS FS2 R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4 RawRecordedOracleExtractionMassBin
open AspisR33 AspisR33.FailureBound
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
  AspisR33.ChargePrefix.charged OraclePortStoredAdmissionC4.canon

/-- Attach the selected accepted block to its pointwise replay, classifier table,
and bank bound. The replay is constructed from the observed execution. -/
theorem selected_block_table_bank {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧ GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      let P := AspisRR.Round263.replay before inp
      ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (before.length+1111)
        ((before ++ V) ++ post.flatMap KBlk.log, ()) →
      failureMass (eval H (expE D P)) ≤
        indicator (GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
          (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P)))) + 1/(2:ℚ)^126 ∧
      (GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
          (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P))) →
       ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
        (∃ (j : Nat), (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,H a)) ∧
        ∃ T : Table Bytes State, (∀ b z, T b = some z → (b,z) ∈ before ++ V) ∧
          AspisRows40.FinalStarts.decFinal a T ≠ none) := by
  obtain ⟨bs, lg, _, _, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, good, ?_⟩
  intro pre post L V inp eq before P hc
  have full : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
    rw [lg, eq]
    simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  have hp : eval H P = (before, inp) := by
    apply AspisRR.Round263.replay_eval
    intro a u mem
    have cons := FS.eval_consistent H (erase (genNK tape C D))
    rw [← run_projection H (genNK tape C D), full] at cons
    exact cons (a,u) (List.mem_append_left _ mem)
  have hq : ∀ H', (eval H' P).1.length ≤ before.length := by
    intro H'
    simp [P, AspisRR.Round263.replay, eval_bind, AspisRR.RoundSalt3.readList_eval, eval]
  have hv0 := good_sub_splitK tape D H pre post L inp true V 0 (by rw [← eq]; exact good)
  have hv : (eval H (HitMass.verifier D dV_aspisR33 inp)).1 = V := (congrArg Prod.fst hv0).symm
  have ha : (eval H (expE D P)).2.2 = true := by
    rw [(AspisRR.Round263.exp_of_eval D P H before inp hp).2]
    exact (congrArg Prod.snd hv0).symm
  have hcoll := AspisRR.Round263.selected_collision_exclusion D P H before V
    (post.flatMap KBlk.log) inp before.length hp hv hc
  exact ⟨AspisRR.Round260.accepted_failure_le_aspis_hit_add_bank D P before.length hq H ha hcoll,
    fun hit => AspisRR.Round265.classifier_selected_table D P before.length hq H before V inp hp hv ha hcoll hit⟩

#print axioms selected_block_table_bank
end AspisRR.Round266
end

-- Canonical selected-prefix attachment.
