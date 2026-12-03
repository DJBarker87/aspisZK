import AspisBlitzRustNV1Public
import AspisBlitzRustBadCircle

/-! Step 5 (JOB nonvac): `¬ Bad` and `¬ CirclePointsCoincide` for `nvInput d n0 n1 n2`
at `HonestCausalSchedule.H`.
1. `nv_not_bad`: `HonestMergedOrder.queries = fun i => 4*i` is strictly increasing, so
   `index queries kind` is injective on all three Merkle trees, ruling out `LeafDupColl`.
2. `nv_not_circlePointsCoincide`: at `HonestCausalSchedule.H`, rows 25 and 26 both
   squeeze `0`, yielding `circleFallback0 ≠ circleFallback1`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open AspisRefine AspisRefine.Stage2 AspisRefine.Join
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortStoredDecisionDraftC4 OraclePortStoredExperimentC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames FS FS2
open HonestAcceptedWitnessData HonestCausalSchedule
attribute [local instance] Classical.propDecidable
attribute [local irreducible] HonestFrozenRoots.roots

/-- Step 5a: `¬ Bad` holds at `HonestCausalSchedule.H` because `HonestMergedOrder.queries = 4*i`
is strictly increasing (hence injective on all 3 Merkle trees, ruling out `LeafDupColl`). -/
theorem nv_not_bad
    (D : LiteralByteProtocol.Decoder) (d : HonestSpend.Data) (c : EntryContext)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    ¬ Bad D (AspisRows40.Protocol.protocol D).extract c H (nvInput d n0 n1 n2) := by
  let E := (AspisRows40.Protocol.protocol D).extract
  let p := nvStored d n0 n1 n2
  rintro ⟨parsed, q, hp, hq, hdup⟩
  have ep : parsed = p := Option.some.inj (hp.symm.trans (nv_parseSummed d n0 n1 n2))
  subst ep
  have htr : Messages.transcript D E (nvPublic d) p.wire p H 40 =
      LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) p.wire H (nvPublic d)
        (HonestAcceptedWitnessData.proof d n0 n1 n2) 40) := by
    have h1 := Stage2.transcript_off33 D E p.wire H (nvPublic d) (nvProof d n0 n1 n2)
      (Messages.msgsOf D E (nvPublic d) p.wire p H)
      (fun j hj => by
        rw [Messages.msgsOf_off33 D E (nvPublic d) p.wire p H j hj]
        exact nv_proof_erase_eq_baseMsgs d n0 n1 n2 j hj) 40
    have h2 : AspisR33.transcriptR33 (AspisR33.pr D) p.wire H (nvPublic d) (nvProof d n0 n1 n2) 40 =
        AspisR33.transcriptR33 (AspisR33.pr D) p.wire H (nvPublic d)
          (HonestAcceptedWitnessData.proof d n0 n1 n2) 40 :=
      nv_transcript_pr_eq_of_lt D p.wire H (nvPublic d) (nvProof d n0 n1 n2)
        (HonestAcceptedWitnessData.proof d n0 n1 n2) 40 (fun k hk => by simp only [nvProof, ite_eq_left hk])
    rw [← h2]
    exact h1.symm
  change queries (AspisOneTx.take33 (Messages.transcript D E (nvPublic d) p.wire p H 40)) = some q at hq
  rw [htr] at hq
  have eqq : q = HonestMergedOrder.queries :=
    Option.some.inj (hq.symm.trans (nv_queries_of_erased D d n0 n1 n2))
  subst eqq
  obtain ⟨kind, i, j, hidx, hne, _⟩ := hdup
  rw [HonestMergedOrder.index_read kind.val i.val i.isLt,
      HonestMergedOrder.index_read kind.val j.val j.isLt] at hidx
  have hij : i.val = j.val := by split_ifs at hidx <;> omega
  exact hne (by rw [hij])

private theorem causalBlock_zero_of_row (pub : LiteralTranscript.Public) (b : Bytes)
    (parsed : Parsed) (r : Nat) (hr : r = 25 ∨ r = 26) :
    Messages.causalBlock H pub b parsed r = 0 := by
  unfold Messages.causalBlock
  have hval : (RawTranscriptFrameBytes.label r).val = 160 + r := by
    rcases hr with rfl | rfl <;> simp only [RawTranscriptFrameBytes.label, Fin.val_mk]
  have hne255 : RawTranscriptFrameBytes.label r ≠ 255 := by
    intro h
    have hv := congrArg Fin.val h
    rw [hval] at hv
    rcases hr with rfl | rfl <;> omega
  have hne191 : RawTranscriptFrameBytes.label r ≠ 191 := by
    intro h
    have hv := congrArg Fin.val h
    rw [hval] at hv
    rcases hr with rfl | rfl <;> omega
  have hlt240 : (RawTranscriptFrameBytes.label r).val < 240 := by
    rw [hval]; rcases hr with rfl | rfl <;> omega
  have habs : H (RawTranscriptFrameBytes.absorb (Messages.causalState H pub b parsed r) r
      (rowBytes (Messages.storedView b parsed) r)) =
      HonestOracle.code (RawTranscriptFrameBytes.label r) := by
    change HonestOracle.oracle HonestQueryWords.block
      (absorb (bytes (Messages.causalState H pub b parsed r))
        (RawTranscriptFrameBytes.label r) (rowBytes (Messages.storedView b parsed) r)) = _
    rw [HonestOracle.absorb_answer _ _ _ _ hne255]
    simp only [HonestOracle.absorbed, ite_eq_right hne191]
  rw [habs]
  unfold AspisV8R19.SourceDuplexStep.step squeeze
  exact HonestOracle.ordinary_pair HonestQueryWords.block (RawTranscriptFrameBytes.label r)
    hlt240 1

/-- Step 5b: `¬ CirclePointsCoincide` holds at `HonestCausalSchedule.H` because rows 25 and 26
both squeeze `0`, yielding `circleFallback0 ≠ circleFallback1`. -/
theorem nv_not_circlePointsCoincide (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    ¬ AspisBlitzRustBad.CirclePointsCoincide H (nvInput d n0 n1 n2) := by
  rintro ⟨parsed, _, hco⟩
  dsimp only [nvInput] at hco
  rw [causalBlock_zero_of_row (nvPublic d) _ parsed 25 (Or.inl rfl),
      causalBlock_zero_of_row (nvPublic d) _ parsed 26 (Or.inr rfl)] at hco
  have him0 : (R0P.SemSource.qm31Sample 0).im = 0 := by
    rw [HonestZeroChallenge.qm31Sample_zero]
    rfl
  have h0 : CircleMap.selectedSample .First 0 = R0P.SemSource.circleFallback0 :=
    R0P.SemSource.circleSampleParameterWith_rejected _ _ him0
  have h1 : CircleMap.selectedSample .Second 0 = R0P.SemSource.circleFallback1 :=
    R0P.SemSource.circleSampleParameterWith_rejected _ _ him0
  rw [h0, h1] at hco
  exact R0P.SemSource.circleFallback_ne hco

#check @nv_not_bad
#check @nv_not_circlePointsCoincide
#print axioms nv_not_bad
#print axioms nv_not_circlePointsCoincide
end AspisBlitzRustNV
end
