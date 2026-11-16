import AspisDigRecordValues
import AspisDigPublicState

/-! Canonical native semantic alpha and circle values at indexed record states.
No model matching-data reader or semantic arithmetic equality is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


attribute [local irreducible] r1_wire.begin r1_semantic.verify_finish_unobserved
  r1_semantic.public_transcript prefixStep next recordState recordBlock recordChallenge

/-- Every successful actual semantic verifier returns the canonical samples
from the native record schedule, with its checked public initializer. -/
theorem verified_values
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpublic : Semantic.absPublic pub = .ok (some mpub))
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      (∀ j, CanonQM31 (Relation.arrayAt sem.alpha j)) ∧
      (∀ j, absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
        (recordChallenge H p (15+j.val)
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes p.c1_root))))) ∧
      (∀ k, CircleMap.CanonPoint (Relation.arrayAt sem.z k)) ∧
      CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
        (CircleMap.selectedSample .First (recordChallenge H p 25
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes p.c1_root))))).val ∧
      CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
        (CircleMap.selectedSample .Second (recordChallenge H p 26
          (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes p.c1_root))))).val := by
  unfold r1_semantic.verify_unobserved at h
  obtain ⟨r,hparse,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r,hpub,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok initial =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨⟨r,t⟩,hb,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r with
      | Err e =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok challenges =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
        have ht := begin_success H p initial t challenges hb
        obtain ⟨ca,va,cz,vz0,vz1⟩ := verify_finish_values contract H pub p t challenges sem h
        rw [public_transcript_value H pub mpub p.c1_root hpublic] at hpub
        have einitial := core.result.Result.Ok.inj (Result.ok_injective hpub)
        subst initial
        rw [ht] at va vz0 vz1
        refine ⟨p,hparse,ca,?_,cz,?_,?_⟩
        · intro j
          have hj : j.val < 10 := j.isLt
          have vj := va j
          rw [← List.foldl_append,begin_round_prefix j] at vj
          change absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
            (recordBlock H p (byteRow (15+j.val)) _) at vj
          rw [recordBlock_fold H p _ _ (by omega),FinalRows.state_roundtrip] at vj
          exact vj
        · rw [← List.foldl_append,begin_rounds] at vz0
          change CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
            (CircleMap.selectedSample .First (recordBlock H p (byteRow 25) _)).val at vz0
          rw [recordBlock_fold H p _ 25 (by omega),FinalRows.state_roundtrip] at vz0
          exact vz0
        · have ef : prefixStep H p (roundRows.foldl (prefixStep H p)
              (beginRows.foldl (prefixStep H p) (⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
                (FinalRows.stateOfBytes p.c1_root))),(),0#u8⟩ : T))) 25#u8 =
              (rowList 26).foldl (prefixStep H p) (⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
                (FinalRows.stateOfBytes p.c1_root))),(),0#u8⟩ : T) := by
            rw [← begin_rounds_first,List.foldl_append,List.foldl_append]
            rfl
          rw [ef] at vz1
          change CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
            (CircleMap.selectedSample .Second (recordBlock H p (byteRow 26) _)).val at vz1
          rw [recordBlock_fold H p _ 26 (by omega),FinalRows.state_roundtrip] at vz1
          exact vz1

#print axioms verified_values
end AspisRefine.SemanticTranscript
end
