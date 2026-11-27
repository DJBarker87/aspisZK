import AspisDigCausalChallenges

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft
open SemanticTranscript
attribute [local irreducible] recordState causalState recordChallenge causalBlock

theorem recordChallenge_causal (H : Oracle) (pub : LiteralTranscript.Public)
    (b : Bytes) (p : r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed b = some (prefixParsed b p))
    (n : Nat) (hlo : 1 ≤ n) (hhi : n ≤ 26) :
    recordChallenge H p n (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))) =
      causalBlock H pub b (prefixParsed b p) n := by
  rw [recordChallenge,record_state_causal H pub b p hp n hlo hhi]
  simp only [causalBlock,rowBytes,storedView,prefixParsed,if_pos (by omega : n < 27)]

/-- Native alpha and circle outputs are aligned with the actual causal states
on the exact parser cut. No reader alignment is assumed. -/
theorem packed_semantic_values
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)) :
    (∀ j, CanonQM31 (Relation.arrayAt sem.alpha j)) ∧
    (∀ j, absQM31 (Relation.arrayAt sem.alpha j) = R0P.SemSource.qm31Sample
      (causalBlock H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) (15+j.val))) ∧
    (∀ k, CircleMap.CanonPoint (Relation.arrayAt sem.z k)) ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨0,by scalar_tac⟩) =
      (R0P.SemSource.circleSample0 (causalBlock H mpub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) 25)).val ∧
    CircleMap.widePoint (Relation.arrayAt sem.z ⟨1,by scalar_tac⟩) =
      (R0P.SemSource.circleSample1 (causalBlock H mpub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) 26)).val := by
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hsource
  have root := Parser.packed_parse_path_root ContractNe proof source path
  have hp := packed_parsed ContractNe proof source hsource
  have hp' : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (prefixParsed (codecModelBytes proof) source.2) := hp
  obtain ⟨_,_,encoded,compactY1,semanticOut,y1Out,semantic,y1,
    _,_,_,_,_,_,_,hparse⟩ := path
  have hr : FinalRows.stateOfBytes source.2.c1_root = rootState (codecModelBytes proof) := by
    apply root_state_of_bytes
    exact root
  obtain ⟨p,hp0,ca,va,cz,vz0,vz1⟩ := verified_values ContractUnwrap H pub mpub source.1.semantic sem hpub hsem
  rw [hparse] at hp0
  have he : source.2 = p := core.result.Result.Ok.inj (Result.ok_injective hp0)
  subst p
  rw [hr] at va vz0 vz1
  refine ⟨ca,?_,cz,?_,?_⟩
  · intro j
    have hj : j.val < 10 := j.isLt
    have vj := va j
    rw [recordChallenge_causal H mpub _ source.2 hp' (15+j.val) (by omega) (by omega)] at vj
    exact vj
  · rw [recordChallenge_causal H mpub _ source.2 hp' 25 (by omega) (by omega)] at vz0
    exact vz0
  · rw [recordChallenge_causal H mpub _ source.2 hp' 26 (by omega) (by omega)] at vz1
    exact vz1

#print axioms recordChallenge_causal
#print axioms packed_semantic_values
end AspisRefine.Messages
end
