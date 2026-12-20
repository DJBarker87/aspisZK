import E2EHarvestRichTreeTotal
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

open verifier.candidate.one_tx OraclePortCompactDraft

theorem late_tag (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H K : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (admitted : PackedCallerAdmitted proof)
    (prep : prepare_packed (dig K) pub proof () .NONE zeroWeights = .ok (.Ok p,g))
    (rel : Join.RelationInputs proof p i.data)
    (geo : verifier.QueryGeometry)
    (hg : verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geo))
    (fork : finalFork H K pub proof p g geo)
    (auth : joinMerkle (dig H) pub proof () .NONE p = joinMerkle (dig K) pub proof () .NONE p) :
    let relation : Result MerkleResult := .ok (.Err verifier.Error.Relation)
    let merkle := joinMerkle (dig H) pub proof () .NONE p
    let h := verify_unobserved (dig H) pub proof ()
    let k := verify_unobserved (dig K) pub proof ()
    (h = relation ∧ k = merkle) ∨ (h = merkle ∧ k = relation) := by
  obtain ⟨op,sums,v,a0,c0,a1,c1,cert,hop,hsums,test,hv,ha0,h0,ha1,h1,hcert,diff⟩ := fork
  obtain ⟨cr,er⟩ := position_rhs D X pub proof H mpub parsed p g q i ctx geo op ⟨hg,hop⟩ sums hsums
  obtain ⟨_,cc,ec⟩ := Join.relation_join proof p i.data rel v a0 a1 c0 c1 hv ha0 ha1 h0 h1
  have left := context_outcome D X pub proof H H mpub parsed p g q i ctx v hv cert c1 sums.rhs2 cc cr geo hg
  have right := context_outcome D X pub proof H K mpub parsed p g q i ctx v hv cert c1 sums.rhs2 cc cr geo hg
  have ne := diff.resolve_right (fun h => h.2.2 auth)
  obtain ⟨u,w,hu,hw,hop⟩ := hop
  obtain ⟨j,hj,hcert⟩ := hcert
  have ph : prepare_packed (dig H) pub proof () .NONE zeroWeights = .ok (.Ok p,g) := ctx.2.2.1
  unfold zeroWeights at ph prep
  dsimp only
  simp only [verify_unobserved,verify_hooked_stages,verifyHookedStages,joinScan,joinPrepare,
    admitted.1,admitted.2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Hook.note,ph,prep,
    uncurry,joinGeometry,hg,joinFolds,hu,hw,hop,hsums,joinFoldTest,test,Bool.false_eq_true,
    ite_false,hv,joinRelation0,ha0,h0,joinRelation1,ha1,h1,joinFinal,hj,hcert,bind_tc_eq]
  cases e : scheduleStatus (finalRoundSchedule H cert 6 0 i.state32) with
  | none =>
    rw [e] at left right
    exact False.elim (ne (Eq.trans left (Eq.symm right)))
  | some b =>
    cases b with
    | false =>
      rw [e] at left right
      exact False.elim (ne (Eq.trans left (Eq.symm right)))
    | true =>
      rw [e] at left right
      rcases left with hl|hl <;> rcases right with kr|kr
      · exact False.elim (ne (hl.trans kr.symm))
      · right
        simp only [hl,kr,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,bind_tc_eq]
        <;> first | exact ⟨trivial,rfl⟩ | exact ⟨rfl,trivial⟩
      · left
        simp only [hl,kr,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,bind_tc_eq,auth]
        <;> first | exact ⟨trivial,rfl⟩ | exact ⟨rfl,trivial⟩
      · exact False.elim (ne (hl.trans kr.symm))

#print axioms late_tag

end AspisE2E.PortH.G1.Labelled
