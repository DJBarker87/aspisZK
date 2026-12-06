import AspisGeomDigReaders
import AspisFinalMessageContext
import AspisFinalClaimsRow
import AspisFinalSuffixRows
import AspisFinalSumcheckValue

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
open RecordedBinaryExperimentBin (SourceInputs)
open verifier.candidate.one_tx

/-- Exact hfinal family. DIG's actual causal readers and ordered query identity are
instantiated through their two external contracts; WeightsEndpoint is
consumed exactly where the unchanged FinalSumcheckEndpoint places it. -/
theorem hfinal
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) :
    ∀ pub proof H mpub parsed p g q i,
      Context D X pub proof H mpub parsed p g q i →
      ∀ geometry openings, FoldContext proof p geometry openings →
      ∀ v, relation_view proof = .ok (.Ok v) →
      ∀ certificate, CertificateSlice proof certificate → ∀ claim rhs,
        FinalSumcheckEndpoint H p v.final_message certificate claim rhs geometry
          (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))
          i.data q (SelectedChallengeMap.rhoOf i.rho) := by
  intro pub proof H mpub parsed p g q i ctx geometry openings fc v hv certificate hcert claim rhs
  intro cc cr ec er hwts hcall
  obtain ⟨estate,erho⟩ := Messages.context_saved_state_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx
  have eq := decoded_query_values p.queries q
    (Messages.DigFact_queryIdentity ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx)
  have hq : ∀ j : Fin 22, (p.queries.val.getD j.val 0#u32).val < 262144 := by
    intro j
    rw [eq j]
    exact (q j).isLt
  have qsame : (fun j : Fin 22 => (⟨(p.queries.val.getD j.val 0#u32).val,hq j⟩ : Fin 262144)) = q := by
    funext j
    exact Fin.ext (eq j)
  have result := final_sumcheck_value H i.state32 p estate v.final_message certificate claim rhs cc cr
    geometry (by simpa only [compact.QUERIES] using fc.1) hq
    (context_rho_canonical D X pub proof H mpub parsed p g q i ctx) i.data
    (FinalRows.context_final_message_cells D X pub proof H mpub parsed p g q i ctx v hv) hwts hcall
  dsimp only at result
  rw [qsame] at result
  obtain ⟨raw,lam,r,rounds,state,hraw,hlam,clam,hschedule,hlen,_,_,hcheck⟩ := result
  obtain ⟨raw',m,c,hraw',hrow,hdecode,hobs⟩ :=
    FinalRows.context_claims_row D X pub proof H mpub parsed p g q i ctx claim rhs cc cr ec er
  have same : raw' = raw := Result.ok_injective (hraw'.symm.trans hraw)
  subst raw'
  have hlam33 := hlam
  simp only [ROW_CLAIMS] at hlam33
  have observedEq : FinalRows.observed H (bytesOf i.state32) 33#u8 (Array.to_slice raw) =
      .ok (TranscriptView.Value.ordinary (algebraMap QM31Exact AspisWideTower.WideExact (absQM31 lam)),
        (finalRoundDuplex H i.state32 ROW_CLAIMS (Array.to_slice raw)).2) := by
    simp only [FinalRows.observed,FinalRows.resumed,transcript.Transcript.resume,bind_tc_eq,bind_ok,
      hlam33,FinalRows.state_roundtrip,ROW_CLAIMS]
  have sameChallenge := Result.ok_injective (observedEq.symm.trans hobs)
  rw [← sameChallenge] at hrow
  have state34 := FinalRows.causal_state_of_entry D X mpub (codecModelBytes proof) parsed H q
    33 (by omega) (.payload m) _ hrow
  have hs : finalRoundSchedule H certificate 6 0
      (FinalRows.causalState D X mpub (codecModelBytes proof) parsed H 34) = .done rounds state := by
    rw [state34]
    exact hschedule
  have rows := FinalRows.schedule_rows D X mpub (codecModelBytes proof) parsed H q certificate
    (FinalRows.context_certificate_messages D X pub proof H mpub parsed p g q i ctx certificate hcert)
    6 0 (by omega) state rounds hs
  refine ⟨.payload m,algebraMap QM31Exact AspisWideTower.WideExact (absQM31 lam),_,rounds,hlen,
    hrow,hdecode,?_,?_⟩
  · intro b hb
    simpa only [Nat.zero_add] using rows b hb
  · simpa only [erho,SelectedChallengeMap.rhoOf,QuadraticAlgebra.algebraMap_re] using hcheck

#print axioms hfinal
end AspisRefine.Join
end
