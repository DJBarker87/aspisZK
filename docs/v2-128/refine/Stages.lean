import Segments
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

set_option maxRecDepth 4096

variable (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)

def Stages :=
  wireChecks (bytes b.val) ∧
  ∃ p g msg claim rhs geo cert w root,
    PreparedF5W24.from_proof_with_slices sha pub slices b s (Array.repeat 30#usize Decic.ZERO) =
      Result.ok (.Ok p,g) ∧
    Relations b p g msg claim rhs geo cert w root ∧
    final_sumcheck_checks_f5 sha p msg claim rhs geo cert s w = Result.ok (.Ok ()) ∧
    merged_merkle_f5 sha b p root s = Result.ok (.Ok ())

theorem stages_suffice (stages : Stages pub slices b s) :
    verify_unobserved_with_slices sha pub slices b s = Result.ok (.Ok ()) := by
  obtain ⟨wire,p,g,msg,claim,rhs,geo,cert,w,root,prep,rel,fin,trees⟩ := stages
  obtain ⟨head,scan⟩ := (wire_pass b).mpr wire
  unfold Relations sectionAt at rel
  obtain ⟨hints,opens,proj,joint,lhs,r0,d0,first,r1,d1,folded,arr,
      eh,eg,ew,eo,ej,ek,eline,e0,ed0,ea,e1,ed1,eb,em,ec,ef,ear,er⟩ := rel
  have same := (decic_test lhs lhs).mpr rfl
  simp only [verify_unobserved_with_slices,head,scan,prep,geo_start,openings_start,nodes_start,
    round0_start,folded_start,round1_start,final_start,cert_start,cert_size,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.uncurry,eh,eg,ew,eo,ej,ek,eline,same,
    Bool.false_eq_true,↓reduceIte,e0,ed0,ea,e1,ed1,eb,em,bind_lift,cert_end,ec,fin,ef,ear,er,trees]

theorem verifier_stages (H : Bytes → Block) (h : SHA H) :
    verify_unobserved_with_slices sha pub slices b s = Result.ok (.Ok ()) ↔
      Stages pub slices b s := by
  refine ⟨fun run => ?_,stages_suffice pub slices b s⟩
  have e := (Observed.back_verify_unobserved_with_slices pub slices b s).trans run
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,rel,prep,fin,trees,_⟩ :=
    verifier_segments H h pub slices b s _ ⟨e,rfl⟩
  rw [Observed.back_PreparedF5W24_from_proof_with_slices] at prep
  rw [Observed.back_final_sumcheck_checks_f5] at fin
  rw [Observed.back_merged_merkle_f5] at trees
  exact ⟨verifier_format pub slices b s run,p,g,msg,claim,rhs,geo,cert,w,root,prep,rel,fin,trees⟩

#print axioms stages_suffice
#print axioms verifier_stages
end
end V2.Refine
