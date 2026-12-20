import Operational
import Pass
import Relations
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem verifier_segments (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest) (ks : List Bytes)
    (run : Returns H (Observed.verify_unobserved_with_slices pub slices b s) (.Ok ()) ks) :
    let prep := Observed.PreparedF5W24_from_proof_with_slices pub slices b s
      (Array.repeat 30#usize Decic.ZERO)
    ∃ p g msg claim rhs geo cert w root,
      let checks := Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w
      let trees := Observed.merged_merkle_f5 b p root s
      Relations b p g msg claim rhs geo cert w root ∧
      prep.erase = Result.ok (.Ok p,g) ∧ checks.erase = Result.ok (.Ok ()) ∧
      trees.erase = Result.ok (.Ok ()) ∧
      ks = callsOf prep H ++ callsOf checks H ++ callsOf trees H := by
  intro prep
  unfold Observed.verify_unobserved_with_slices at run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := pass run (fun _ => rfl)
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := pass run (fun _ => rfl)
  obtain ⟨⟨v,g⟩,ts,start,run,eq⟩ := (returns_bind h).mp run
  obtain ⟨p,ep,run⟩ := pass run (fun _ => rfl)
  simp only [geo_start,openings_start,nodes_start,round0_start,folded_start,round1_start,
    final_start,cert_start,cert_size,returns_ok] at run
  obtain ⟨hints,eh,run⟩ := (returns_local h).mp run
  obtain ⟨_,eg,run⟩ := (returns_local h).mp run
  obtain ⟨geo,eg',run⟩ := pass run (fun _ => rfl)
  obtain ⟨w,ew,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨opens,eo,run⟩ := (returns_local h).mp run
  obtain ⟨_,ej,run⟩ := (returns_local h).mp run
  obtain ⟨proj,ej',run⟩ := pass run (fun _ => rfl)
  obtain ⟨_,ek,run⟩ := (returns_local h).mp run
  obtain ⟨joint,ek',run⟩ := pass run (fun _ => rfl)
  obtain ⟨⟨lhs,other,rhs⟩,eline,run⟩ := (returns_local h).mp run
  obtain ⟨flag,eflag,run⟩ := (returns_local h).mp run
  cases flag
  case true => exact False.elim (by have := run.1; change Result.ok (core.result.Result.Err _) = _ at this; simp at this)
  have same := (decic_test lhs other).mp eflag
  simp only [Bool.false_eq_true,↓reduceIte,returns_ok] at run
  obtain ⟨r0,e0,run⟩ := (returns_local h).mp run
  obtain ⟨d0,ed0,run⟩ := (returns_local h).mp run
  obtain ⟨_,ea,run⟩ := (returns_local h).mp run
  obtain ⟨first,ea',run⟩ := pass run (fun _ => rfl)
  simp only [returns_ok] at run
  obtain ⟨r1,e1,run⟩ := (returns_local h).mp run
  obtain ⟨d1,ed1,run⟩ := (returns_local h).mp run
  obtain ⟨_,eb,run⟩ := (returns_local h).mp run
  obtain ⟨claim,eb',run⟩ := pass run (fun _ => rfl)
  obtain ⟨msg,em,run⟩ := (returns_local h).mp run
  simp only [returns_ok,cert_end] at run
  obtain ⟨last,el,run⟩ := (returns_local h).mp run
  obtain ⟨cert,ec,run⟩ := (returns_local h).mp run
  obtain ⟨v,us,fin,run,eq'⟩ := (returns_bind h).mp run
  obtain ⟨⟨⟩,ev,run⟩ := pass run (fun _ => rfl)
  obtain ⟨folded,ef,run⟩ := (returns_local h).mp run
  obtain ⟨arr,ear,run⟩ := (returns_local h).mp run
  obtain ⟨root,er,run⟩ := (returns_local h).mp run
  rw [ep] at start
  rw [ev] at fin
  refine ⟨p,g,msg,claim,rhs,geo,cert,w,root,?_,start,fin,run.1,?_⟩
  · rw [eg'] at eg
    rw [ej'] at ej
    rw [ek'] at ek
    rw [ea'] at ea
    rw [eb'] at eb
    rw [← same] at eline
    have lastEq : last = 64952#usize := by
      change Result.ok 64952#usize = Result.ok last at el
      simpa only [Result.ok.injEq] using el.symm
    rw [lastEq] at ec
    exact ⟨hints,opens,proj,joint,lhs,r0,d0,first,r1,d1,folded,arr,
      eh,eg,ew,eo,ej,ek,eline,e0,ed0,ea,e1,ed1,eb,em,ec,ef,ear,er⟩
  · rw [eq,eq',run.2,List.append_assoc]

#print axioms verifier_segments
end
end V2.Refine
