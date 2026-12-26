import LastComparison
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem final_split (H : Bytes → Block) (h : SHA H)
    (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes)
    (run : Returns H (Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w) (.Ok ()) ks) :
    ∃ data coin t d b current qs last f a q,
      let draw := Observed.TranscriptF5_scalar_f {state := p.state, hash := s}
        ROW_CLAIMS (Array.to_slice data) false
      let rounds := Observed.final_rounds_g t cert b
      claims_bytes_g claim rhs = Result.ok data ∧ draw.erase = Result.ok (coin,t) ∧
      Decic.mul_f rhs coin = Result.ok d ∧ Decic.add claim d = Result.ok b ∧
      rounds.erase = Result.ok (.Ok (current,qs),last) ∧
      ks = callsOf draw H ++ callsOf rounds H ∧
      ProductCheck p msg geo w qs coin current f a q := by
  unfold Observed.final_sumcheck_checks_f5 at run
  simp only [Observed.TranscriptF5_resume,plan_return] at run
  obtain ⟨data,ed,run⟩ := (returns_local h).mp run
  obtain ⟨sl,es,run⟩ := (returns_local h).mp run
  change Result.ok (Array.to_slice data) = Result.ok sl at es
  rw [Result.ok.injEq] at es
  subst sl
  obtain ⟨⟨coin,t⟩,tail,draw,run,eq⟩ := (returns_bind h).mp run
  obtain ⟨d,em,run⟩ := (returns_local h).mp run
  obtain ⟨b,eb,run⟩ := (returns_local h).mp run
  obtain ⟨⟨r,last⟩,rest,rounds,run,eq'⟩ := (returns_bind h).mp run
  obtain ⟨⟨current,qs⟩,er,run⟩ := pass run (fun _ => rfl)
  obtain ⟨_,et,run⟩ := (returns_local h).mp run
  obtain ⟨⟨buf,digits⟩,et',run⟩ := pass run (fun _ => rfl)
  obtain ⟨v,ev,run⟩ := (returns_local h).mp run
  obtain ⟨view,ew,run⟩ := (returns_local h).mp run
  obtain ⟨_,ex,run⟩ := (returns_local h).mp run
  obtain ⟨table,ex',run⟩ := pass run (fun _ => rfl)
  obtain ⟨f,ef,run⟩ := (returns_local h).mp run
  obtain ⟨_,eu,run⟩ := (returns_local h).mp run
  obtain ⟨weights,eu',run⟩ := pass run (fun _ => rfl)
  obtain ⟨a,ea,run⟩ := (returns_local h).mp run
  obtain ⟨q,eqt,run⟩ := (returns_local h).mp run
  obtain ⟨extra,ee,run⟩ := (returns_local h).mp run
  obtain ⟨combined,ec,run⟩ := (returns_local h).mp run
  obtain ⟨prod,ep,run⟩ := (returns_local h).mp run
  obtain ⟨flag,eg,run⟩ := (returns_local h).mp run
  cases flag
  case true => exact False.elim (by have := run.1; change Result.ok (core.result.Result.Err _) = _ at this; simp at this)
  have same := (decic_test prod current).mp eg
  have empty : rest = [] := (returns_pure.mp run).2
  subst prod
  change r = _ at er
  rw [er] at rounds
  rw [et'] at et
  rw [ex'] at ex
  rw [eu'] at eu
  rw [eq',empty,List.append_nil] at eq
  exact ⟨data,coin,t,d,b,current,qs,last,f,a,q,ed,draw,em,eb,rounds,eq,
    buf,digits,v,view,table,weights,extra,combined,et,ev,ew,ex,ef,eu,ea,eqt,ee,ec,ep⟩

#print axioms final_split
end
end V2.Refine
