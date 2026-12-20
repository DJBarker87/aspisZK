import BatchCanonical
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

set_option maxRecDepth 4096 in
theorem prepared_canonical (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (g g' : BatchValues) (p : PreparedF5W24) (ks : List Bytes)
    (valid : wireChecks (bytes b.val)) (ck : CanonF p.kappa)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g)
      (.Ok p,g') ks) :
    CanonG p.claim := by
  have len := valid.1.1
  rw [bytes_length] at len
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [Observed.PreparedF5W24_from_proof_with_slices,semantic_start,size,
    ood_start,inactive_start,round0_start,folded_start,final_start,openings_start,
    Aeneas.Std.lift,returns_ok,semantic_end] at run
  obtain ⟨sem,es,run⟩ := (returns_local h).mp run
  obtain ⟨state,_,er,run,e0⟩ := (returns_bind h).mp run
  rcases state with ⟨a,vals,last⟩|err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok] at run
    obtain ⟨v,hv,run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok,row27_start] at run
  obtain ⟨tail,et,run⟩ := (returns_local h).mp run
  have window := semantic_window h b sem tail s len es et a vals last _
    (state_rows H h pub slices sem s a vals last _ ⟨er,rfl⟩)
  obtain ⟨o,_,sample,run,e1⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z,seed⟩
  · simp [returns_pure] at run
  iterate 6 obtain ⟨_,_,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨ood,eo,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨encoded,_,run⟩ := (returns_local h).mp run
  obtain ⟨inactive,ei,run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨first,ef,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨second,ec,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨final,el,run⟩ := (returns_local h).mp run
  obtain ⟨st,_,start,run,e2⟩ := (returns_bind h).mp run
  obtain ⟨⟨batch,t₁⟩,_,r30,run,e3⟩ := (returns_bind h).mp run
  obtain ⟨data,ed,run⟩ := (returns_local h).mp run
  obtain ⟨⟨k,t₂⟩,_,r31,run,e4⟩ := (returns_bind h).mp run
  obtain ⟨⟨u,t₃⟩,_,r32,run,e5⟩ := (returns_bind h).mp run
  obtain ⟨⟨v,t₄⟩,_,r33,run,e6⟩ := (returns_bind h).mp run
  obtain ⟨⟨q,t₅⟩,_,r34,run,e7⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val,hv,run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨⟨rho,t₆⟩,_,r35,run,e8⟩ := (returns_bind h).mp run
    obtain ⟨_,batchRun,run⟩ := (returns_local h).mp run
    obtain ⟨eq,empty⟩ := returns_pure.mp run
    cases eq
    obtain ⟨_,_,_,_,_,_,_,decoded,_⟩ := window
    obtain ⟨_,e,_,c⟩ := g_decode option_laws encoded
    rw [ei,Result.ok.injEq] at e
    exact batch_canonical decoded (ood_canonical valid eo) ck (c d e.symm) batchRun

#print axioms prepared_canonical
end
end V2.Refine
