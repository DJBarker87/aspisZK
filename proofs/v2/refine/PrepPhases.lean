import SemanticWindow
import SpecialRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

theorem inactive_start : OFF_INACTIVE = Result.ok 9840#usize := by
  simp only [OFF_INACTIVE,OOD_ENDPOINTS_BYTES,OOD_POINTS,COLS,F_BYTES,ood_start,bind_ok,
    usize_mul_result 3#usize 30#usize 90#usize (by simp),
    usize_mul_result 90#usize 20#usize 1800#usize (by simp)]
  exact usize_add_result _ _ _ rfl

def PrepPhases (H : Bytes → Block) (b : Slice U8) (s : SolanaDigest) (p : PreparedF5W24)
    (g : BatchValues) (ks : List Bytes) :=
  ∃ initial vals tail last seed ood inactive first second final, ∃ (st t₁ t₂ t₃ t₄ t₅ t₆ : State) (u v : Decic),
    SemanticWindow H (bytes b.val) initial tail last vals ∧
    sectionAt b 8040#usize 9840#usize = Result.ok ood ∧
    sectionAt b 9840#usize 9880#usize = Result.ok inactive ∧
    sectionAt b 9880#usize 10120#usize = Result.ok first ∧
    sectionAt b 10120#usize 10392#usize = Result.ok second ∧
    sectionAt b 10392#usize 12952#usize = Result.ok final ∧
    p.alpha.val = [u,v] ∧ p.state = t₆.state ∧
    ∃ l27 seedCalls l30 l31 l32 l33 l34 l35,
      Returns H (Observed.sample_ood_f_simul last tail s) (some (p.z,seed)) l27 ∧
      Returns H (Observed.TranscriptF5_new s seed .S2) st seedCalls ∧
      Returns H (Observed.TranscriptF5_sample_affine_g st 30#u8 ood) (g,t₁) l30 ∧
      Returns H (Observed.TranscriptF5_scalar_f t₁ 31#u8 inactive false) (p.kappa,t₂) l31 ∧
      Returns H (Observed.TranscriptF5_scalar_g t₂ 32#u8 first false) (u,t₃) l32 ∧
      Returns H (Observed.TranscriptF5_scalar_g t₃ 33#u8 second false) (v,t₄) l33 ∧
      Returns H (Observed.TranscriptF5_queries t₄ 34#u8 final) (.Ok p.queries,t₅) l34 ∧
      Returns H (Observed.TranscriptF5_scalar_f t₅ 35#u8 (Array.to_slice (Std.Array.empty U8))
        false) (p.rho,t₆) l35 ∧
      ks = initial ++ (l27 ++ (seedCalls ++ (l30 ++ (l31 ++ (l32 ++ (l33 ++ (l34 ++ l35)))))))

set_option maxRecDepth 4096 in
theorem prep_phases (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (g g' : BatchValues) (p : PreparedF5W24) (ks : List Bytes)
    (len : b.val.length = 65372)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g)
      (.Ok p,g') ks) :
    PrepPhases H b s p g' ks := by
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
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨ood,eo,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨inactive,_,run⟩ := (returns_local h).mp run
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
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨eq,empty⟩ := returns_pure.mp run
    cases eq
    rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,empty,List.append_nil]
    exact ⟨_,vals,tail,last,seed,ood,data,first,second,final,st,t₁,t₂,t₃,t₄,t₅,t₆,u,v,
      window,eo,ed,ef,ec,el,rfl,rfl,_,_,_,_,_,_,_,_,⟨sample,rfl⟩,⟨start,rfl⟩,
      ⟨r30,rfl⟩,⟨r31,rfl⟩,⟨r32,rfl⟩,⟨r33,rfl⟩,⟨r34,rfl⟩,⟨r35,rfl⟩,rfl⟩

#print axioms inactive_start
#print axioms prep_phases
end
end V2.Refine
