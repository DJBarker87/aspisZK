import Stages
import QuerySchedule
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem prep_query (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (g g' : BatchValues) (p : PreparedF5W24) (ks : List Bytes)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g)
      (.Ok p,g') ks) :
    ∃ st data next pre,
      sectionAt b 10392#usize 12952#usize = Result.ok data ∧
      TranscriptF5.queries sha st 34#u8 data = Result.ok (.Ok p.queries,next) ∧
      ks = pre ++ callsOf (Observed.TranscriptF5_queries st 34#u8 data) H ++
        callsOf (Observed.TranscriptF5_scalar_f next 35#u8 (Array.to_slice (Std.Array.empty U8)) false) H := by
  unfold Observed.PreparedF5W24_from_proof_with_slices at run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  obtain ⟨state,_,_,run,e0⟩ := (returns_bind h).mp run
  cases state with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok] at run
    obtain ⟨v,hv,run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok val =>
    rcases val with ⟨point,values,t⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok,final_start,openings_start] at run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨o,_,_,run,e1⟩ := (returns_bind h).mp run
    rcases o with _ | ⟨z,t'⟩
    · have := (returns_pure.mp run).1; simp at this
    ·
      -- The two roots, out-of-domain bytes, inactive claim and round messages.
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨_,_,run⟩ := (returns_local h).mp run
      obtain ⟨inactive,_,run⟩ := (returns_local h).mp run
      rcases inactive with _ | d
      · have := (returns_pure.mp run).1; simp at this
      ·
        obtain ⟨_,_,run⟩ := (returns_local h).mp run
        obtain ⟨_,_,run⟩ := (returns_local h).mp run
        simp only [returns_ok] at run
        obtain ⟨_,_,run⟩ := (returns_local h).mp run
        simp only [returns_ok] at run
        obtain ⟨data,ed,run⟩ := (returns_local h).mp run
        obtain ⟨_,_,_,run,e2⟩ := (returns_bind h).mp run
        obtain ⟨⟨_,_⟩,_,_,run,e3⟩ := (returns_bind h).mp run
        obtain ⟨_,_,run⟩ := (returns_local h).mp run
        obtain ⟨⟨_,_⟩,_,_,run,e4⟩ := (returns_bind h).mp run
        obtain ⟨⟨_,_⟩,_,_,run,e5⟩ := (returns_bind h).mp run
        obtain ⟨⟨_,st⟩,_,_,run,e6⟩ := (returns_bind h).mp run
        obtain ⟨⟨q,next⟩,_,query,run,e7⟩ := (returns_bind h).mp run
        cases q with
        | Err err =>
          simp only [returns_ok] at run
          obtain ⟨v,hv,run⟩ := (returns_local h).mp run
          have eq := (returns_pure.mp run).1
          simp at eq
          simp [eq,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hv
        | Ok u =>
          simp only [returns_ok,Aeneas.Std.lift] at run
          obtain ⟨⟨_,_⟩,_,_,run,e8⟩ := (returns_bind h).mp run
          obtain ⟨_,_,run⟩ := (returns_local h).mp run
          obtain ⟨eq,empty⟩ := returns_pure.mp run
          have ep := congrArg PreparedF5W24.queries (core.result.Result.Ok.inj (congrArg Prod.fst eq))
          rw [Observed.back_TranscriptF5_queries] at query
          refine ⟨st,data,next,?_⟩
          rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,empty,List.append_nil]
          simp only [← List.append_assoc]
          exact ⟨_,ed,by rw [← ep]; exact query,rfl⟩

#print axioms prep_query
end
end V2.Refine
