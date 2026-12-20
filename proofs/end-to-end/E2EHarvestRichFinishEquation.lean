import E2EHarvestRichBegin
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

private abbrev publicLen (bytes : alloc.vec.Vec U8) :=
  core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len (alloc.vec.Vec.deref bytes))


/-- For each reached View, the untouched emitted result, including every
error or divergence, is now determined by the semantic finish. -/
theorem semantic_finish_equation (pub : Join.Public) (v : verifier.View)
    (passed : preDigestStop pub v = none) :
    ∃ p, r1_wire.Prefix.parse v.semantic = .ok (.Ok p) ∧
      ∀ H : Oracle, ∃ initial challenges out,
        r1_semantic.public_transcript (dig H) pub () p.c1_root = .ok (.Ok initial) ∧
        r1_wire.begin (dig H) p initial = .ok (.Ok challenges,out) ∧ out.next_row = 15#u8 ∧
        r1_semantic.verify_unobserved (dig H) pub v.semantic () =
          r1_semantic.verify_finish_unobserved (dig H) pub p out challenges := by
  obtain ⟨p,bytes,size,parsed,serialize,cast,_⟩ := preDigest_none_initializes_transcript pub v passed
  refine ⟨p,parsed,?_⟩
  intro H
  have init : ∃ initial, r1_semantic.public_transcript (dig H) pub () p.c1_root =
      .ok (.Ok initial) ∧ initial.next_row = 0#u8 := by
    unfold r1_semantic.public_transcript
    simp only [serialize, bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    unfold r1_wire.SemanticTranscript.new
    dsimp only
    change publicLen bytes = .ok (.Ok size) at cast
    unfold publicLen at cast
    simp only [cast, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, lift, dig_total]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨initial,ready,zero⟩ := init
  obtain ⟨challenges,out,run,aligned⟩ := semantic_begin_returns H p initial zero
  refine ⟨initial,challenges,out,ready,run,aligned,?_⟩
  unfold r1_semantic.verify_unobserved
  simp only [parsed,ready,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]

#print axioms semantic_finish_equation
end AspisE2E.PortH.G1.Labelled
