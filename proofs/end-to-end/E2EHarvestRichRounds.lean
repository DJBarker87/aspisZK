import E2EHarvestRichRound
import E2EHarvestRichStrictFrames
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep


open AspisE2E.PortH.G1.ReplyBit AspisRefine.SemanticTranscript
open AspisE2E.PortH.G1.Labelled


open AspisRefine.Semantic


attribute [local irreducible] r1_semantic.semantic_round

theorem rounds_return (H : Oracle) (p : r1_wire.Prefix) (valid : StrictFrames p)
    (t : T) (order : t.next_row.val = 15) :
    (∃ err, r1_semantic.semantic_rounds (dig H) p t = .ok (.Err err)) ∨
    (∃ value alpha out, r1_semantic.semantic_rounds (dig H) p t =
      .ok (.Ok (value,alpha,out)) ∧ out.next_row.val = 25) := by
  obtain ⟨init,decode,_⟩ := mask_return p valid
  have idx := array_index_at init 0#usize (by scalar_tac)
  let a0 := Array.repeat 10#usize aspis_core.field.QM31.ZERO
  let r0 := arrayAt init ⟨(0#usize).val,by scalar_tac⟩
  unfold r1_semantic.semantic_rounds
  simp only [lift,bind_tc_eq,bind_ok,validated_record_in_bounds p 14#u8 (by decide),
    core.result.Result.Insts.CoreOpsTry.branch,decode,idx]
  rcases round_returns H p valid t a0 r0 0#usize (by decide) order with
    ⟨err,rejected⟩ | ⟨r1,a1,t1,ok0,at1⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok0]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t1 a1 r1 1#usize (by decide) at1 with
    ⟨err,rejected⟩ | ⟨r2,a2,t2,ok1,at2⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok1]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t2 a2 r2 2#usize (by decide) at2 with
    ⟨err,rejected⟩ | ⟨r3,a3,t3,ok2,at3⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok2]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t3 a3 r3 3#usize (by decide) at3 with
    ⟨err,rejected⟩ | ⟨r4,a4,t4,ok3,at4⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok3]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t4 a4 r4 4#usize (by decide) at4 with
    ⟨err,rejected⟩ | ⟨r5,a5,t5,ok4,at5⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok4]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t5 a5 r5 5#usize (by decide) at5 with
    ⟨err,rejected⟩ | ⟨r6,a6,t6,ok5,at6⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok5]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t6 a6 r6 6#usize (by decide) at6 with
    ⟨err,rejected⟩ | ⟨r7,a7,t7,ok6,at7⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok6]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t7 a7 r7 7#usize (by decide) at7 with
    ⟨err,rejected⟩ | ⟨r8,a8,t8,ok7,at8⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok7]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t8 a8 r8 8#usize (by decide) at8 with
    ⟨err,rejected⟩ | ⟨r9,a9,t9,ok8,at9⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok8]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases round_returns H p valid t9 a9 r9 9#usize (by decide) at9 with
    ⟨err,rejected⟩ | ⟨r10,a10,t10,ok9,at10⟩
  · rw [rejected]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl⟩
  rw [ok9]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  exact .inr ⟨_,_,_,rfl,at10⟩

#print axioms rounds_return
end AspisRefine.Messages
