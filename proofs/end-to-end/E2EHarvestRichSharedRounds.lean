import E2EHarvestRichSharedRound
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

theorem shared_rounds (H K : Oracle) (p : r1_wire.Prefix) (valid : StrictFrames p)
    (start : State) (both : recordAgreement H K p start)
    (t : T) (order : alignedAt H p start (15) t) :
    (∃ err, r1_semantic.semantic_rounds (dig H) p t = .ok (.Err err) ∧
      r1_semantic.semantic_rounds (dig K) p t = .ok (.Err err)) ∨
    (∃ value alpha out, r1_semantic.semantic_rounds (dig H) p t =
      .ok (.Ok (value,alpha,out)) ∧ r1_semantic.semantic_rounds (dig K) p t = .ok (.Ok (value,alpha,out)) ∧
      alignedAt H p start (25) out) := by
  obtain ⟨init,decode,_⟩ := mask_return p valid
  have idx := array_index_at init 0#usize (by scalar_tac)
  let a0 := Array.repeat 10#usize aspis_core.field.QM31.ZERO
  let r0 := arrayAt init ⟨(0#usize).val,by scalar_tac⟩
  unfold r1_semantic.semantic_rounds
  simp only [lift,bind_tc_eq,bind_ok,validated_record_in_bounds p 14#u8 (by decide),
    core.result.Result.Insts.CoreOpsTry.branch,decode,idx]
  rcases shared_round H K p valid start both t a0 r0 0#usize (by decide) order with
    ⟨err,rejected,rejectedK⟩ | ⟨r1,a1,t1,ok0,twin0,at1⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok0,twin0]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t1 a1 r1 1#usize (by decide) at1 with
    ⟨err,rejected,rejectedK⟩ | ⟨r2,a2,t2,ok1,twin1,at2⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok1,twin1]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t2 a2 r2 2#usize (by decide) at2 with
    ⟨err,rejected,rejectedK⟩ | ⟨r3,a3,t3,ok2,twin2,at3⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok2,twin2]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t3 a3 r3 3#usize (by decide) at3 with
    ⟨err,rejected,rejectedK⟩ | ⟨r4,a4,t4,ok3,twin3,at4⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok3,twin3]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t4 a4 r4 4#usize (by decide) at4 with
    ⟨err,rejected,rejectedK⟩ | ⟨r5,a5,t5,ok4,twin4,at5⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok4,twin4]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t5 a5 r5 5#usize (by decide) at5 with
    ⟨err,rejected,rejectedK⟩ | ⟨r6,a6,t6,ok5,twin5,at6⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok5,twin5]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t6 a6 r6 6#usize (by decide) at6 with
    ⟨err,rejected,rejectedK⟩ | ⟨r7,a7,t7,ok6,twin6,at7⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok6,twin6]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t7 a7 r7 7#usize (by decide) at7 with
    ⟨err,rejected,rejectedK⟩ | ⟨r8,a8,t8,ok7,twin7,at8⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok7,twin7]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t8 a8 r8 8#usize (by decide) at8 with
    ⟨err,rejected,rejectedK⟩ | ⟨r9,a9,t9,ok8,twin8,at9⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok8,twin8]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  rcases shared_round H K p valid start both t9 a9 r9 9#usize (by decide) at9 with
    ⟨err,rejected,rejectedK⟩ | ⟨r10,a10,t10,ok9,twin9,at10⟩
  · rw [rejected,rejectedK]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq]
    exact .inl ⟨_,rfl,rfl⟩
  rw [ok9,twin9]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry]
  exact .inr ⟨_,_,_,rfl,rfl,at10⟩

#print axioms shared_rounds
end AspisRefine.Messages
