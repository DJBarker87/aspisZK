import E2EHarvestRichBeginStep
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.SemanticTranscript AspisRefine.SamplerValues
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- All fifteen emitted semantic begin transitions and ten bounded writes
return successfully for every digest answer. -/
theorem semantic_begin_returns (H : Oracle) (p : r1_wire.Prefix) (t : T) (atZero : t.next_row = 0#u8) :
    ∃ challenges out, r1_wire.begin (dig H) p t = .ok (.Ok challenges, out) ∧ out.next_row = 15#u8 := by
  unfold r1_wire.begin
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w0,t1,step0,aligned1⟩ := begin_transition H p t 0#u8 1#u8 atZero (by decide) (by decide)
  rw [validated_record_in_bounds p 0#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step0]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w1,t2,step1,aligned2⟩ := begin_transition H p t1 1#u8 2#u8 aligned1 (by decide) (by decide)
  rw [validated_record_in_bounds p 1#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step1]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w2,t3,step2,aligned3⟩ := begin_transition H p t2 2#u8 3#u8 aligned2 (by decide) (by decide)
  rw [validated_record_in_bounds p 2#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step2]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w3,t4,step3,aligned4⟩ := begin_transition H p t3 3#u8 4#u8 aligned3 (by decide) (by decide)
  rw [validated_record_in_bounds p 3#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step3]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w4,t5,step4,aligned5⟩ := begin_transition H p t4 4#u8 5#u8 aligned4 (by decide) (by decide)
  rw [validated_record_in_bounds p 4#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step4]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 0#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w5,t6,step5,aligned6⟩ := begin_transition H p t5 5#u8 6#u8 aligned5 (by decide) (by decide)
  rw [validated_record_in_bounds p 5#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step5]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 1#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w6,t7,step6,aligned7⟩ := begin_transition H p t6 6#u8 7#u8 aligned6 (by decide) (by decide)
  rw [validated_record_in_bounds p 6#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step6]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 2#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w7,t8,step7,aligned8⟩ := begin_transition H p t7 7#u8 8#u8 aligned7 (by decide) (by decide)
  rw [validated_record_in_bounds p 7#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step7]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 3#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w8,t9,step8,aligned9⟩ := begin_transition H p t8 8#u8 9#u8 aligned8 (by decide) (by decide)
  rw [validated_record_in_bounds p 8#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step8]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 4#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w9,t10,step9,aligned10⟩ := begin_transition H p t9 9#u8 10#u8 aligned9 (by decide) (by decide)
  rw [validated_record_in_bounds p 9#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step9]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 5#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w10,t11,step10,aligned11⟩ := begin_transition H p t10 10#u8 11#u8 aligned10 (by decide) (by decide)
  rw [validated_record_in_bounds p 10#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step10]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 6#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w11,t12,step11,aligned12⟩ := begin_transition H p t11 11#u8 12#u8 aligned11 (by decide) (by decide)
  rw [validated_record_in_bounds p 11#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step11]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 7#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w12,t13,step12,aligned13⟩ := begin_transition H p t12 12#u8 13#u8 aligned12 (by decide) (by decide)
  rw [validated_record_in_bounds p 12#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step12]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 8#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w13,t14,step13,aligned14⟩ := begin_transition H p t13 13#u8 14#u8 aligned13 (by decide) (by decide)
  rw [validated_record_in_bounds p 13#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step13]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 9#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w14,t15,step14,aligned15⟩ := begin_transition H p t14 14#u8 15#u8 aligned14 (by decide) (by decide)
  rw [validated_record_in_bounds p 14#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step14]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨_,_,rfl,aligned15⟩

#print axioms semantic_begin_returns
end AspisE2E.PortH.G1.Labelled
