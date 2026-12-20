import E2EHarvestRichSharedStep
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
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

theorem shared_begin (H K : Oracle) (p : r1_wire.Prefix) (init : State)
    (same : recordAgreement H K p init) (t : T) (atZero : alignedAt H p init 0 t) :
    ∃ challenges out, r1_wire.begin (dig H) p t = .ok (.Ok challenges,out) ∧
      r1_wire.begin (dig K) p t = .ok (.Ok challenges,out) ∧ alignedAt H p init 15 out := by
  unfold r1_wire.begin
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w0,t1,step0,twin0,aligned1⟩ := shared_transition H K p init same t 0#u8 atZero (by decide)
  rw [validated_record_in_bounds p 0#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step0,twin0]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w1,t2,step1,twin1,aligned2⟩ := shared_transition H K p init same t1 1#u8 aligned1 (by decide)
  rw [validated_record_in_bounds p 1#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step1,twin1]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w2,t3,step2,twin2,aligned3⟩ := shared_transition H K p init same t2 2#u8 aligned2 (by decide)
  rw [validated_record_in_bounds p 2#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step2,twin2]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w3,t4,step3,twin3,aligned4⟩ := shared_transition H K p init same t3 3#u8 aligned3 (by decide)
  rw [validated_record_in_bounds p 3#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step3,twin3]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w4,t5,step4,twin4,aligned5⟩ := shared_transition H K p init same t4 4#u8 aligned4 (by decide)
  rw [validated_record_in_bounds p 4#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step4,twin4]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 0#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w5,t6,step5,twin5,aligned6⟩ := shared_transition H K p init same t5 5#u8 aligned5 (by decide)
  rw [validated_record_in_bounds p 5#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step5,twin5]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 1#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w6,t7,step6,twin6,aligned7⟩ := shared_transition H K p init same t6 6#u8 aligned6 (by decide)
  rw [validated_record_in_bounds p 6#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step6,twin6]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 2#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w7,t8,step7,twin7,aligned8⟩ := shared_transition H K p init same t7 7#u8 aligned7 (by decide)
  rw [validated_record_in_bounds p 7#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step7,twin7]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 3#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w8,t9,step8,twin8,aligned9⟩ := shared_transition H K p init same t8 8#u8 aligned8 (by decide)
  rw [validated_record_in_bounds p 8#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step8,twin8]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 4#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w9,t10,step9,twin9,aligned10⟩ := shared_transition H K p init same t9 9#u8 aligned9 (by decide)
  rw [validated_record_in_bounds p 9#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step9,twin9]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 5#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w10,t11,step10,twin10,aligned11⟩ := shared_transition H K p init same t10 10#u8 aligned10 (by decide)
  rw [validated_record_in_bounds p 10#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step10,twin10]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 6#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w11,t12,step11,twin11,aligned12⟩ := shared_transition H K p init same t11 11#u8 aligned11 (by decide)
  rw [validated_record_in_bounds p 11#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step11,twin11]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 7#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w12,t13,step12,twin12,aligned13⟩ := shared_transition H K p init same t12 12#u8 aligned12 (by decide)
  rw [validated_record_in_bounds p 12#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step12,twin12]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 8#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w13,t14,step13,twin13,aligned14⟩ := shared_transition H K p init same t13 13#u8 aligned13 (by decide)
  rw [validated_record_in_bounds p 13#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step13,twin13]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [write_slot _ 9#usize (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w14,t15,step14,twin14,aligned15⟩ := shared_transition H K p init same t14 14#u8 aligned14 (by decide)
  rw [validated_record_in_bounds p 14#u8 (by decide)]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  rw [step14,twin14]
  simp only [bind_tc_eq, lift, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨_,_,rfl,rfl,aligned15⟩

#print axioms shared_begin

end AspisE2E.PortH.G1.Labelled
