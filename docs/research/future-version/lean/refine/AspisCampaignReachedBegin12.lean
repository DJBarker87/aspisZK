import AspisCampaignReachedSampler

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

attribute [local irreducible] reachedState r1_wire.SemanticTranscript.semantic_validated
  r1_wire.SemanticTranscript.circle_validated SemanticTranscript.next

theorem reached_beginTail12 (H J : Oracle) (initial : State)
    («prefix» : aspis_r1_cost_probe.r1_wire.Prefix)
    (transcript13 : SemanticTranscript.T)
    (val : aspis_core.field.QM31)
    (val1 : aspis_core.field.QM31)
    (val2 : aspis_core.field.QM31)
    (val11 : aspis_core.field.QM31)
    (val12 : aspis_core.field.QM31)
    (index_mut_back8 : aspis_core.field.QM31 → Array aspis_core.field.QM31 10#usize)
    (ht : transcript13 = reachedState H «prefix» initial 13)
    (hs : ∀ n, n ≤ 26 →
      r1_wire.SemanticTranscript.semantic_validated (dig J) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩ =
      r1_wire.SemanticTranscript.semantic_validated (dig H) (reachedState H «prefix» initial n)
        ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt «prefix» (SemanticTranscript.byteRow n)⟩) :
    beginTail12Source (dig J) «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8 =
      beginTail12Source (dig H) «prefix» transcript13 val val1 val2 val11 val12 index_mut_back8 := by
  subst transcript13
  unfold beginTail12Source
  simp only [bind_tc_eq,bind_ok]
  apply reached_bind
  intro pair hp
  rcases pair with ⟨unused,back⟩
  simp only [uncurry]
  apply reached_bind
  intro r hr
  cases r with
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  | Ok vr =>
    have hv := SemanticTranscript.validated_record_success «prefix» 13#u8 vr hr
    subst vr
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    have hs13 := hs 13 (by omega)
    have e13 : SemanticTranscript.byteRow 13 = 13#u8 := by rfl
    rw [e13] at hs13
    rw [hs13]
    apply reached_bind
    intro pair hc
    rcases pair with ⟨r,t⟩
    simp only [uncurry]
    cases r with
    | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
    | Ok q =>
      have ht := (SemanticTranscript.semantic_success H _ t _ q hc).2
      have hn := reached_next H «prefix» initial 13 (by omega)
      rw [e13] at hn
      rw [hn] at ht
      subst t
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      apply reached_bind
      intro r hr
      cases r with
      | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
      | Ok vr =>
        have hv := SemanticTranscript.validated_record_success «prefix» 14#u8 vr hr
        subst vr
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
        have hs14 := hs 14 (by omega)
        have e14 : SemanticTranscript.byteRow 14 = 14#u8 := by rfl
        rw [e14] at hs14
        rw [hs14]

#print axioms reached_beginTail12
end AspisCampaign.SemanticCode
end
