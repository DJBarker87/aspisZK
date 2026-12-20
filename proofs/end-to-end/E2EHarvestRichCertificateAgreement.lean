import E2EHarvestRichSharedSchedule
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

open verifier.candidate.one_tx

theorem certificate_agreement (H K : Oracle) (s : State) (certificate : Slice U8)
    (current : aspis_core.field.wide_exact.WideExact) (hc : CanonE current)
    (same : finalRoundSchedule H certificate 6 0 s = finalRoundSchedule K certificate 6 0 s) :
    final_rounds (dig H) ⟨bytesOf s,()⟩ certificate current =
    final_rounds (dig K) ⟨bytesOf s,()⟩ certificate current := by
  have h := final_rounds_refines H s certificate current hc
  have k := final_rounds_refines K s certificate current hc
  rw [same] at h
  cases e : finalRoundSchedule K certificate 6 0 s with
  | abort => rw [e] at h k; exact h.trans k.symm
  | parse _ => rw [e] at h k; exact h.trans k.symm
  | done rounds state =>
    rw [e] at h k
    obtain ⟨z,r,run,cz,cr,_,ez,er⟩ := h
    obtain ⟨w,t,other,cw,ct,_,ew,et⟩ := k
    have eq : r = t := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem (by simp)
      intro j hj _
      have lt : j < 6 := by simpa using hj
      let a : Fin 6 := ⟨j,lt⟩
      exact Relation.absQM31_injective_on _ _ (cr a) (ct a) ((er a).trans (et a).symm)
    rw [run,other,eq,Relation.absE_injective_on z w cz cw (ez.trans ew.symm)]

#print axioms certificate_agreement

end AspisE2E.PortH.G1.Labelled
