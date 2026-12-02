import AspisRR163Witness
import AspisRR163PreludeS7Core

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] sample inputs readAll callCode

def prefixLog (H : Bytes → State) : List (Bytes × State) :=
  sampleLog H 0 ++ (firstTrack H).1 ++ sampleLog H 1 ++ (secondTrack H).1 ++ [(probe,H probe)]
def prelude (f : Input) := VisitTrace.game sample callCode Round155.tape Round155.tape
  (adv f) 0 [] [] 0 initial

theorem prelude_actual (f : Input) (H : Bytes → State) :
    (run H (prelude f)).1 = prefixLog H ∧
      (run H (prelude f)).2.1 = outcome f (secondTrack H).2.1 (H probe) := by
  simpa only [prelude,adv,Round163PreludeS7Core.prelude,Round163CampaignS7Core.adv,
    firstHistory,firstTrack,afterFirst,nextHistory,secondTrack,prefixLog,outcome] using
    Round163PreludeS7Core.actual sample callCode initial probe
      (Round155.fallback Round155.fixedPublic) f H Round155.fixedPublic
      (sampleLog H) (sampled H) (sampled_eval H)

/-- A verifier-suffix cut is a cut of the same experiment with full calls. -/
theorem suffix_cut (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H
      (Round154.Toy.finish (run H G).2.1
        (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (run H G).2.1.forgery))
      (run H G).1 (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)).2.2.2) :
    f ∈ Round72.cuts H (VisitTrace.experiment D AspisR33.dV_aspisR33 G) [] [] := by
  have eq := Round97.cuts_seq H G
    (fun o => Round154.Toy.finish o (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery)) [] []
  simp only [List.map_nil,List.nil_append] at eq
  have shape : VisitTrace.experiment D AspisR33.dV_aspisR33 G =
      seq G (fun o => Round154.Toy.finish o
        (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery)) := by
    simp only [VisitTrace.experiment,Round154.Toy.finish_eq]
  rw [shape,eq]
  apply List.mem_append_right
  have calls := congrArg (fun r => r.2.2.2) (Round97.run_seq H G
    (fun o => Round154.Toy.finish o (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery)))
  simp only [Round154.Toy.finish_properties,List.append_nil] at calls
  rw [shape,calls] at mem
  simpa only [Round154.Toy.finish_properties] using mem

#print axioms prelude_actual
#print axioms suffix_cut
end AspisRR.Round163
end
