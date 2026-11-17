import AspisRR30SamplerAttachment
import AspisRRRootSplit

/-! Exact complete-log failure-event law at the repaired operational
interpreter. This transports the event, not an unproved small failure mass.
In particular it does not infer a final classifier hit from KSFailure. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.HonestIdeal
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}

/-- Every score of the output AND complete oracle log has the same law.
Private instrumentation and origin tags are analysis-only. -/
theorem observed_run_score (P : Trace Tape (Outcome × Bool))
    (score : Run → ℚ) :
    lazyMean (observe P) emptyTable (fun r => score (r.2.log,r.2.output)) =
      lazyMean (erase P) emptyTable score := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [eval_observe]
  change score ((run H P).1,(run H P).2.1) = score (eval H (erase P))
  rw [run_projection]

/-- FreshKS, including the extractor on its OWN full log, is transported to
exactly the witness-free joint operational run. The only Prop premises are
the existing valid-sampler and operational-realization contracts. -/
theorem operational_freshKS_mass (n : Nat)
    (sample : Nat → Fin n → Program Bytes State (Public × Witness))
    (valid : ∀ i s, ValidSample (sample i s))
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (realization : OperationalRealizationFixed n code sim)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (produced : Run → List State) :
    let P := experiment D d (game (fun i s => publicOnly (sample i s)) code nc pc
      adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    lazyMean (observe P) emptyTable
        (fun r => coinScore (AspisRR.RootSplit.FreshKS produced) (r.2.log,r.2.output)) =
      lazyMean (AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
        ⟨emptyTable,[],[]⟩)) emptyTable (coinScore (AspisRR.RootSplit.FreshKS produced)) := by
  intro P
  rw [observed_run_score]
  rw [operational_endpoint n sample valid code sim realization nc pc adv D d]

#check @observed_run_score
#print axioms observed_run_score
#check @operational_freshKS_mass
#print axioms operational_freshKS_mass
end AspisRR.VisitTrace
end
