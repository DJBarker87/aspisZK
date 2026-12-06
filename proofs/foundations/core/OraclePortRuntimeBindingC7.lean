import AspisLib_Namespaces
import OraclePortStoredReductionC7
import OraclePortPureOutputC7
import OraclePortConsumer
import OraclePortCheckpoint
import R9PoolSavedTenModel
import OracleDecisionMultiNumeric
import RawRecordedActualAdaptiveFailureBoundBin
import RawExtractorCostComposedBin

/-! Explicit unproved execution and runtime joins for the draft headline.
Full stored inputs survive in Runtime, through the probability experiment. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortRuntimeBindingC7
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4 OraclePortStoredConsumerC7
open RawRecordedOracleExtractionMassBin

abbrev Verifier := Input → Program Bytes State Bool
abbrev Runtime := Program Bytes State (Option RunView)

def originalWith (rust : Verifier) (P : Prover) : Program Bytes State (Input × Bool) :=
  bind P fun i => bind (rust i) fun ok => .done (i,ok)

def annotatedWith (D : LiteralByteProtocol.Decoder) (rust : Verifier) (P : Prover) :=
  originalWith rust (bind (OracleProgramRecording.record (originalWith rust P)) fun v =>
    .done (enrich (build D (view v)) v.2.1))



/-- Runtime must bind the whole stored carrier and trace on every accepted
resumed run, in the same oracle world; this is stronger than a mass premise. -/
def StoredCarrierBinding (D : LiteralByteProtocol.Decoder) (rust : Verifier)
    (P : Prover) (runtime : Runtime) : Prop :=
  ∀ H : Bytes → State, ∀ run : RunView,
    (eval H runtime).2 = some run → run.2.2 = true →
      run = eval H (annotatedWith D rust (canon P))

def runtimeMass (v : View Bytes State (Option RunView)) : ℚ :=
  match v.2 with
  | none => 0
  | some run => failureMass (view run)

def deployedFailure (runtime : Runtime) : ℚ := lazyMean runtime emptyTable runtimeMass

theorem failure_nonnegative (run : RawCutProverCompiler.RunView) : 0 ≤ failureMass run := by
  unfold failureMass
  have h := mean_mono (fun coins : GSConcreteByteDecoderBank.RawCoins =>
    indicator_nonneg (run.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract run coins = none))
  simpa only [mean_const] using h


#print axioms failure_nonnegative
end AspisR1.OraclePortRuntimeBindingC7
end
