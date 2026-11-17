import AspisRR23Execution
import AspisRRHonestIdeal

/-! Analysis-only private execution. The public projection here is the existing
CallRecord (including its chronological log), not a claim that every record
coordinate is sent over the wire. The adversary receives only reply; KS receives
the ordinary combined log and final forgery. No claim of private-run independence
of the record's distribution is made. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired.NonLeak
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}

/-- Erase only the independent instrumented private execution. -/
def publicProjection (r : JointCall Tape) : AspisRR.CallRecord := r.toCallRecord

def adversaryView (r : JointCall Tape) : Reply := (publicProjection r).reply

/-- The remaining run contains all subsequent A, S and verifier reads. -/
def recordRun (before : List (Bytes × State)) (r : AspisRR.CallRecord)
    (after : Run) : Run := (before ++ r.log ++ after.1, after.2)

def extractorInput (before : List (Bytes × State)) (r : JointCall Tape)
    (after : Run) : RawCutProverCompiler.RunView :=
  extractorView (recordRun before (publicProjection r) after)

theorem adversary_factors :
    (adversaryView : JointCall Tape → Reply) =
      (fun r : AspisRR.CallRecord => r.reply) ∘ publicProjection := rfl

theorem extractor_factors (before : List (Bytes × State)) (after : Run) :
    (fun r : JointCall Tape => extractorInput before r after) =
      (fun r : AspisRR.CallRecord => extractorView (recordRun before r after)) ∘
        publicProjection := rfl

theorem same_projection (r s : JointCall Tape)
    (same : publicProjection r = publicProjection s)
    (before : List (Bytes × State)) (after : Run) :
    adversaryView r = adversaryView s ∧
      extractorInput before r after = extractorInput before s after := by
  constructor
  · exact congrArg AspisRR.CallRecord.reply same
  · exact congrArg (fun p => extractorView (recordRun before p after)) same

/-- This is the actual operational publication, not a freely supplied observer.
Program equality preserves every read before any adaptive continuation runs. -/
theorem operational_continuation {O : Type} (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (realization : OperationalRealizationFixed n code sim)
    (t : Fin n) (x : Public) (h : History)
    (next : Reply → Program Bytes State O) :
    bind (sim t x h) next =
      bind (code t x h) (fun r => next ((publicProjection r).reply)) := by
  rw [realization.2 t x h, AspisR33.program_bind_assoc]
  rfl

/-- Provider identifies the KS prefix with the SAME code's ordinary query
trace, including rejected and cached work. No private execution is read. -/
theorem operational_extractor_input (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (t : Fin n) (x : Public) (h : History) (H : Bytes → State) (after : Run) :
    extractorInput h.log (eval (complete h.table H) (code t x h)).2 after =
      extractorView (h.log ++ (eval (complete h.table H) (code t x h)).1 ++ after.1,
        after.2) := by
  unfold extractorInput recordRun publicProjection
  rw [(provider.2 t x h H).1]

/-- The actual adversary continuation and verifier run on a projected-record
Program. Equality is before interpretation, so KS's complete input, including
all prefix/suffix reads, is equal for every oracle and extractor coin. -/
theorem operational_KS_continuation (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (realization : OperationalRealizationFixed n code sim)
    (t : Fin n) (x : Public) (h : History)
    (next : Reply → Program Bytes State Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    extractorView (eval H (experiment D d (bind (sim t x h) next))) =
      extractorView (eval H (experiment D d
        (bind (bind (code t x h) (fun r => .done (publicProjection r)))
          (fun r => next r.reply)))) := by
  rw [operational_continuation n code sim realization t x h next,
    AspisR33.program_bind_assoc]
  rfl

#check @operational_KS_continuation
#print axioms operational_KS_continuation
#check @adversary_factors
#print axioms adversary_factors
#check @extractor_factors
#print axioms extractor_factors
#check @same_projection
#print axioms same_projection
#check @operational_continuation
#print axioms operational_continuation
#check @operational_extractor_input
#print axioms operational_extractor_input
end AspisRR.Repaired.NonLeak
end
