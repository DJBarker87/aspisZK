import AspisRR31VerifierCharge

/-! Exact terminal ledger, with the KS library's own gate and before-tables.
This does not assert that the ledger is empty, or charge 975 calls as starts.
It exposes precisely the remaining deterministic reduction obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round32
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1.DecodedFirstReadUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead
open AspisRR.KSSelectedScan
attribute [local instance] Classical.propDecidable

def verifierRows (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) :=
  eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)

def terminalReads (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
    List (Bytes × State) :=
  (eval H (AspisR33.dV_aspisR33 input.stored
    (LiteralTranscript.erasePrefix (verifierRows D input H).2)
    (LiteralTranscript.erase (input.proof 40)))).1

/-- EXACT list of extra decoder starts, not the 975 issued-call upper bound.
index is relative to the terminal suffix. Each site retains its before-table. -/
def terminalLedger (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) : List (Site Bytes State) :=
  scan AspisRows40.FinalStarts.decFinal 0
    (applyTrace T (verifierRows D input H).1) (terminalReads D input H)

/-- The terminal reads that a blanket per-call cap would charge again despite
being already cached at the row boundary. These are NOT extra KS starts. -/
def terminalRepeated (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) : List (Bytes × State) :=
  (terminalReads D input H).filter fun av =>
    decide ((applyTrace T (verifierRows D input H).1) av.1 ≠ none)

theorem full_weight_exact (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 =
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (verifierRows D input H).1 +
      ((terminalLedger D input H T).map
        (fun s => AspisCharge40.charge40 s.address s.before)).sum := by
  simp only [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T
    ((verifierRows D input H).1 ++ terminalReads D input H) = _
  rw [decoderFirstWeight_append]
  congr 1
  exact (ledger_eq AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 0
    (applyTrace T (verifierRows D input H).1) (terminalReads D input H)).symm

/-- The charge of a repeated read is zero for ANY table and decoder. -/
theorem cached_read_zero {X M C Y : Type}
    (dec : Dec X M C Bytes State Y) (wt : Bytes → Table Bytes State → ℚ)
    (T : Table Bytes State) (a : Bytes) (v : State) (rest : List (Bytes × State))
    (cached : T a ≠ none) :
    decoderFirstWeight dec wt T ((a,v)::rest) =
      decoderFirstWeight dec wt (put T a v) rest := by
  simp only [decoderFirstWeight, cached, false_and, if_false, zero_add]

/-- No guessed zero-tail premise: the remaining sum is stated exactly. -/
theorem full_weight_sharp_residual (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      AspisRowStarts40.verifierCharge40 +
      ((terminalLedger D input H T).map
        (fun s => AspisCharge40.charge40 s.address s.before)).sum := by
  rw [full_weight_exact]
  apply add_le_add _ (le_refl _)
  simpa only [verifierRows, AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
    AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true)
      H input.statement input.proof T

#check @terminalLedger
#check @terminalRepeated
#print axioms full_weight_exact
#print axioms cached_read_zero
#print axioms full_weight_sharp_residual
end AspisRR.Round32
end
