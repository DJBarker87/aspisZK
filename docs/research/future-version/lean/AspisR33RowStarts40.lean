import AspisRowStarts40
import AspisR33Effective

/-! R33 causal weighted rows. Model only: deployed packed `verify_hooked`,
two-fold schedule; `verify_with_certificate` and one-fold variant excluded.
All numeric charges are the OLD definitions. No query or freshness premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.RowStarts40
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 DecodedFirstReadUnionBound AspisPerStep.WeightedFirstRead
open AspisCharge40 AspisRowStarts40

theorem row_weight40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (n : Nat) (hn : n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (chainR33 (pr D) s H pub pf n).toProgram).1 ≤ rowCharge40 n := by
  rw [chain_effective]
  exact AspisRowStarts40.row_weight40 D H pub _ n hn T

theorem rows_weight40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (ns : List Nat) (hns : ∀ n ∈ ns, n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (ns.map (fun n => (eval H (chainR33 (pr D) s H pub pf n).toProgram).1)).flatten ≤
        (ns.map rowCharge40).sum := by
  simp only [chain_effective]
  exact AspisRowStarts40.rows_weight40 D H pub _ ns hns T

theorem verifier_weight40 (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : RawCutProverCompiler.Proof) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (Starts.verifier D s d pub pf)).1 ≤ verifierCharge40 := by
  rw [starts_effective]
  exact AspisRowStarts40.verifier_weight40 D d H pub _ T

#print axioms row_weight40
#print axioms rows_weight40
#print axioms verifier_weight40
end AspisR33.RowStarts40
end
