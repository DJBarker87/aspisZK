import AspisR33ChargedWeight40
import OracleProgramLawExt
import OracleProgramReplay

/-! R33 chronological charged-prefix recovery. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variant excluded. Arbitrary terminal decisions and arbitrary prior prover reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.HitMass
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisV8PairedCommitment

/-- The entire actual prover trace and causal rows precede terminal and replay reads. -/
theorem chronological_prefix (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 =
      (eval H (ChargePrefix.charged D P)).1 ++ tail := by
  obtain ⟨tail, ht⟩ := projected_trace D d P H
  rw [ht, original_eval, verifier, AspisR33.Decision.verifier, eval_bind,
    ChargePrefix.charged_eval, ChargePrefix.base_trace, Starts.verifier, eval_bind]
  simp only [eval, List.append_nil]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

def recovered (D : LiteralByteProtocol.Decoder) (P : Prover)
    (run : RawCutProverCompiler.RunView) : RawCutProverCompiler.RunView :=
  eval (OracleProgramReplay.oracleOf run.1) (ChargePrefix.charged D P)

theorem recovered_eval (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (H : Bytes → State) :
    recovered D P (eval H (projected D d P)) = eval H (ChargePrefix.charged D P) := by
  apply OracleProgramReplay.eval_oracleOf H _ _ (FS.eval_consistent H _)
  obtain ⟨tail, he⟩ := chronological_prefix D d P H
  intro a ha
  rw [he, List.map_append]
  exact List.mem_append_left _ ha

abbrev Classifier := LiteralTranscript.Prefix → LiteralTranscript.Message →
  Table Bytes State → LiteralTranscript.Challenge → Prop

abbrev prefixHit (cls : Classifier) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (run : RawCutProverCompiler.RunView) : Prop :=
  hitsChain3 AspisRows40.FinalStarts.decFinal cls emptyTable (recovered D P run).1

theorem hit_mass (cls : Classifier) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) :
    lazyMean (projected D d P) emptyTable (fun run => indicator (prefixHit cls D P run)) =
      lazyMean (ChargePrefix.charged D P) emptyTable (fun run => indicator
        (hitsChain3 AspisRows40.FinalStarts.decFinal cls emptyTable run.1)) := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  unfold prefixHit
  rw [recovered_eval]

theorem mass_of_recovered (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover)
    (f : RawCutProverCompiler.RunView → ℚ) :
    lazyMean (projected D d P) emptyTable (fun run => f (recovered D P run)) =
      lazyMean (ChargePrefix.charged D P) emptyTable f := by
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  rw [recovered_eval]

#print axioms chronological_prefix
#print axioms recovered_eval
#print axioms hit_mass
#print axioms mass_of_recovered
end AspisR33.HitMass
end
