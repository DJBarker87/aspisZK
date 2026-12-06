import AspisRR224Exp
import AspisRR224Reused

/-! Round 224, item 2 (continued): the charged run's log and forged first cells against `genN`.

* `rows_log_erase_congr`: the log of the 40 row samplers reads the proof only through erased messages.
* `genN_log_rows`: the log of `genN` is the game's log, the log of the rows of the raw forgery, and the
  decision's log.
* `charged_log_prefix`: the log of the charged run of `prodN tape C` is the game's log followed by the log
  of the rows of the raw forgery; hence a prefix of the log of `genN`.
* `forgedFirst_prodN`: round 219's `forgedFirst` for `prodN tape C` is the first cell of row `n` of the chain of the raw forgery. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round196 AspisRR.Round223
attribute [local instance] Classical.propDecidable

theorem rows_log_erase_congr (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    (eval H (rowsR33 (pr D) stored pf' 40 0 ⟨pub, []⟩)).1 =
      (eval H (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩)).1 := by
  have h1 : eval H (rowsR33 (pr D) stored pf' 40 0 ⟨pub, []⟩) = _ :=
    rows_eval (pr D) stored H pub pf' 40 0
  have h2 : eval H (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) = _ :=
    rows_eval (pr D) stored H pub pf 40 0
  rw [congrArg Prod.fst h1, congrArg Prod.fst h2]
  have hc : ∀ j, chainR33 (pr D) stored H pub pf' j = chainR33 (pr D) stored H pub pf j :=
    fun j => chain_erase_congr D stored H pub pf pf' hpf j
  simp only [hc]

theorem genN_log_rows {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (genN tape C D)).1 = (run H (gameN tape C)).1 ++
      ((eval H (rowsR33 (pr D) (run H (gameN tape C)).2.1.forgery.stored
          (run H (gameN tape C)).2.1.forgery.proof 40 0
          ⟨(run H (gameN tape C)).2.1.forgery.statement, []⟩)).1 ++
        (eval H (dV_aspisR33 (run H (gameN tape C)).2.1.forgery.stored
          (LiteralTranscript.erasePrefix (eval H (rowsR33 (pr D)
            (run H (gameN tape C)).2.1.forgery.stored
            (run H (gameN tape C)).2.1.forgery.proof 40 0
            ⟨(run H (gameN tape C)).2.1.forgery.statement, []⟩)).2)
          (LiteralTranscript.erase ((run H (gameN tape C)).2.1.forgery.proof 40)))).1) := by
  have hfull := (run_experiment_full D H (gameN tape C)).1
  rw [genN_eq, hfull]
  unfold verLog HitMass.verifier Decision.verifier
  rw [eval_bind]

theorem charged_log_prefix {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (ChargePrefix.charged D (RoundKS1.prodN tape C))).1 =
      (run H (gameN tape C)).1 ++
        (eval H (rowsR33 (pr D) (run H (gameN tape C)).2.1.forgery.stored
          (run H (gameN tape C)).2.1.forgery.proof 40 0
          ⟨(run H (gameN tape C)).2.1.forgery.statement, []⟩)).1 := by
  have ev := RoundKS1.prodN_eval tape C H
  rw [ChargePrefix.charged_eval, ChargePrefix.base_trace, canon_eval, ev]
  simp only [Starts.verifier, eval_bind, eval, List.append_nil]
  have := rows_log_erase_congr D (run H (gameN tape C)).2.1.forgery.stored H
    (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof
    (R16CanonReduction.proof (run H (gameN tape C)).2.1.forgery.proof)
    (fun j _ => R16CanonReduction.erase_proof _ j)
  simp only [canonInput, gameN] at this ⊢
  rw [this]

theorem forgedFirst_prodN {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (k : Nat) :
    AspisRR.Round219.forgedFirst D (RoundKS1.prodN tape C) H k =
      firstCell (chainR33 (pr D) (run H (gameN tape C)).2.1.forgery.stored H
        (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof k) := by
  have ev := RoundKS1.prodN_eval tape C H
  unfold AspisRR.Round219.forgedFirst
  rw [ChargePrefix.charged_eval, ChargePrefix.base_eval, canon_eval, ev]
  simp only [canonInput, gameN]
  congr 1
  apply chain_erase_congr
  intro j _
  simp only [RawCutTranscriptRun.proof, CanonicalCutEnrichedTranscript.erase_enrichMessage]
  exact R16CanonReduction.erase_proof _ j

#print axioms rows_log_erase_congr
#print axioms genN_log_rows
#print axioms charged_log_prefix
#print axioms forgedFirst_prodN
end AspisRR.Round224
end
