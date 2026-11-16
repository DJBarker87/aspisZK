import AspisDigLengthDomain

/-! Pointwise acceptance transport and uniform total-oracle averaging.
Context is arbitrary: callers may include accounts, slot, ids and instruction
layout. The failure observable retains the recorded run and private coins. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Transport
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open LengthDomain
attribute [local instance] Classical.propDecidable

/-- Erased-message congruence for R33's actual effectful model verifier,
including the computed row 33 and every terminal Merkle call. -/
theorem verifier_erasure (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ i, LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf' =
      AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf := by
  have aux (k i : Nat) (a b : LiteralTranscript.Prefix)
      (hp : LiteralTranscript.erasePrefix a = LiteralTranscript.erasePrefix b) :
      bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf' k i a)
        (fun tr => AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix tr)
          (LiteralTranscript.erase (pf' 40))) =
      bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf k i b)
        (fun tr => AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix tr)
          (LiteralTranscript.erase (pf 40))) := by
    induction k generalizing i a b with
    | zero => simp only [AspisR33.rowsR33, AspisV8R19.OracleProgramOps.bind, hp, same]
    | succ k ih =>
      have hm : LiteralTranscript.erase ((AspisR33.pr D).msg stored pf' i a) =
          LiteralTranscript.erase ((AspisR33.pr D).msg stored pf i b) := by
        by_cases hi : i = 33 <;>
          simp only [AspisR33.pr, AspisR33.protocolR33, hi, ite_true, ite_false,
            AspisR33.derived33, AspisR33.read33, hp, same]
      have hs : LiteralByteSampler.samp i a ((AspisR33.pr D).msg stored pf' i a) =
          LiteralByteSampler.samp i b ((AspisR33.pr D).msg stored pf i b) := by
        unfold LiteralByteSampler.samp LiteralTranscript.samp
        rw [hp, hm]
      simp only [AspisR33.rowsR33, AspisR33.program_bind_assoc]
      change bind (LiteralByteSampler.samp i a ((AspisR33.pr D).msg stored pf' i a)).toProgram _ =
        bind (LiteralByteSampler.samp i b ((AspisR33.pr D).msg stored pf i b)).toProgram _
      rw [hs]
      congr 1
      funext c
      apply ih
      rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, hp, hm]
  exact aux 40 0 _ _ rfl

/-- The unchanged effectful R33 model verifier on the supplied input. -/
def ModelAccepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (input : Input) : Prop :=
  (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).2 = true

theorem experiment_acceptance (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    (eval H (AspisR33.exp D P)).2.2 = true ↔ ModelAccepts D H (eval H P).2 := by
  simp only [AspisR33.exp, AspisR33.HitMass.projected, eval_bind, eval, ModelAccepts]
  rw [AspisR33.HitMass.recorded_eval, AspisR33.HitMass.original_eval, canon_eval]
  change (eval H (AspisR33.Decision.verifier D (eval H P).2.stored
    (AspisR33.dV_aspisR33 (eval H P).2.stored) (eval H P).2.statement
    (R16CanonReduction.proof (eval H P).2.proof))).2 = true ↔ _
  rw [verifier_erasure D _ _ _ _ (R16CanonReduction.erase_proof _)]
  rfl

/-- The extractor failure concerns the same public statement that the supplied
Rust acceptance predicate settles. No change of statement is made by recording. -/
theorem settling_statement (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    (eval H (AspisR33.exp D P)).2.1.1 = (eval H P).2.statement := by
  simp only [AspisR33.exp, AspisR33.HitMass.projected, eval_bind, eval]
  rw [AspisR33.HitMass.recorded_eval, AspisR33.HitMass.original_eval, canon_eval]
  rfl

/-- Rust acceptance intersected with the existing private-coin extraction
failure event. The run is exactly exp D P, including its complete query log. -/
def rustFailureMass {Context : Type} (RustAccepts : Context → (Bytes → State) → Input → Prop)
    (context : Context) (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
    indicator (RustAccepts context H (eval H P).2 ∧
      RawRecordedPublicSpendExtractorBin.extract (eval H (AspisR33.exp D P)) coins = none))

/-- All H and all input/context values in the refinement premise. The finite
average ranges over EVERY total table on lengthLimit P, without conditioning.
The fallback is arbitrary and universally quantified. -/
theorem transport {Context : Type}
    (RustAccepts : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover)
    (MerkleFact_inputLength : LengthDomain.MerkleFact_inputLength)
    (refines : ∀ context H input, RustAccepts context H input → ModelAccepts D H input)
    (context : Context) (fallback : State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass RustAccepts context D P
        (extend (domain (lengthLimit P)) H fallback)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass := by
  have pointwise : ∀ H : Bytes → State,
      rustFailureMass RustAccepts context D P H ≤
        RawRecordedOracleExtractionMassBin.failureMass (eval H (AspisR33.exp D P)) := by
    intro H
    apply mean_mono
    intro coins
    apply indicator_mono
    rintro ⟨ha,hf⟩
    exact ⟨(experiment_acceptance D P H).mpr (refines context H _ ha),hf⟩
  calc
    _ ≤ mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
        RawRecordedOracleExtractionMassBin.failureMass
          (eval (extend (domain (lengthLimit P)) H fallback) (AspisR33.exp D P))) := by
      apply mean_mono
      intro H
      exact pointwise _
    _ = _ := finite_support_oracle_law (AspisR33.exp D P) _
      (experiment_domain MerkleFact_inputLength D P) fallback _

/-- The transport does not change P or its budget Q. The established model
first-read charge remains Q+1111 on every oracle, including every finite table
used above. No verifier call is charged to the adversary a second time. -/
theorem same_query_budget (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    FS.firstReads (fun _ => none)
      (eval H (AspisR33.exp D P)).1 ≤ Q+1111 :=
  AspisR33.projected_first_reads D P Q hq H

#print axioms verifier_erasure
#print axioms experiment_acceptance
#print axioms settling_statement
#print axioms transport
#print axioms same_query_budget
end AspisRefine.Transport
