import AspisCampaignRound7Audit

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Observed
open AspisCampaign AspisCampaign.Terminal AspisCampaign.Round7
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts DecodedFirstReadUnionBound
open AspisCharge40 AspisRowStarts40
attribute [local instance] Classical.propDecidable
/-- The complete model verifier result: every address/answer, in order,
including duplicate reads and the rejected suffix, and the final verdict.
The submitted input is already known to the strategy. This is not an emitted
machine execution trace or a source refinement. -/
abbrev VerifierRun := List (Bytes × State) × Bool

/-- Full information is delivered only after all verifier reads finish.
Private extraction coins never enter a continuation. -/
inductive Strategy where
  | done
  | ask (address : Bytes) (next : State → Strategy)
  | submit (input : Input) (next : VerifierRun → Strategy)

/-- Any observation of a completed run is admitted, with no restriction on
its content or cardinality. Identity gives the maximal observation. -/
def submitObserved {O : Type} (input : Input) (obs : VerifierRun → O)
    (next : O → Strategy) : Strategy := .submit input (fun r => next (obs r))

def run (D : LiteralByteProtocol.Decoder) : Strategy → Log →
    Program Bytes State (Log × List Submission)
  | .done, pre => .done (pre, [])
  | .ask a next, pre => .ask a (fun answer =>
      run D (next answer) (pre ++ [(.attacker, (a, answer))]))
  | .submit input next, pre =>
      bind (OracleProgramRecording.record
        (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)) fun v =>
      bind (run D (next v) (pre ++ label .verifier v.1)) fun rest =>
        .done (rest.1, ⟨pre, input, v.1, v.2⟩ :: rest.2)

def counts (D : LiteralByteProtocol.Decoder) (H : Bytes → State) : Strategy → Nat × Nat
  | .done => (0, 0)
  | .ask a next => let c := counts D H (next (H a)); (c.1 + 1, c.2)
  | .submit input next =>
      let c := counts D H (next (eval H
        (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)))
      (c.1, c.2 + 1)

def Budget (D : LiteralByteProtocol.Decoder) (s : Strategy) (Q k : Nat) : Prop :=
  ∀ H : Bytes → State, (counts D H s).1 ≤ Q ∧ (counts D H s).2 ≤ k

theorem run_log (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) :
    erase (eval H (run D s pre)).2.1 = pre.map Prod.snd ++ (eval H (run D s pre)).1 := by
  induction s generalizing pre with
  | done => simp [run, eval, erase]
  | ask a next ih =>
      simp only [run, eval]
      rw [ih]
      simp only [List.map_append, List.map_cons, List.map_nil,
        List.singleton_append, List.append_assoc]
  | submit input next ih =>
      simp only [run, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil]
      rw [ih]
      simp only [List.map_append, List.append_assoc]
      rw [show (label Role.verifier
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1).map Prod.snd =
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 from
            erase_label _ _]

theorem submission_count (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) :
    (eval H (run D s pre)).2.2.length = (counts D H s).2 := by
  induction s generalizing pre with
  | done => rfl
  | ask a next ih => exact ih (H a) _
  | submit input next ih =>
      simp only [run, counts, eval_bind, OracleProgramRecording.eval_record, eval]
      simp only [List.length_cons, ih]

theorem attacker_count (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) :
    attackerCalls (eval H (run D s pre)).2.1 = attackerCalls pre + (counts D H s).1 := by
  induction s generalizing pre with
  | done => simp [run, eval, counts]
  | ask a next ih =>
      simp only [run, eval, counts]
      rw [ih]
      simp [attackerCalls, List.filter_append, List.length_append, Nat.add_assoc,
        Nat.add_comm] <;> omega
  | submit input next ih =>
      simp only [run, eval_bind, OracleProgramRecording.eval_record, eval, counts]
      rw [ih]
      simp [attackerCalls, label, List.filter_append, List.filter_map]

theorem issued_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) :
    (eval H (run D s pre)).1.length ≤
      (counts D H s).1 + 1111 * (counts D H s).2 := by
  induction s generalizing pre with
  | done => simp [run, eval, counts]
  | ask a next ih =>
      simp only [run, eval, List.length_cons, counts]
      have h := ih (H a) (pre ++ [(.attacker, (a, H a))])
      omega
  | submit input next ih =>
      simp only [run, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil, List.length_append, counts]
      have h := ih (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input))
        (pre ++ label .verifier
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1)
      have hv : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1.length ≤
          1111 := AspisR33.verifier_issued D input.stored H input.statement input.proof
      omega

theorem complete_log_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) :
    (erase (eval H (run D s [])).2.1).length ≤ Q + 1111 * k := by
  rw [run_log]
  simp only [List.map_nil, List.nil_append]
  exact (issued_budget D s H []).trans
    (Nat.add_le_add (budget H).1 (Nat.mul_le_mul_left 1111 (budget H).2))

theorem first_read_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) :
    firstReads emptyTable (eval H (run D s [])).1 ≤ Q + 1111 * k := by
  apply (AspisRec40.CallBudget.firstReads_le_length _ _).trans
  exact (issued_budget D s H []).trans
    (Nat.add_le_add (budget H).1 (Nat.mul_le_mul_left 1111 (budget H).2))

theorem collision_mass (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    lazyMean (run D s []) emptyTable (fun v => indicator
      (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q + 1111*k) v)) ≤
        BinCombinedMerkleCollision.kappa (Q + 1111*k) :=
  BinCombinedMerkleCollision.mass _ _ _ (first_read_budget D s Q k budget)

#print axioms run_log
#print axioms submission_count
#print axioms attacker_count
#print axioms issued_budget
#print axioms complete_log_budget
#print axioms first_read_budget
#print axioms collision_mass
end AspisCampaign.Observed
end
