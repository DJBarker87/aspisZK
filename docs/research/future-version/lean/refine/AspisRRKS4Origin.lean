import AspisRRKS3Campaign
import AspisR33Experiment

/-! RR-KS round 4, step 1: the campaign log split by ORIGIN.

A campaign log is the concatenation, over the `k` submissions, of the adversary's own reads for
that submission and the reads of the verifier pass that follows.  `advReads` counts the
ADVERSARY-origin reads (the adversary's own segments, nothing else).  Every verifier pass has at
most 1111 reads (`pass_length`, from `AspisR33.verifier_issued`).  Hence

* the length of the whole log is at most `advReads + k * 1111` (`camp_length_origin`);
* the decoded first-read weight of the whole log is at most
  `advReads * capMax + k * (verifierCharge40 + 1111 * capMax)` (`camp_weight_origin`).

The verifier-origin reads of one pass are charged `verifierCharge40` for the row reads (once per
pass, `AspisRR.RoundKS3.pass_weight`) and `capMax` for each of the at most 1111 reads of the pass;
no bound is proved that charges the Merkle-tail reads of a pass at less than `capMax` each.  The
single-pass proof does not charge those reads because they follow the charged prefix of their own
pass (`AspisR33.ChargePrefix.charged` is the adversary's reads and the 40 rows).  In a campaign,
the tail reads of pass `j` lie in the log of every later prefix prover (`pre_succ_log`), so a later
submission's classifier event ranges over them. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS4
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS3
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40
  AspisPerStep.RowStarts.capMax

/-- The number of ADVERSARY-origin reads of a campaign run: the adversary's own segments only. -/
def advReads (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (H : Bytes → State) :
    Nat → List (Bytes × State) → List (Input × Bool) → Nat
  | 0, _, _ => 0
  | n+1, L, h =>
      (eval H (A L h)).1.length +
        advReads D d A H n (L ++ (eval H (HitMass.original D d (A L h))).1)
          (h ++ [(eval H (HitMass.original D d (A L h))).2])

/-- Every verifier pass has at most 1111 reads. -/
theorem pass_length (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
    (eval H (HitMass.verifier D AspisR33.dV_aspisR33 input)).1.length ≤ 1111 := by
  unfold HitMass.verifier
  exact AspisR33.verifier_issued D input.stored H input.statement input.proof

/-- One submission's reads: the adversary's own plus at most 1111 of the pass. -/
theorem original_length_origin (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (HitMass.original D AspisR33.dV_aspisR33 P)).1.length ≤
      (eval H P).1.length + 1111 := by
  rw [HitMass.original_eval, List.length_append]
  exact Nat.add_le_add_left (pass_length D _ H) _

/-- One submission's decoded first-read weight, by origin. -/
theorem original_weight_origin (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (HitMass.original D AspisR33.dV_aspisR33 P)).1 ≤
      ((eval H P).1.length : ℚ) * AspisPerStep.RowStarts.capMax +
        (AspisRowStarts40.verifierCharge40 + 1111 * AspisPerStep.RowStarts.capMax) := by
  have h1 := original_weight D P H T
  have h2 : (((eval H (HitMass.original D AspisR33.dV_aspisR33 P)).1.length : Nat) : ℚ) ≤
      ((eval H P).1.length : ℚ) + 1111 := by
    exact_mod_cast original_length_origin D P H
  have h3 := mul_le_mul_of_nonneg_right h2 AspisPerStep.RowStarts.capMax_nonneg
  nlinarith

theorem camp_length_origin (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      (eval H (camp D AspisR33.dV_aspisR33 A n L h)).1.length ≤
        advReads D AspisR33.dV_aspisR33 A H n L h + n * 1111 := by
  intro n
  induction n with
  | zero => intro L h; simp [camp, eval, advReads]
  | succ n ih =>
      intro L h
      rw [camp_log_succ, List.length_append]
      have h1 := original_length_origin D (A L h) H
      have h2 := ih (L ++ (eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
        (h ++ [(eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).2])
      simp only [advReads]
      nlinarith

/-- THE PER-ORIGIN WEIGHT.  The decoded first-read weight of the whole campaign log is at most
`advReads * capMax` for the adversary's own reads plus `verifierCharge40 + 1111 * capMax` for each
verifier pass. -/
theorem camp_weight_origin (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool))
      (T : Table Bytes State),
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (camp D AspisR33.dV_aspisR33 A n L h)).1 ≤
      (advReads D AspisR33.dV_aspisR33 A H n L h : ℚ) * AspisPerStep.RowStarts.capMax +
        (n : ℚ) * (AspisRowStarts40.verifierCharge40 + 1111 * AspisPerStep.RowStarts.capMax) := by
  intro n
  induction n with
  | zero =>
      intro L h T
      simp [camp, eval, decoderFirstWeight, advReads]
  | succ n ih =>
      intro L h T
      rw [camp_log_succ, decoderFirstWeight_append]
      have h1 := original_weight_origin D (A L h) H T
      have h2 := ih (L ++ (eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
        (h ++ [(eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).2])
        (applyTrace T (eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
      simp only [advReads]
      push_cast
      nlinarith

/-- The pass reads of the first submission lie in the log of the second prefix prover. -/
theorem pre_succ_log (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (H : Bytes → State) (L : List (Bytes × State)) (h : List (Input × Bool)) (n : Nat) :
    (eval H (pre D d A (n+1) L h)).1 =
      (eval H (HitMass.original D d (A L h))).1 ++
        (eval H (pre D d A n (L ++ (eval H (HitMass.original D d (A L h))).1)
          (h ++ [(eval H (HitMass.original D d (A L h))).2]))).1 := by
  simp only [pre, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]

#print axioms pass_length
#print axioms original_length_origin
#print axioms original_weight_origin
#print axioms camp_length_origin
#print axioms camp_weight_origin
#print axioms pre_succ_log
end AspisRR.RoundKS4
end
