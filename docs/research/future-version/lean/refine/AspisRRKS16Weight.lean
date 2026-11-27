import AspisRRKS15Pass

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS16
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40 AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4 AspisRR.RoundKS5 AspisRR.RoundKS7
attribute [local instance] Classical.propDecidable

theorem campP_eval (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      eval H (campP D d A n L h) =
        ((eval H (camp D d A n L h)).1,
          ((eval H (camp D d A n L h)).2,
            advReads D d A H n L h)) := by
  intro n
  induction n with
  | zero => intro L h; simp [campP, camp, eval, advReads]
  | succ n ih =>
    intro L h
    have e := ih (L ++ (eval H (A L h)).1 ++ (eval H (HitMass.verifier D d
        (eval H (A L h)).2)).1) (h ++ [((eval H (A L h)).2, (eval H (HitMass.verifier D
        d (eval H (A L h)).2)).2)])
    simp only [campP, camp, advReads, eval_bind, AspisR1.OracleProgramRecording.eval_record,
      eval, List.append_nil, HitMass.original_eval, List.append_assoc] at e ⊢
    rw [e]

/-- THE EXPECTED CAMPAIGN WEIGHT.  If every verifier pass has expected weight at most `P` at every
table, the expected weight of the whole campaign trace, less `capMax` per adversary read, is at most
`k * P`; the adversary's reads are charged `capMax` each pathwise (`trace_weight_le_length`). -/
theorem campP_expected (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (P : ℚ)
    (hP : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
        (AspisR33.HitMass.verifier D d input) T ≤ P) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) (T : Table Bytes State),
      expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
        (campP D d A n L h) T ≤ (n : ℚ) * P := by
  intro n
  induction n with
  | zero =>
    intro L h T
    simp [campP, expWc_done]
  | succ n ih =>
    intro L h T
    unfold campP
    rw [expWc_bind_record]
    have key : ∀ v : View Bytes State Input,
        dfw T v.1 + expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
          (AspisV8R19.OracleProgramOps.bind
            (AspisR1.OracleProgramRecording.record
              (AspisR33.HitMass.verifier D d v.2))
            fun rv => AspisV8R19.OracleProgramOps.bind
              (campP D d A n (L ++ (v.1 ++ rv.1)) (h ++ [(v.2, rv.2)]))
              fun rest => Program.done
                ((L ++ (v.1 ++ rv.1), (v.2, rv.2)) :: rest.1, v.1.length + rest.2))
          (applyTrace T v.1) ≤ ((n + 1 : Nat) : ℚ) * P := by
      intro v
      rw [expWc_bind_record]
      have hw : ∀ w : View Bytes State Bool,
          dfw (applyTrace T v.1) w.1 +
            expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
              (AspisV8R19.OracleProgramOps.bind
                (campP D d A n (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]))
                fun rest => Program.done
                  ((L ++ (v.1 ++ w.1), (v.2, w.2)) :: rest.1, v.1.length + rest.2))
              (applyTrace (applyTrace T v.1) w.1) ≤
            dfw (applyTrace T v.1) w.1 + ((n : ℚ) * P - capMax * (v.1.length : ℚ)) := by
        intro w
        rw [expWc_bind]
        have e : lazyMean (campP D d A n (L ++ (v.1 ++ w.1))
            (h ++ [(v.2, w.2)])) (applyTrace (applyTrace T v.1) w.1)
            (fun u => dfw (applyTrace (applyTrace T v.1) w.1) u.1 +
              expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
                (Program.done ((L ++ (v.1 ++ w.1), (v.2, w.2)) :: u.2.1,
                  v.1.length + u.2.2)) (applyTrace (applyTrace (applyTrace T v.1) w.1) u.1)) =
            expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
              (campP D d A n (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]))
              (applyTrace (applyTrace T v.1) w.1) + (- (capMax * (v.1.length : ℚ))) := by
          simp only [expWc_done]
          unfold expWc
          rw [← lazyMean_const (campP D d A n (L ++ (v.1 ++ w.1))
            (h ++ [(v.2, w.2)])) (applyTrace (applyTrace T v.1) w.1) (- (capMax * (v.1.length : ℚ))),
            ← lazyMean_add]
          apply lazyMean_congr
          intro u
          push_cast
          ring
        have hih := ih (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]) (applyTrace (applyTrace T v.1) w.1)
        rw [e]
        linarith
      have hV := hP D v.2 (applyTrace T v.1)
      have step : lazyMean (AspisR33.HitMass.verifier D d v.2)
          (applyTrace T v.1) (fun w => dfw (applyTrace T v.1) w.1 +
            expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
              (AspisV8R19.OracleProgramOps.bind
                (campP D d A n (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]))
                fun rest => Program.done
                  ((L ++ (v.1 ++ w.1), (v.2, w.2)) :: rest.1, v.1.length + rest.2))
              (applyTrace (applyTrace T v.1) w.1)) ≤
          expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
            (AspisR33.HitMass.verifier D d v.2) (applyTrace T v.1) +
            ((n : ℚ) * P - capMax * (v.1.length : ℚ)) := by
        calc _ ≤ lazyMean (AspisR33.HitMass.verifier D d v.2)
              (applyTrace T v.1) (fun w => dfw (applyTrace T v.1) w.1 +
                ((n : ℚ) * P - capMax * (v.1.length : ℚ))) := lazyMean_mono _ _ hw
          _ = _ := by
            rw [lazyMean_add, lazyMean_const]
            rfl
      have hlen := trace_weight_le_length T v.1
      have hcm : ((n + 1 : Nat) : ℚ) * P = (n : ℚ) * P + P := by push_cast; ring
      have e2 : capMax = AspisPerStep.RowStarts.capMax := rfl
      rw [hcm]
      have hlen' : dfw T v.1 ≤ (v.1.length : ℚ) * capMax := hlen
      linarith
    calc _ ≤ lazyMean (A L h) T (fun _ => ((n + 1 : Nat) : ℚ) * P) :=
          lazyMean_mono _ _ (fun v => key v)
      _ = _ := lazyMean_const _ _ _

theorem nodeC_expected (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
    expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
      (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) input) T ≤
      AspisRowStarts40.verifierCharge40 := by
  unfold expW
  apply lazyMean_trace_le
  apply weightedReadsBound_of_traces
  intro H
  exact AspisRR.RoundKS15.nodeC_pass_weight D input (complete T H) T

#print axioms campP_eval
#print axioms campP_expected
#print axioms nodeC_expected
end AspisRR.RoundKS16
end
