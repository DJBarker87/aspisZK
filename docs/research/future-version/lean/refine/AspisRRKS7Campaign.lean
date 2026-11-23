import AspisRRKS7Label
import AspisRRKS5Campaign

/-! RR-KS round 7, step 2: the campaign in the expected-weight accounting, reduced to the expected
weight of ONE verifier pass.

Round 5 charged every verifier pass `verifierCharge40 + 909 * capMax` by a pathwise bound.  Here the
decoded first-read bound is used in its expected-weight form (`weighted_first_read_bound_expect`),
so a pass may be charged by its expected trace weight under the lazy oracle.

* `lazyMean_bind`, `lazyMean_record`, `expWc_bind`: chain rules of the lazy law.
* `PassExpected P`: for every decoder, every input and EVERY table, the expected trace weight
  (`expW`) of the verifier pass `HitMass.verifier D dV_aspisR33 input` is at most `P`.
* `pass_expected_pathwise`: `PassExpected (verifierCharge40 + 909 * capMax)`, from round 5's
  pathwise bound (`pass_weight2`).  So the premise of the theorems below is satisfiable, and at this
  value they restate round 5.
* `campP`: the campaign program with the adversary's reads counted separately; `campP_eval` says it
  has the trace, outcome and `advReads` of `camp`.
* `campP_expected`: the expected campaign weight, less `capMax` per adversary read, is at most
  `k * P`.
* `camp_hit_mass_expect`, `campaign_attacker_count3`: the classifier-hit mass of the campaign log is
  at most `Q * capMax + k * P`, and the campaign win probability at most
  `kappa (Q + (k+1)*1111) + (Q * capMax + k * (P + 2^-126 + 2^-454 ... ))`, for every `P` with
  `PassExpected P`.

`PassExpected P` for `P` below `verifierCharge40 + 909 * capMax` is NOT proved here.  Nothing
constrains what the adversary submits or reads; `Q` bounds the adversary's own reads as in round 5. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS7
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4 AspisRR.RoundKS5
attribute [local instance] Classical.propDecidable

/-- The chain rule of the lazy law for `bind`. -/
theorem lazyMean_bind {I A O R : Type} [DecidableEq I] [Fintype A]
    (p : Program I A O) (next : O → Program I A R) (t : Table I A)
    (score : View I A R → ℚ) :
    lazyMean (AspisV8R19.OracleProgramOps.bind p next) t score = lazyMean p t (fun r =>
      lazyMean (next r.2) (applyTrace t r.1) (fun s => score (r.1 ++ s.1, s.2))) := by
  induction p generalizing t score with
  | done x => rfl
  | ask input tail ih =>
    cases hit : t input with
    | some answer =>
      simp only [AspisV8R19.OracleProgramOps.bind, lazyMean, hit]
      rw [ih]
      simp only [applyTrace, put_self t input answer hit]
      rfl
    | none =>
      simp only [AspisV8R19.OracleProgramOps.bind, lazyMean, hit]
      apply mean_congr
      intro answer
      rw [ih]
      rfl

theorem lazyMean_record {I A O : Type} [DecidableEq I] [Fintype A]
    (p : Program I A O) (t : Table I A) (score : View I A (View I A O) → ℚ) :
    lazyMean (AspisR1.OracleProgramRecording.record p) t score =
      lazyMean p t (fun v => score (v.1, v)) := by
  induction p generalizing t score with
  | done x => rfl
  | ask input tail ih =>
    cases hit : t input with
    | some answer =>
      simp only [AspisR1.OracleProgramRecording.record, lazyMean, hit]
      rw [lazyMean_bind]
      simp only [lazyMean, List.append_nil]
      rw [ih answer]
    | none =>
      simp only [AspisR1.OracleProgramRecording.record, lazyMean, hit]
      apply mean_congr
      intro answer
      rw [lazyMean_bind]
      simp only [lazyMean, List.append_nil]
      rw [ih answer]

/-- The concrete trace weight of the campaign accounting. -/
abbrev dfw (T : Table Bytes State) (tr : List (Bytes × State)) : ℚ :=
  decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T tr

/-- The expected trace weight of `q` from `t`, less a cost `c` of the outcome. -/
def expWc {O : Type} (c : O → ℚ) (q : Program Bytes State O) (t : Table Bytes State) : ℚ :=
  lazyMean q t (fun v => dfw t v.1 - c v.2)

theorem expWc_done {O : Type} (c : O → ℚ) (o : O) (t : Table Bytes State) :
    expWc c (.done o) t = - c o := by
  simp [expWc, lazyMean, decoderFirstWeight]

theorem expWc_bind {O R : Type} (c : R → ℚ) (p : Program Bytes State O)
    (next : O → Program Bytes State R) (t : Table Bytes State) :
    expWc c (AspisV8R19.OracleProgramOps.bind p next) t = lazyMean p t (fun v =>
      dfw t v.1 + expWc c (next v.2) (applyTrace t v.1)) := by
  unfold expWc
  rw [lazyMean_bind]
  apply lazyMean_congr
  intro v
  have e : ∀ s : View Bytes State R, dfw t (v.1 ++ s.1) - c s.2 =
      dfw t v.1 + (dfw (applyTrace t v.1) s.1 - c s.2) := by
    intro s
    rw [dfw, decoderFirstWeight_append]
    ring
  rw [lazyMean_congr _ _ (fun s => e s), lazyMean_add, lazyMean_const]

theorem expWc_bind_record {O R : Type} (c : R → ℚ) (X : Program Bytes State O)
    (f : View Bytes State O → Program Bytes State R) (t : Table Bytes State) :
    expWc c (AspisV8R19.OracleProgramOps.bind (AspisR1.OracleProgramRecording.record X) f) t =
      lazyMean X t (fun v => dfw t v.1 + expWc c (f v) (applyTrace t v.1)) := by
  rw [expWc_bind, lazyMean_record]

/-- The expected-weight bound of a verifier pass at every table. -/
def PassExpected (P : ℚ) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
    expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input) T ≤ P

/-- The premise is satisfiable: round 5's pathwise bound is an expected bound. -/
theorem pass_expected_pathwise :
    PassExpected (AspisRowStarts40.verifierCharge40 + 909 * AspisPerStep.RowStarts.capMax) := by
  intro D input T
  unfold expW
  apply lazyMean_trace_le
  apply weightedReadsBound_of_traces
  intro H
  exact pass_weight2 D input (complete T H) T

/-- The campaign program with the adversary's own reads counted separately. -/
def campP (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) :
    Nat → List (Bytes × State) → List (Input × Bool) →
      Program Bytes State (List RunView × Nat)
  | 0, _, _ => .done ([], 0)
  | n+1, L, h =>
      AspisV8R19.OracleProgramOps.bind (AspisR1.OracleProgramRecording.record (A L h)) fun rp =>
        AspisV8R19.OracleProgramOps.bind
            (AspisR1.OracleProgramRecording.record (AspisR33.HitMass.verifier D d rp.2)) fun rv =>
          AspisV8R19.OracleProgramOps.bind
              (campP D d A n (L ++ (rp.1 ++ rv.1)) (h ++ [(rp.2, rv.2)])) fun rest =>
            .done ((L ++ (rp.1 ++ rv.1), (rp.2, rv.2)) :: rest.1, rp.1.length + rest.2)

theorem campP_eval (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      eval H (campP D AspisR33.dV_aspisR33 A n L h) =
        ((eval H (camp D AspisR33.dV_aspisR33 A n L h)).1,
          ((eval H (camp D AspisR33.dV_aspisR33 A n L h)).2,
            advReads D AspisR33.dV_aspisR33 A H n L h)) := by
  intro n
  induction n with
  | zero => intro L h; simp [campP, camp, eval, advReads]
  | succ n ih =>
    intro L h
    have e := ih (L ++ (eval H (A L h)).1 ++ (eval H (HitMass.verifier D AspisR33.dV_aspisR33
        (eval H (A L h)).2)).1) (h ++ [((eval H (A L h)).2, (eval H (HitMass.verifier D
        AspisR33.dV_aspisR33 (eval H (A L h)).2)).2)])
    simp only [campP, camp, advReads, eval_bind, AspisR1.OracleProgramRecording.eval_record,
      eval, List.append_nil, HitMass.original_eval, List.append_assoc] at e ⊢
    rw [e]

/-- THE EXPECTED CAMPAIGN WEIGHT.  If every verifier pass has expected weight at most `P` at every
table, the expected weight of the whole campaign trace, less `capMax` per adversary read, is at most
`k * P`; the adversary's reads are charged `capMax` each pathwise (`trace_weight_le_length`). -/
theorem campP_expected (D : LiteralByteProtocol.Decoder) (A : Adv) (P : ℚ)
    (hP : PassExpected P) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) (T : Table Bytes State),
      expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
        (campP D AspisR33.dV_aspisR33 A n L h) T ≤ (n : ℚ) * P := by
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
              (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 v.2))
            fun rv => AspisV8R19.OracleProgramOps.bind
              (campP D AspisR33.dV_aspisR33 A n (L ++ (v.1 ++ rv.1)) (h ++ [(v.2, rv.2)]))
              fun rest => Program.done
                ((L ++ (v.1 ++ rv.1), (v.2, rv.2)) :: rest.1, v.1.length + rest.2))
          (applyTrace T v.1) ≤ ((n + 1 : Nat) : ℚ) * P := by
      intro v
      rw [expWc_bind_record]
      have hw : ∀ w : View Bytes State Bool,
          dfw (applyTrace T v.1) w.1 +
            expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
              (AspisV8R19.OracleProgramOps.bind
                (campP D AspisR33.dV_aspisR33 A n (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]))
                fun rest => Program.done
                  ((L ++ (v.1 ++ w.1), (v.2, w.2)) :: rest.1, v.1.length + rest.2))
              (applyTrace (applyTrace T v.1) w.1) ≤
            dfw (applyTrace T v.1) w.1 + ((n : ℚ) * P - capMax * (v.1.length : ℚ)) := by
        intro w
        rw [expWc_bind]
        have e : lazyMean (campP D AspisR33.dV_aspisR33 A n (L ++ (v.1 ++ w.1))
            (h ++ [(v.2, w.2)])) (applyTrace (applyTrace T v.1) w.1)
            (fun u => dfw (applyTrace (applyTrace T v.1) w.1) u.1 +
              expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
                (Program.done ((L ++ (v.1 ++ w.1), (v.2, w.2)) :: u.2.1,
                  v.1.length + u.2.2)) (applyTrace (applyTrace (applyTrace T v.1) w.1) u.1)) =
            expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
              (campP D AspisR33.dV_aspisR33 A n (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]))
              (applyTrace (applyTrace T v.1) w.1) + (- (capMax * (v.1.length : ℚ))) := by
          simp only [expWc_done]
          unfold expWc
          rw [← lazyMean_const (campP D AspisR33.dV_aspisR33 A n (L ++ (v.1 ++ w.1))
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
      have step : lazyMean (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 v.2)
          (applyTrace T v.1) (fun w => dfw (applyTrace T v.1) w.1 +
            expWc (fun o : List RunView × Nat => capMax * (o.2 : ℚ))
              (AspisV8R19.OracleProgramOps.bind
                (campP D AspisR33.dV_aspisR33 A n (L ++ (v.1 ++ w.1)) (h ++ [(v.2, w.2)]))
                fun rest => Program.done
                  ((L ++ (v.1 ++ w.1), (v.2, w.2)) :: rest.1, v.1.length + rest.2))
              (applyTrace (applyTrace T v.1) w.1)) ≤
          expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
            (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 v.2) (applyTrace T v.1) +
            ((n : ℚ) * P - capMax * (v.1.length : ℚ)) := by
        calc _ ≤ lazyMean (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 v.2)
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

/-- The per-submission term at the expected pass weight `P`. -/
def perSub7 (P : ℚ) : ℚ := P + 1 / (2:ℚ)^126 + 1 / (2:ℚ)^454

/-- The campaign expression at the expected pass weight `P`. -/
def campRhs7 (P : ℚ) (Q k : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) + (Q : ℚ) * capMax +
    (k : ℚ) * perSub7 P

/-- The classifier-hit event of the campaign log, once, in the expected-weight accounting. -/
theorem camp_hit_mass_expect (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P : ℚ)
    (hP : PassExpected P)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * P := by
  have key := weighted_first_read_bound_expect AspisRows40.FinalStarts.decFinal
    (classifier40 AspisOneTx.decodePairS) AspisCharge40.charge40
    (AspisV8R19.OracleProgramOps.bind (campP D AspisR33.dV_aspisR33 A k [] [])
      (fun _ => (Program.done ((), true) : Program Bytes State (Unit × Bool))))
    emptyTable (decFinal_le_charge40 AspisOneTx.decodePairS)
  have h1 : lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) =
      lazyMean (AspisV8R19.OracleProgramOps.bind (campP D AspisR33.dV_aspisR33 A k [] [])
        (fun _ => (Program.done ((), true) : Program Bytes State (Unit × Bool)))) emptyTable
        (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
          (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    simp only [eval_bind, eval, List.append_nil, campP_eval]
  have h2 : lazyMean (AspisV8R19.OracleProgramOps.bind (campP D AspisR33.dV_aspisR33 A k [] [])
        (fun _ => (Program.done ((), true) : Program Bytes State (Unit × Bool)))) emptyTable
        (fun v => decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
          emptyTable v.1) =
      lazyMean (campP D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => dfw emptyTable v.1) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    simp only [eval_bind, eval, List.append_nil]
  have h3 := campP_expected D A P hP k [] [] emptyTable
  unfold expWc at h3
  have h4 : lazyMean (campP D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => dfw emptyTable v.1) =
      lazyMean (campP D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => dfw emptyTable v.1 - capMax * (v.2.2 : ℚ)) +
      lazyMean (campP D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => capMax * (v.2.2 : ℚ)) := by
    rw [← lazyMean_add]
    apply lazyMean_congr
    intro v
    ring
  have h5 : lazyMean (campP D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => capMax * (v.2.2 : ℚ)) ≤ (Q : ℚ) * capMax := by
    have h := OracleProgramLawExt.lazyMean_le_of_eval
      (campP D AspisR33.dV_aspisR33 A k [] [])
      (Program.done () : Program Bytes State Unit)
      (fun v => capMax * (v.2.2 : ℚ)) (fun _ => (Q : ℚ) * capMax) (by
        intro H
        rw [campP_eval]
        have hq : ((advReads D AspisR33.dV_aspisR33 A H k [] [] : Nat) : ℚ) ≤ Q := by
          exact_mod_cast hadv H
        have hc := capMax_nonneg
        simp only [eval]
        nlinarith)
    exact h
  rw [h1]
  refine key.trans ?_
  rw [h2, h4]
  linarith

/-- THE CAMPAIGN THEOREM, EXPECTED-WEIGHT FORM.  For every decoder, every adaptive adversary, every
`k` and every `Q` bounding the adversary's own reads over the campaign, and every `P` with
`PassExpected P`: the win probability is at most
`kappa (Q + (k+1)*1111) + (Q * capMax + k * P) + k * 2^-126`. -/
theorem campaign_attacker_count3 (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P : ℚ)
    (hP : PassExpected P)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤
      BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) +
        ((Q : ℚ) * capMax + (k : ℚ) * P) + (k : ℚ) * (1 / (2:ℚ)^126) := by
  have hb := budget_of_adv D A k Q hadv
  unfold campaignWin
  have h1 : lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => campMass v.2) ≤
      lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => (indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
            (Q + k * 1111 + 1111) v) +
          indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
            (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) +
          (k : ℚ) * (1 / (2:ℚ)^126)) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun H =>
      (camp_pointwise D A k (Q + k * 1111) hb H).trans
        (add_le_add_left (indicator_or_le _ _) _))
  refine h1.trans ?_
  rw [lazyMean_add, lazyMean_add, lazyMean_const]
  have hc := camp_collision_mass D A k (Q + k * 1111) hb
  have hh := camp_hit_mass_expect D A k Q P hP hadv
  have e : Q + (k + 1) * 1111 = Q + k * 1111 + 1111 := by ring
  rw [e]
  linarith

/-- With the query-scan failure of each of the `k` extractions on the left. -/
theorem campaign_attacker_count3_scan (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (P : ℚ) (hP : PassExpected P)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k +
        (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤ campRhs7 P Q k := by
  have h := campaign_attacker_count3 D A k Q P hP hadv
  have hs : (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤
      (k : ℚ) * (1 / (2:ℚ)^454) :=
    mul_le_mul_of_nonneg_left QueryScanModelFailure.exhaustion_bound (Nat.cast_nonneg _)
  unfold campRhs7 perSub7
  nlinarith

#print axioms lazyMean_bind
#print axioms lazyMean_record
#print axioms expWc_bind
#print axioms expWc_bind_record
#print axioms pass_expected_pathwise
#print axioms campP_eval
#print axioms campP_expected
#print axioms camp_hit_mass_expect
#print axioms campaign_attacker_count3
#print axioms campaign_attacker_count3_scan
end AspisRR.RoundKS7
end
