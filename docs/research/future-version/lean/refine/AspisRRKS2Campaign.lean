import AspisRR190Single
import AspisNumeric

/-! RR-KS round 2: the campaign experiment over the single-pass verifier experiment, and the
union bound over its submissions.

The per-proof experiment that `AspisNumeric.rhs` bounds is, at the model's knowledge-soundness
endpoint, `AspisR33.HitMass.original D dV_aspisR33 P`: one prover `P`, one random oracle, one
submitted input, one verifier pass; its failure observable is `failureMass (view run)` (the run
is accepted and the model extractor returns no witness, averaged over the extractor's coins);
`Round190.single_pass_KS` bounds the mean of that observable, plus the query-scan term, by
`ksEps Q` where `Q` bounds the PROVER's own log (the verifier's reads are charged inside `ksEps`).
`ksEps Q` is the same term as `AspisNumeric.rhs Q`.

Campaign experiment (`camp`): one adversary `A`, one oracle, `k` submissions in sequence.  The
adversary is a function from the log so far and the verdicts so far to the program that produces
its next submission, so it is adaptive in everything it has observed; its own reads and each
verifier pass are appended to one log.  The program returns, for every submission, the run
(cumulative log through that verification, submitted input, verdict).  `campMass` is the
campaign win mass: over one extractor coin vector, some accepted submission has no extracted
witness.  Nothing constrains what the adversary submits or reads.

Prefix prover (`pre`): the prover that replays the first `i` submissions (the adversary's reads
and the verifier's reads of the earlier passes all counted in its own log) and outputs the
`i`-th submission.  `camp_get` shows that the `i`-th run of the campaign is exactly the
single-pass run of `pre i`, so the per-proof theorem applies to it. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS2
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4
open AspisR33
open AspisRR.Round190
attribute [local instance] Classical.propDecidable

/-- A campaign adversary: the next submission, given the log and the verdicts so far. -/
abbrev Adv := List (Bytes × State) → List (Input × Bool) → Prover

/-- The prefix prover: replay `n` submissions (each: the adversary's segment, then one verifier
pass, both counted in this prover's log), then run the adversary's next segment. -/
def pre (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) :
    Nat → List (Bytes × State) → List (Input × Bool) → Prover
  | 0, L, h => A L h
  | n+1, L, h =>
      bind (OracleProgramRecording.record (HitMass.original D d (A L h))) fun r =>
        pre D d A n (L ++ r.1) (h ++ [r.2])

/-- The campaign experiment: `n` submissions against one oracle; the outcome lists, per
submission, the cumulative log through its verification, the input and the verdict. -/
def camp (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) :
    Nat → List (Bytes × State) → List (Input × Bool) → Program Bytes State (List RunView)
  | 0, _, _ => .done []
  | n+1, L, h =>
      bind (OracleProgramRecording.record (HitMass.original D d (A L h))) fun r =>
        bind (camp D d A n (L ++ r.1) (h ++ [r.2])) fun rest =>
          .done ((L ++ r.1, r.2) :: rest)

/-- Campaign win mass on a list of runs: over one extractor coin vector, some accepted run has
no extracted witness. -/
def campMass (runs : List RunView) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
    indicator (∃ r ∈ runs, (view r).2.2 = true ∧
      RawRecordedPublicSpendExtractorBin.extract (view r) coins = none))

/-- The campaign win probability against the lazily sampled shared oracle. -/
def campaignWin (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (k : Nat) : ℚ :=
  lazyMean (camp D d A k [] []) FS.emptyTable (fun v => campMass v.2)

/-- The per-submission term: the per-proof failure mass of the `i`-th run, zero if absent. -/
def term (i : Nat) (runs : List RunView) : ℚ :=
  match runs[i]? with
  | some r => RawRecordedOracleExtractionMassBin.failureMass (view r)
  | none => 0

theorem original_bind {α : Type} (D : LiteralByteProtocol.Decoder) (d : Decision) (X : Program Bytes State α)
    (f : α → Prover) (H : Bytes → State) :
    eval H (HitMass.original D d (bind X f)) =
      ((eval H X).1 ++ (eval H (HitMass.original D d (f (eval H X).2))).1,
        (eval H (HitMass.original D d (f (eval H X).2))).2) := by
  rw [HitMass.original_eval, HitMass.original_eval, eval_bind]
  simp only [List.append_assoc]

/-- The `i`-th run of the campaign is the single-pass run of the `i`-th prefix prover, after the
log `L` already in place. -/
theorem camp_get (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) (i : Nat), i < n →
      (eval H (camp D d A n L h)).2[i]? =
        some (L ++ (eval H (HitMass.original D d (pre D d A i L h))).1,
          (eval H (HitMass.original D d (pre D d A i L h))).2) := by
  intro n
  induction n with
  | zero => intro L h i hi; omega
  | succ n ih =>
      intro L h i hi
      cases i with
      | zero =>
          simp only [camp, pre, eval_bind, OracleProgramRecording.eval_record, eval,
            List.append_nil]
          rfl
      | succ i =>
          have hn : i < n := by omega
          have e := ih (L ++ (eval H (HitMass.original D d (A L h))).1)
            (h ++ [(eval H (HitMass.original D d (A L h))).2]) i hn
          simp only [camp, pre, eval_bind, OracleProgramRecording.eval_record, eval,
            List.append_nil]
          simp only [List.getElem?_cons_succ]
          rw [e, original_bind, OracleProgramRecording.eval_record]
          simp only [List.append_assoc]

/-- The campaign's log begins with the log of every prefix prover. -/
theorem camp_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) (i : Nat), i < n →
      ∃ tail, (eval H (camp D d A n L h)).1 = (eval H (pre D d A i L h)).1 ++ tail := by
  intro n
  induction n with
  | zero => intro L h i hi; omega
  | succ n ih =>
      intro L h i hi
      cases i with
      | zero =>
          refine ⟨(eval H (HitMass.verifier D d (eval H (A L h)).2)).1 ++
            (eval H (camp D d A n (L ++ (eval H (HitMass.original D d (A L h))).1)
              (h ++ [(eval H (HitMass.original D d (A L h))).2]))).1, ?_⟩
          simp only [camp, pre, eval_bind, OracleProgramRecording.eval_record, eval,
            List.append_nil, HitMass.original_eval, List.append_assoc]
      | succ i =>
          have hn : i < n := by omega
          obtain ⟨t, ht⟩ := ih (L ++ (eval H (HitMass.original D d (A L h))).1)
            (h ++ [(eval H (HitMass.original D d (A L h))).2]) i hn
          refine ⟨t, ?_⟩
          simp only [camp, pre, eval_bind, OracleProgramRecording.eval_record, eval,
            List.append_nil]
          rw [ht, List.append_assoc]

theorem camp_length (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      (eval H (camp D d A n L h)).2.length = n := by
  intro n
  induction n with
  | zero => intro L h; rfl
  | succ n ih =>
      intro L h
      simp only [camp, eval_bind, OracleProgramRecording.eval_record, eval, List.length_cons,
        ih]

/-! ## Union bound -/

theorem mean_sum_range {X : Type} [Fintype X] [Nonempty X] (f : Nat → X → ℚ) (n : Nat) :
    mean (fun x => ∑ i ∈ Finset.range n, f i x) = ∑ i ∈ Finset.range n, mean (f i) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact mean_const 0
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [mean_add, ih]

theorem lazyMean_sum_range {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (p : Program I A O) (t : Table I A) (f : Nat → View I A O → ℚ) (n : Nat) :
    lazyMean p t (fun v => ∑ i ∈ Finset.range n, f i v) =
      ∑ i ∈ Finset.range n, lazyMean p t (f i) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact lazyMean_const p t 0
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [lazyMean_add, ih]

theorem ind_nonneg (p : Prop) : (0 : ℚ) ≤ indicator p := by
  unfold indicator; split <;> norm_num

/-- Pointwise union bound over the submissions of a list of exactly `k` runs. -/
theorem campMass_le_sum (runs : List RunView) (k : Nat) (hk : runs.length = k) :
    campMass runs ≤ ∑ i ∈ Finset.range k, term i runs := by
  classical
  unfold campMass
  have hterm : ∀ i, term i runs = mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      match runs[i]? with
      | some r => indicator ((view r).2.2 = true ∧
          RawRecordedPublicSpendExtractorBin.extract (view r) coins = none)
      | none => 0) := by
    intro i
    unfold term
    cases hr : runs[i]? with
    | none =>
        show (0 : ℚ) = mean (fun _ : GSConcreteByteDecoderBank.RawCoins => (0 : ℚ))
        rw [mean_const]
    | some r => rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← mean_sum_range]
  apply mean_mono
  intro coins
  by_cases hex : ∃ r ∈ runs, (view r).2.2 = true ∧
      RawRecordedPublicSpendExtractorBin.extract (view r) coins = none
  · obtain ⟨r, hr, hp⟩ := hex
    obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hr
    have hik : i < k := hk ▸ hi
    have hget : runs[i]? = some r := by rw [List.getElem?_eq_getElem hi, hri]
    have hnn : ∀ j ∈ Finset.range k, 0 ≤ (match runs[j]? with
        | some r => indicator ((view r).2.2 = true ∧
            RawRecordedPublicSpendExtractorBin.extract (view r) coins = none)
        | none => (0 : ℚ)) := by
      intro j _
      cases runs[j]? with
      | none => exact le_refl _
      | some r => exact ind_nonneg _
    have hone : indicator (∃ r ∈ runs, (view r).2.2 = true ∧
        RawRecordedPublicSpendExtractorBin.extract (view r) coins = none) = 1 := by
      unfold indicator; rw [if_pos ⟨r, hr, hp⟩]
    rw [hone]
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.mpr hik))
    simp only [hget]
    unfold indicator; rw [if_pos hp]
  · have hz : indicator (∃ r ∈ runs, (view r).2.2 = true ∧
        RawRecordedPublicSpendExtractorBin.extract (view r) coins = none) = 0 := by
      unfold indicator; rw [if_neg hex]
    rw [hz]
    apply Finset.sum_nonneg
    intro j _
    cases runs[j]? with
    | none => exact le_refl _
    | some r => exact ind_nonneg _

theorem queryScan_nonneg : (0:ℚ) ≤ QueryScanModelFailure.failureProbability (2^18) := by
  unfold QueryScanModelFailure.failureProbability
  positivity

/-- THE CAMPAIGN BOUND (black-box form): the campaign win probability is at most the sum, over
the submissions, of the per-proof endpoint `ksEps` at the prefix prover's own read budget.
For every adversary, adaptive in the log and the verdicts, and every `k`; the only premise is a
read budget for each prefix prover (the replayed verifier passes counted). -/
theorem campaign_le_sum_ksEps (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat)
    (Q : Nat → Nat)
    (hq : ∀ i, i < k → ∀ H : Bytes → State,
      (eval H (pre D dV_aspisR33 A i [] [])).1.length ≤ Q i) :
    campaignWin D dV_aspisR33 A k ≤ ∑ i ∈ Finset.range k, ksEps (Q i) := by
  unfold campaignWin
  have h1 : lazyMean (camp D dV_aspisR33 A k [] []) FS.emptyTable (fun v => campMass v.2) ≤
      lazyMean (camp D dV_aspisR33 A k [] []) FS.emptyTable
        (fun v => ∑ i ∈ Finset.range k, term i v.2) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
      (fun H => campMass_le_sum _ k (camp_length D dV_aspisR33 A H k [] []))
  refine h1.trans ?_
  rw [lazyMean_sum_range (camp D dV_aspisR33 A k [] []) FS.emptyTable
    (fun i v => term i v.2) k]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hsingle := single_pass_KS D (pre D dV_aspisR33 A i [] []) (Q i) (hq i hik)
  have hle : lazyMean (camp D dV_aspisR33 A k [] []) FS.emptyTable (fun v => term i v.2) ≤
      lazyMean (HitMass.original D dV_aspisR33 (pre D dV_aspisR33 A i [] [])) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) := by
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    have e := camp_get D dV_aspisR33 A H k [] [] i hik
    unfold term
    simp only [e, List.nil_append]
    exact le_refl _
  linarith [queryScan_nonneg]

theorem ksEps_eq_rhs (Q : Nat) : ksEps Q = AspisNumeric.rhs Q := rfl

theorem ksEps_le_per_query (Q : Nat) (hQ : Q ≤ 2^150) : ksEps Q ≤ ((Q : ℚ) + 1) / 2^100 := by
  rw [ksEps_eq_rhs]; exact AspisNumeric.rhs_per_query Q hQ

/-- The campaign bound with the per-submission figure `(Q_i + 1)/2^100`. -/
theorem campaign_le_sum_per_query (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat)
    (Q : Nat → Nat) (hQ : ∀ i, i < k → Q i ≤ 2^150)
    (hq : ∀ i, i < k → ∀ H : Bytes → State,
      (eval H (pre D dV_aspisR33 A i [] [])).1.length ≤ Q i) :
    campaignWin D dV_aspisR33 A k ≤ ∑ i ∈ Finset.range k, (((Q i : Nat) : ℚ) + 1) / 2^100 :=
  (campaign_le_sum_ksEps D A k Q hq).trans
    (Finset.sum_le_sum fun i hi => ksEps_le_per_query (Q i) (hQ i (Finset.mem_range.mp hi)))

/-- With one budget `Q_tot` on the whole campaign log (adversary reads and all verifier
passes), every prefix prover is within it, and the sum is `k * (Q_tot + 1) / 2^100`. -/
theorem campaign_le_total (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q_tot : Nat)
    (hQ : Q_tot ≤ 2^150)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D dV_aspisR33 A k [] [])).1.length ≤ Q_tot) :
    campaignWin D dV_aspisR33 A k ≤ (k : ℚ) * (((Q_tot : Nat) : ℚ) + 1) / 2^100 := by
  have hq : ∀ i, i < k → ∀ H : Bytes → State,
      (eval H (pre D dV_aspisR33 A i [] [])).1.length ≤ (fun _ => Q_tot) i := by
    intro i hi H
    obtain ⟨t, ht⟩ := camp_prefix D dV_aspisR33 A H k [] [] i hi
    have := hbudget H
    rw [ht, List.length_append] at this
    exact le_trans (Nat.le_add_right _ _) this
  have h := campaign_le_sum_per_query D A k (fun _ => Q_tot) (fun _ _ => hQ) hq
  refine h.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- One submission: the campaign bound is the per-proof figure. -/
theorem campaign_one (D : LiteralByteProtocol.Decoder) (A : Adv) (Q : Nat) (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H (A [] [])).1.length ≤ Q) :
    campaignWin D dV_aspisR33 A 1 ≤ ((Q : ℚ) + 1) / 2^100 := by
  have h := campaign_le_sum_per_query D A 1 (fun _ => Q) (fun _ _ => hQ)
    (fun i hi H => by
      have : i = 0 := by omega
      subst this
      exact hq H)
  simpa using h

/-- The arithmetic of the black-box sum against the target form: for two or more submissions
and at least one query, `k * (Q + 1) > Q + k`.  The sum of the per-submission figures is
therefore not bounded by `(Q_tot + k)/2^100`. -/
theorem sum_exceeds_target (k Q : Nat) (hk : 2 ≤ k) (hQ : 1 ≤ Q) :
    ((Q : ℚ) + k) < (k : ℚ) * ((Q : ℚ) + 1) := by
  have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hQ' : (1 : ℚ) ≤ Q := by exact_mod_cast hQ
  nlinarith

#print axioms original_bind
#print axioms camp_get
#print axioms camp_prefix
#print axioms camp_length
#print axioms mean_sum_range
#print axioms lazyMean_sum_range
#print axioms campMass_le_sum
#print axioms campaign_le_sum_ksEps
#print axioms ksEps_eq_rhs
#print axioms campaign_le_sum_per_query
#print axioms campaign_le_total
#print axioms campaign_one
#print axioms sum_exceeds_target
end AspisRR.RoundKS2
end
