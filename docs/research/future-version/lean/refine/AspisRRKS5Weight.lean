import AspisRRKS5Leaf
import AspisRRKS4Origin

/-! RR-KS round 5, step 2: the per-origin weight with the leaf reads rejected.

A verifier pass is its 40 transcript rows followed by the decision's reads.  The decision issues
either nothing or the reads of `verifyMergedAll` (`dV_weight`): per merged slot, the 22 leaf reads,
which `decFinal` rejects at every table (`decFinal_leaf`, using the scan that `parseSummed`
performs before any Merkle read), and at most `mergedCapacity + 21` node reads, each charged
`capMax`.  So a pass costs at most `verifierCharge40 + 909 * capMax`, with
`909 = 317 + 317 + 275` (`pass_weight2`), against round 4's `verifierCharge40 + 1111 * capMax`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS5
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortFrozen2Resource
open AspisOneTx
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40
  AspisPerStep.RowStarts.capMax

/-- A trace none of whose addresses is ever decoded has weight 0. -/
theorem weight_zero_of_none (tr : List (Bytes × State))
    (h : ∀ x ∈ tr, ∀ T : Table Bytes State, AspisRows40.FinalStarts.decFinal x.1 T = none) :
    ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T tr = 0 := by
  induction tr with
  | nil => intro T; simp [decoderFirstWeight]
  | cons cell rest ih =>
    intro T
    obtain ⟨i, a⟩ := cell
    simp only [decoderFirstWeight]
    have h1 := h (i, a) (List.mem_cons_self ..) T
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (put T i a)
    rw [h2, if_neg (by simp [h1])]
    simp

/-- The reads of `hashLeaves` are leaf frames of the positions it was given. -/
theorem hashLeaves_addr (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ∀ (ps : List Nat) (rev : Live), ∀ x ∈ (eval H (hashLeaves p q kind ps rev)).1,
      ∃ pos ∈ ps, x.1 = leaf p kind pos := by
  intro ps
  induction ps with
  | nil => intro rev x hx; simp [hashLeaves, eval] at hx
  | cons pos rest ih =>
    intro rev x hx
    have key : ∀ (tailLog : List (Bytes × State)),
        (∀ y ∈ tailLog, ∃ pos' ∈ rest, y.1 = leaf p kind pos') →
        x ∈ (leaf p kind pos, H (leaf p kind pos)) :: tailLog →
        ∃ pos' ∈ pos :: rest, x.1 = leaf p kind pos' := by
      intro tailLog ht hx'
      rcases List.mem_cons.mp hx' with hx'' | hx''
      · exact ⟨pos, List.mem_cons_self .., by rw [hx'']⟩
      · obtain ⟨pos', hp, he⟩ := ht x hx''
        exact ⟨pos', List.mem_cons_of_mem _ hp, he⟩
    cases rev with
    | nil =>
      simp only [hashLeaves, eval] at hx
      exact key _ (fun y hy => ih _ y hy) hx
    | cons entry tail =>
      obtain ⟨j, v⟩ := entry
      by_cases he : index q kind pos = j
      · by_cases hd : H (leaf p kind pos) = v
        · simp only [hashLeaves, eval, if_pos he, if_pos hd] at hx
          exact key _ (fun y hy => ih _ y hy) hx
        · simp only [hashLeaves, eval, if_pos he, if_neg hd] at hx
          exact key [] (fun y hy => by simp at hy) (by simpa using hx)
      · simp only [hashLeaves, eval, if_neg he] at hx
        exact key _ (fun y hy => ih _ y hy) hx

/-- The leaf reads of a merged slot are never decoded. -/
theorem leaves_weight_zero (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind : Nat) (hlen : p.wire.length = 55815) (hscan : scan p.wire) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (hashLeaves p q kind (sortedAll q kind) [])).1 = 0 := by
  apply weight_zero_of_none _ _ T
  intro x hx T'
  obtain ⟨pos, hpos, he⟩ := hashLeaves_addr H p q kind _ [] x hx
  rw [he]
  exact decFinal_leaf p hlen hscan kind pos (by
    have := sortedAll_mem q kind pos
    by_contra hge
    have hmem : pos ∈ sortedAll q kind := hpos
    simp only [sortedAll, List.mem_mergeSort, List.mem_range] at hmem
    omega) T'

/-- One merged slot: leaf reads weigh 0, node reads at most `mergedCapacity + 21` in number. -/
theorem merged_weight (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (hk : kind < 3) (hlen : p.wire.length = 55815) (hscan : scan p.wire)
    (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (verifyMerged p q kind)).1 ≤
      ((mergedCapacity kind + 21 : Nat) : ℚ) * AspisPerStep.RowStarts.capMax := by
  have pos : 0 < mergedCapacity kind := by interval_cases kind <;> decide
  have hlog : (eval H (verifyMerged p q kind)).1 =
      (eval H (hashLeaves p q kind (sortedAll q kind) [])).1 ++
        (eval H (match (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
          | none => Program.done false
          | some live => tailB 22 (mergedCapacity kind) (mergedStart kind) p kind live)).1 := by
    simp only [verifyMerged, slotB, eval_bind]
    rfl
  rw [hlog, decoderFirstWeight_append, leaves_weight_zero H p q kind hlen hscan T, zero_add]
  have hcap := AspisPerStep.RowStarts.capMax_nonneg
  cases hout : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none =>
    simp only [hout, eval, decoderFirstWeight]
    positivity
  | some live =>
    simp only [hout]
    have hb := tailB_bound_strict 22 (mergedCapacity kind) (mergedStart kind) H p kind live pos
    have hl := (leaves_bound H p q kind (sortedAll q kind) []).2
    rw [hout] at hl
    simp only [leafWeight, List.length_nil, Nat.add_zero, sortedAll_length] at hl
    refine (trace_weight_le_length _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ hcap
    have : (eval H (tailB 22 (mergedCapacity kind) (mergedStart kind) p kind live)).1.length ≤
        mergedCapacity kind + 21 := by omega
    exact_mod_cast this

/-- A short-circuited list: weights add. -/
theorem short_cons_weight (H : Bytes → State) (x : Program Bytes State Bool)
    (xs : List (Program Bytes State Bool)) (w W : ℚ) (hW : 0 ≤ W)
    (hx : ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H x).1 ≤ w)
    (hxs : ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (OraclePortShortCircuit.short xs)).1 ≤ W) :
    ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (OraclePortShortCircuit.short (x :: xs))).1 ≤ w + W := by
  intro T
  simp only [OraclePortShortCircuit.short, eval_bind]
  rw [decoderFirstWeight_append]
  have h1 := hx T
  cases hb : (eval H x).2
  · simp only [Bool.false_eq_true, if_false, eval, decoderFirstWeight]
    linarith
  · simp only [if_true]
    have h2 := hxs (applyTrace T (eval H x).1)
    linarith

theorem mergedAll_weight (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (hlen : p.wire.length = 55815) (hscan : scan p.wire) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (verifyMergedAll p q)).1 ≤ 909 * AspisPerStep.RowStarts.capMax := by
  have hcap := AspisPerStep.RowStarts.capMax_nonneg
  have w0 := merged_weight H p q 0 (by decide) hlen hscan
  have w1 := merged_weight H p q 1 (by decide) hlen hscan
  have w2 := merged_weight H p q 2 (by decide) hlen hscan
  have c0 : mergedCapacity 0 = 296 := rfl
  have c1 : mergedCapacity 1 = 296 := rfl
  have c2 : mergedCapacity 2 = 254 := rfl
  rw [c0] at w0; rw [c1] at w1; rw [c2] at w2
  have e : ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (OraclePortShortCircuit.short ([] : List (Program Bytes State Bool)))).1 ≤ 0 := by
    intro T; simp [OraclePortShortCircuit.short, eval, decoderFirstWeight]
  have s2 := short_cons_weight H (verifyMerged p q 2) [] _ 0 le_rfl w2 e
  have s1 := short_cons_weight H (verifyMerged p q 1) _ _ _ (by positivity) w1 s2
  have s0 := short_cons_weight H (verifyMerged p q 0) _ _ _ (by positivity) w0 s1
  have hs := s0 T
  simp only [verifyMergedAll, mergedPrograms, List.map_cons, List.map_nil]
  refine hs.trans (le_of_eq ?_)
  push_cast
  ring

theorem parseSummed_scan (b : Bytes) (p : Parsed) (h : parseSummed b = some p) :
    scan p.wire := by
  have hw := (parseSummed_header b p h).2
  rw [hw]
  by_contra hns
  unfold parseSummed at h
  split at h <;> simp [hns] at h

/-- The decision of the Aspis verifier: its reads weigh at most `909 * capMax`. -/
theorem dV_weight (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.dV_aspisR33 stored tr m)).1 ≤ 909 * AspisPerStep.RowStarts.capMax := by
  have hcap := AspisPerStep.RowStarts.capMax_nonneg
  have hz : (0 : ℚ) ≤ 909 * AspisPerStep.RowStarts.capMax := by positivity
  unfold AspisR33.dV_aspisR33
  split
  · split
    · rename_i p q hp hq
      obtain ⟨hps, hpw, _⟩ := parsedS stored tr p hp
      have hlen := parsedSummed_length stored p hps
      have hscan := parseSummed_scan stored p hps
      simp only [eval_bind, eval, List.append_nil]
      exact mergedAll_weight H p q hlen hscan T
    · simp [eval, decoderFirstWeight]; first | exact hcap | exact hz
  · simp [eval, decoderFirstWeight]; first | exact hcap | exact hz

/-- One verifier pass: the row reads cost at most `verifierCharge40` together, the decision's
reads at most `909 * capMax`. -/
theorem pass_weight2 (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      AspisRowStarts40.verifierCharge40 + 909 * AspisPerStep.RowStarts.capMax := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisR33.dV_aspisR33 input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailW := dV_weight input.stored (LiteralTranscript.erasePrefix row.2)
    (LiteralTranscript.erase (input.proof 40)) H (applyTrace T row.1)
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T (row.1 ++ tail) ≤ _
  rw [decoderFirstWeight_append]
  linarith

/-- One submission (the adversary's reads, then one verifier pass). -/
theorem original_weight2 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 ≤
      ((eval H P).1.length : ℚ) * AspisPerStep.RowStarts.capMax +
        (AspisRowStarts40.verifierCharge40 + 909 * AspisPerStep.RowStarts.capMax) := by
  rw [AspisR33.HitMass.original_eval, decoderFirstWeight_append]
  have h1 := trace_weight_le_length T (eval H P).1
  have h2 := pass_weight2 D (eval H P).2 H (applyTrace T (eval H P).1)
  linarith

/-- THE PER-ORIGIN WEIGHT, round 5.  The decoded first-read weight of the whole campaign log is at
most `advReads * capMax` for the adversary's own reads plus `verifierCharge40 + 909 * capMax` for
each verifier pass. -/
theorem camp_weight_origin2 (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool))
      (T : Table Bytes State),
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (camp D AspisR33.dV_aspisR33 A n L h)).1 ≤
      (advReads D AspisR33.dV_aspisR33 A H n L h : ℚ) * AspisPerStep.RowStarts.capMax +
        (n : ℚ) * (AspisRowStarts40.verifierCharge40 + 909 * AspisPerStep.RowStarts.capMax) := by
  intro n
  induction n with
  | zero =>
      intro L h T
      simp [camp, eval, decoderFirstWeight, advReads]
  | succ n ih =>
      intro L h T
      rw [camp_log_succ, decoderFirstWeight_append]
      have h1 := original_weight2 D (A L h) H T
      have h2 := ih (L ++ (eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
        (h ++ [(eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).2])
        (applyTrace T (eval H (HitMass.original D AspisR33.dV_aspisR33 (A L h))).1)
      simp only [advReads]
      push_cast
      nlinarith

#print axioms weight_zero_of_none
#print axioms hashLeaves_addr
#print axioms leaves_weight_zero
#print axioms merged_weight
#print axioms short_cons_weight
#print axioms mergedAll_weight
#print axioms parseSummed_scan
#print axioms dV_weight
#print axioms pass_weight2
#print axioms original_weight2
#print axioms camp_weight_origin2
end AspisRR.RoundKS5
end
