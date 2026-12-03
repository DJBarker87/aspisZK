import AspisRRKSC3Node

/-! Partial-pass accounting. Supplied reads are absent from BOTH the log and
its decoder table. No table-monotonicity assumption is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevel
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.TranscriptView
open RecordedBinaryExperimentBin RawCutProverCompiler DecodedFirstReadUnionBound
open BinHonestStartFrames AspisHonestBudgetBase CanonicalAddressEmbedding
open AspisPerStep.WeightedFirstRead AspisPerStep.RowCharge AspisPerStep.RowStarts
open AspisCharge40 AspisRowDensity.QM31 AspisRows40.Starts AspisRowStarts40
attribute [local instance] Classical.propDecidable

/-- The route table contains only oracle reads. `keep a = false` means a
supplied answer, which is not inserted into this table. -/
def maskedWeight (dec : BDec) (keep : Bytes → Bool) (T : Table Bytes State)
    (tr : List (Bytes × State)) : ℚ :=
  decoderFirstWeight dec charge40 T (tr.filter (fun x => keep x.1))

def maskedPut (keep : Bytes → Bool) (T : Table Bytes State) (a : Bytes) (v : State) : Table Bytes State :=
  if keep a then put T a v else T

@[simp] theorem masked_nil (dec : BDec) (keep : Bytes → Bool) (T : Table Bytes State) :
    maskedWeight dec keep T [] = 0 := rfl

theorem masked_cons (dec : BDec) (keep : Bytes → Bool) (T : Table Bytes State)
    (a : Bytes) (v : State) (xs : List (Bytes × State)) :
    maskedWeight dec keep T ((a,v)::xs) =
      (if keep a = true ∧ T a = none ∧ dec a T ≠ none then charge40 a T else 0) +
        maskedWeight dec keep (maskedPut keep T a v) xs := by
  cases hk : keep a <;> simp [maskedWeight, maskedPut, hk, decoderFirstWeight]

theorem masked_append (dec : BDec) (keep : Bytes → Bool) (T : Table Bytes State)
    (xs ys : List (Bytes × State)) :
    maskedWeight dec keep T (xs ++ ys) = maskedWeight dec keep T xs +
      maskedWeight dec keep (applyTrace T (xs.filter (fun x => keep x.1))) ys := by
  simp only [maskedWeight, List.filter_append, decoderFirstWeight_append]

theorem masked_zero_of_none (keep : Bytes → Bool) (xs : List (Bytes × State))
    (h : ∀ x ∈ xs, ∀ T : Table Bytes State, AspisRows40.FinalStarts.decFinal x.1 T = none)
    (T : Table Bytes State) : maskedWeight AspisRows40.FinalStarts.decFinal keep T xs = 0 := by
  apply AspisRR.RoundKS5.weight_zero_of_none
  intro x hx U
  exact h x (List.mem_of_mem_filter hx) U

/-- Honest-tagged route weight is exactly decoded first-read weight. -/
theorem honest_route_eq (dec : BDec) (T : Table Bytes State) (xs : List (Bytes × State)) :
    AspisRR.RoundKSC3.routeWeightDec dec T (xs.map (fun x => (false,x))) =
      decoderFirstWeight dec charge40 T xs := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,v⟩
    simp only [List.map_cons, AspisRR.RoundKSC3.routeWeightDec, decoderFirstWeight,
      Bool.false_eq_true, true_and, ih]

private theorem ite_bound {c : Prop} [Decidable c] (x y : ℚ) (hx : x ≤ y) (hy : 0 ≤ y) :
    (if c then x else 0) ≤ y := by
  split_ifs
  · exact hx
  · exact hy

theorem masked_query_tail {C : Type} (fin : Nat → BDec) (keep : Bytes → Bool)
    (H : Addr L → State) (out : List State → List State → C) (n : Nat) (s : State)
    (bs xs : List State) (T : Table Bytes State) :
    maskedWeight (decAspis fin) keep T
      (raw (eval H (QuerySampler.chain p out n s bs xs).toProgram).1) = 0 := by
  induction n generalizing s bs xs T with
  | zero => rfl
  | succ n ih =>
    simp only [QuerySampler.chain, Sampler.toProgram, eval, raw, List.map_cons,
      masked_cons, aspis_squeeze, aspis_advance, ne_eq, not_true_eq_false,
      and_false, if_false, zero_add]
    exact ih _ _ _ _

theorem masked_sampler (keep : Bytes → Bool) (H : Addr L → State) (n : Nat) (hn : n < 40)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E L)
    (m : TranscriptView.Message SelectedTranscriptParams.Message)
    (T : Table Bytes State) :
    maskedWeight AspisRows40.FinalStarts.decFinal keep T
      (raw (eval H (UnifiedSampler.samp p
        (by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]) n P m).toProgram).1)
      ≤ rowCharge40 n := by
  unfold AspisRows40.FinalStarts.decFinal
  have hrc0 : 0 ≤ rowCharge40 n := by
    unfold rowCharge40 rowCharge
    have := capMax_nonneg
    have := classCap_nonneg n
    have := finalCap_nonneg n
    split_ifs <;> linarith
  by_cases h33 : n < 33
  · have hrc : classCap n ≤ rowCharge40 n := by
      unfold rowCharge40 rowCharge
      rw [if_pos h33]
      have := capMax_nonneg
      split_ifs <;> linarith
    cases n with
    | zero =>
      cases m with
      | initial root =>
        rw [UnifiedSampler.row_zero, DuplexSamplers.initial_eval]
        simp only [raw, List.map_cons, List.map_nil, masked_cons, masked_nil,
          aspis_row_zero, aspis_squeeze, aspis_advance, ne_eq, not_true_eq_false,
          and_false, if_false, add_zero]
        exact ite_bound _ _ ((charge40_init _ _ _ _).trans hrc) hrc0
      | payload msg =>
        simp [UnifiedSampler.samp, UnifiedSampler.invalid, Sampler.toProgram, eval,
          raw, masked_cons, masked_nil, aspis_squeeze] <;> linarith [hrc0]
    | succ k =>
      cases m with
      | initial root =>
        simp [UnifiedSampler.samp, UnifiedSampler.invalid, Sampler.toProgram, eval,
          raw, masked_cons, masked_nil, aspis_squeeze] <;> linarith [hrc0]
      | payload msg =>
        by_cases h26 : k + 1 = 26
        · rw [h26, UnifiedSampler.row_reseed, DuplexSamplers.reseeded_eval]
          simp only [raw, List.map_cons, List.map_nil, masked_cons, masked_nil,
            aspis_squeeze, aspis_advance, ne_eq, not_true_eq_false,
            and_false, if_false, zero_add, add_zero]
          rw [rowCharge40_26]
          apply add_le_add
          · exact ite_bound _ _ (charge40_absorb (UnifiedSampler.stateOf p P) 26 (by omega)
              (p.enc msg) (p.encLen msg) _) (classCap_nonneg 26)
          · exact ite_bound _ _ (charge40_le_capMax _ _) capMax_nonneg
        · by_cases h31 : k + 1 = 31
          · rw [h31, UnifiedSampler.row_query]
            rw [h31] at hrc hrc0
            change maskedWeight (decAspis AspisRows40.FinalByte.fin) keep T
              ((_, _) :: raw (eval H (QuerySampler.chain p _ 8 _ [] []).toProgram).1) ≤ _
            rw [masked_cons]
            rw [masked_query_tail]
            simp only [add_zero]
            exact ite_bound _ _ ((charge40_absorb (UnifiedSampler.stateOf p P) 31 (by omega)
              (p.enc msg) (p.encLen msg) _).trans hrc) hrc0
          · rw [UnifiedSampler.row_ordinary p _ (k + 1) (by omega) h26 h31,
              DuplexSamplers.plain_eval]
            simp only [raw, List.map_cons, List.map_nil, masked_cons, masked_nil,
              aspis_squeeze, aspis_advance, ne_eq, not_true_eq_false,
              and_false, if_false, add_zero]
            exact ite_bound _ _ ((charge40_absorb (UnifiedSampler.stateOf p P) (k + 1) h33
              (p.enc msg) (p.encLen msg) _).trans hrc) hrc0
  · have hlo : 33 ≤ n := by omega
    have hrc : finalCap n ≤ rowCharge40 n := by
      unfold rowCharge40; rw [if_neg h33]
    cases m with
    | initial root =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [UnifiedSampler.samp, UnifiedSampler.invalid, Sampler.toProgram, eval,
        raw, masked_cons, masked_nil, aspis_squeeze] <;> linarith [hrc0]
    | payload msg =>
      have hf : finalRow (UnifiedSampler.absorb p n P msg).toBytes = some n := by
        have h' := finalRow_absorb (UnifiedSampler.stateOf p P) n hn (p.enc msg) (p.encLen msg)
        rw [if_pos hlo] at h'
        exact h'
      have hc : charge40 (UnifiedSampler.absorb p n P msg).toBytes T = finalCap n := by
        unfold charge40; rw [hf]
      rw [AspisRows40.Protocol.row_final n hlo hn P msg, DuplexSamplers.plain_eval]
      simp only [raw, List.map_cons, List.map_nil, masked_cons, masked_nil,
        aspis_squeeze, aspis_advance, ne_eq, not_true_eq_false, and_false, if_false, add_zero]
      rw [hc]
      exact ite_bound _ _ hrc hrc0


end AspisRR.BlitzLevel
#check @AspisRR.BlitzLevel.honest_route_eq
#print axioms AspisRR.BlitzLevel.honest_route_eq
#check @AspisRR.BlitzLevel.masked_sampler
#print axioms AspisRR.BlitzLevel.masked_sampler
end
