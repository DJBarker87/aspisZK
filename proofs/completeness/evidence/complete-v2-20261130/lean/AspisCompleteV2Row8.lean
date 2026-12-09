import AspisAcceptedQueryRow31
import QueryScanModelFailure
import AspisCompleteV2Statement

/-! Row 8: the query vector of the honest transcript, and the row-31 refusal event (row 15 input).
Event, as a predicate on the row-31 reply: the sampler's reply is `.queries (.error k)`, equivalently
`¬ GoodBlocks (rowBlocks p H P m)` (fewer than 22 distinct 18-bit words among the 64 words of the eight
squeezed blocks). Outside it, for EVERY oracle H, the reply is a valid list and `queries` succeeds. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2Row8
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.TranscriptView
open AspisRefine.AcceptedQuery
open AspisV8R19.Q22WordScan AspisV8R19.SamplerWords
attribute [local instance] Classical.propDecidable

/-- `queries` succeeds on a transcript whose row-31 reply is a valid sampler list. -/
theorem queries_of_row31 (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage)
    (c : TranscriptView.Value AspisWideTower.WideExact × State) (bs : List Nat)
    (h : tr.rounds[31]? = some (m, c)) (hc : c.1 = .queries (.ok bs))
    (hv : bs.Nodup ∧ bs.length = 22 ∧ ∀ x ∈ bs, x < 262144) :
    ∃ q, OraclePortSelectedDraft.queries tr = some q ∧
      List.ofFn (fun j : Fin 22 => (q j).val) = bs := by
  cases hd : LiteralQueryRead.decode bs with
  | none =>
    obtain ⟨h1, h2, h3⟩ := hv
    simp [LiteralQueryRead.decode, h1, h2] at hd
    obtain ⟨x, hx, hle⟩ := hd
    exact absurd (h3 x hx) (by omega)
  | some q =>
    refine ⟨q, ?_, (LiteralQueryRead.decode_success bs q hd).1⟩
    simp [OraclePortSelectedDraft.queries, h, hc, hd]

/-- The same on the first 33 rows (the decision reads `take33 tr`). -/
theorem queries_take33_of_row31 (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage)
    (c : TranscriptView.Value AspisWideTower.WideExact × State) (bs : List Nat)
    (h : tr.rounds[31]? = some (m, c)) (hc : c.1 = .queries (.ok bs))
    (hv : bs.Nodup ∧ bs.length = 22 ∧ ∀ x ∈ bs, x < 262144) :
    ∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 tr) = some q := by
  have h' : (AspisOneTx.take33 tr).rounds[31]? = some (m, c) := by
    simp only [AspisOneTx.take33, List.getElem?_take, show 31 < 33 by decide, ite_true]
    exact h
  obtain ⟨q, hq, _⟩ := queries_of_row31 (AspisOneTx.take33 tr) m c bs h' hc hv
  exact ⟨q, hq⟩

/-- THE ROW-8 EVENT, on the sampler's reply: the scan ended with fewer than 22 distinct words. -/
def Row31Refused {Cv : Type} (v : TranscriptView.Value Cv) : Prop :=
  ∃ k, v = .queries (.error k)

/-- For EVERY oracle H, every prefix and message: the row-31 reply is a valid list or a refusal,
and which of the two is decided exactly by `GoodBlocks` of the eight squeezed blocks. -/
theorem reply_dichotomy {M Cv : Type} {L : Nat} (p : Params M Cv L) (hD : 5 ≤ p.D)
    (H : Addr L → State) (P : UnifiedSampler.Prefix M Cv L) (m : M) :
    let v := (eval H (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram).2.1
    (GoodBlocks (rowBlocks p H P m) ∧ ∃ is, v = .queries (.ok is) ∧ is.length = 22 ∧
        is.Nodup ∧ ∀ x ∈ is, x < 262144) ∨
    (¬ GoodBlocks (rowBlocks p H P m) ∧ Row31Refused v) := by
  intro v
  by_cases hg : GoodBlocks (rowBlocks p H P m)
  · left
    refine ⟨hg, ?_⟩
    obtain ⟨is, s, he, hl, hn, hb⟩ := (row31_success_iff p hD H P m).mpr hg
    exact ⟨is, by simp only [v, he], hl, hn, hb⟩
  · right
    refine ⟨hg, ?_⟩
    simp only [v]
    rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
    change ∃ k, Value.queries (QueryFirstRead.result p H _).1 = _
    unfold QueryFirstRead.result
    have hx : 8 ≤ (QueryStateList.advances
        (QuerySampler.state p H (H (UnifiedSampler.absorb p 31 P m))) 8).length := by
      simp [QueryStateList.advances]
    rw [scanOut_finish _ _ _ _ _ hx]
    have hne : (collect 8 R0C.V3.Q22.q0 (QueryStateList.blocks p H
        (QuerySampler.state p H (H (UnifiedSampler.absorb p 31 P m))) 8)).accepted.length ≠ 22 := hg
    exact ⟨_, by rw [finish_error_count _ hne]⟩

/-- The event is not empty: the all-zero oracle is a function, and it hits it (so row 8 cannot hold
for every H without the exclusion). -/
theorem event_nonempty {M Cv : Type} {L : Nat} (p : Params M Cv L) (hD : 5 ≤ p.D)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) :
    Row31Refused (eval (fun _ => (fun _ => 0 : State))
      (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram).2.1 :=
  ⟨1, row31_zero_error p hD P m⟩

/-- One scan over concatenated blocks is the block-wise `collect` (for at most 64 draws so far). -/
theorem scan_append_true (s : ScanState) (xs ys : List Nat) (h : (scan s xs).2 = true) :
    scan s (xs ++ ys) = scan s xs := by
  induction xs generalizing s with
  | nil => simp [scan] at h
  | cons x xs ih =>
    by_cases st : s.accepted.length = 22 ∨ s.draws = 64
    · simp [scan, st]
    · simp only [List.cons_append, scan, if_neg st] at h ⊢
      exact ih _ h

theorem scan_append_false (s : ScanState) (xs ys : List Nat) (h : (scan s xs).2 = false) :
    scan s (xs ++ ys) = scan (scan s xs).1 ys := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases st : s.accepted.length = 22 ∨ s.draws = 64
    · simp [scan, st] at h
    · simp only [List.cons_append, scan, if_neg st] at h ⊢
      exact ih _ h

theorem collect_scan (n : Nat) (q : ScanState) (bs : List State) (hq : q.draws ≤ 64) :
    collect n q bs = (scan q (((bs.take n)).flatMap (words 18))).1 := by
  induction n generalizing q bs with
  | zero => simp [collect, scan]
  | succ n ih =>
    cases bs with
    | nil => simp [collect, scan]
    | cons b bs =>
      simp only [collect, List.take_succ_cons, List.flatMap_cons]
      by_cases hd : q.draws < 64
      · simp only [hd, ite_true]
        by_cases hr : (scan q (words 18 b)).2 = true
        · simp only [hr, ite_true]
          rw [scan_append_true _ _ _ hr]
        · have hf : (scan q (words 18 b)).2 = false := by simpa using hr
          simp only [hr, ite_false, Bool.false_eq_true]
          rw [scan_append_false _ _ _ hf]
          exact ih _ _ (AspisV8R19.Q22WordScan.scan_draw_cap _ _ hq)
      · have h64 : q.draws = 64 := by omega
        simp only [hd, ite_false]
        have : (scan q (words 18 b ++ ((bs.take n).flatMap (words 18)))).1 = q := by
          have hw : words 18 b ≠ [] := by
            have := words_length 18 b
            intro he; simp [he] at this
          obtain ⟨w, ws, hws⟩ := List.exists_cons_of_ne_nil hw
          rw [hws]; simp [scan, h64]
        rw [this]

theorem flat_length (bs : List State) : (bs.flatMap (words 18)).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.length_append, words_length, ih, List.length_cons]; omega

/-- The row-31 event is contained in the model event whose probability is bounded:
`QueryScanModelFailure.fails` of a 64-word vector of 18-bit words. -/
theorem refused_implies_fails (bs : List State) (hb : bs.length = 8) (hng : ¬ GoodBlocks bs) :
    ∃ w : Fin 64 → Fin (2^18), AspisR1.QueryScanModelFailure.fails w ∧
      AspisR1.QueryScanModelFailure.words w = bs.flatMap (words 18) := by
  have hl : (bs.flatMap (words 18)).length = 64 := by rw [flat_length, hb]
  have hbd : ∀ i (hi : i < 64), (bs.flatMap (words 18))[i]'(by omega) < 2^18 := by
    intro i hi
    have hm := List.getElem_mem (l := bs.flatMap (words 18)) (n := i) (by omega)
    obtain ⟨b, _, hw⟩ := List.mem_flatMap.mp hm
    exact words_bounded 18 b _ hw
  let w : Fin 64 → Fin (2^18) := fun i => ⟨(bs.flatMap (words 18))[i.val]'(by omega), hbd i.val i.isLt⟩
  have hw : AspisR1.QueryScanModelFailure.words w = bs.flatMap (words 18) := by
    apply List.ext_getElem
    · simp only [AspisR1.QueryScanModelFailure.words, List.length_ofFn, hl]
    · intro i h1 h2
      simp only [AspisR1.QueryScanModelFailure.words, List.getElem_ofFn, w]
  refine ⟨w, ?_, hw⟩
  unfold AspisR1.QueryScanModelFailure.fails
  rw [hw]
  unfold GoodBlocks at hng
  rw [collect_scan 8 _ bs (by decide), List.take_of_length_le (by omega)] at hng
  exact hng

/-- Row 15: the refusal event of the prover's retry loop, as a union. `rowEvent` is the row-31 event of the
published attempt (a predicate on the run, supplied with the audit). -/
def FailureUnion {C : Type} (refusing : C → AspisRefine.CompleteV2.Challenge → Finset AspisRefine.CompleteV2.Challenge)
    (attempts : List (AspisRefine.CompleteV2.Attempt C)) (reply : AspisRR.Reply) (rowEvent : Prop) : Prop :=
  AspisRefine.CompleteV2.Failure refusing attempts reply ∨ rowEvent

theorem failure_subset_union {C : Type} (refusing : C → AspisRefine.CompleteV2.Challenge →
    Finset AspisRefine.CompleteV2.Challenge) (attempts : List (AspisRefine.CompleteV2.Attempt C))
    (reply : AspisRR.Reply) (rowEvent : Prop) :
    AspisRefine.CompleteV2.Failure refusing attempts reply →
      FailureUnion refusing attempts reply rowEvent := Or.inl

#print axioms queries_of_row31
#print axioms queries_take33_of_row31
#print axioms reply_dichotomy
#print axioms event_nonempty
#print axioms collect_scan
#print axioms refused_implies_fails
#print axioms AspisR1.QueryScanModelFailure.exhaustion_bound
end AspisRefine.CompleteV2Row8
end
