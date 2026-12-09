import AspisHonestComposeW8
import AspisHonestOpeningMatches

/-! W9, part 1 (1 December 2026): the matching identification of W6/W8 cannot hold at an honest
run, and the clause that replaces it.

`HonestW6` (and so `complete_w8`) asks for `data = HonestOpeningMatches.matching m rr g k a0 a1
root`. In a `Holds` run, `data = dataOf ..` (`Holds.data_eq`), whose word `W` is the word the
VERIFIER restores from the parsed wire: `LiteralTypedWords.word .. (words p q).c1 (words p q).c2`.
That word is the opened leaf value at the at most 22 opened C1 leaves (4 positions each) and the
zero default everywhere else (`TypedRecoveredWords.c1Value`, `getD zeroC1`). The `W` of `matching`
is the full codeword `exactInitialEncoder (tuple m l)` at all 2^20 positions.

`match_forces_zero` (proved): if the data read off any run equals `matching m ..`, then lane 0 of
the coefficient table is zero and the restored lane-0 word is zero at EVERY position, the opened
ones included. The proof: the codeword of `tuple m 0` vanishes at the at least 2^20 - 88 positions
whose leaf was not opened (`word0_zero`, `unopened_card`), the encoder of 0 is 0, and two distinct
messages agree on at most 1024 positions (`exactInitialEncoder_overlap_cap`). So `hmatch`, together
with `Holds`, holds only for runs whose opened C1 column-0 values are all zero. It is not
dischargeable at an honest run; `complete_w8` with `hmatch` is vacuous for every run whose opened
column-0 values are not all zero.

The replacement (`MatchW9`) keeps what the six algebraic attachments read:
- `OffWV data D`: `data` is `D` with only the words `W` and `V` replaced
  (`data = {D with W := data.W, V := data.V}`);
- `ReadAgree q data D`: at every sampled query `q k`, the words agree where the two matching
  checks read them: `W` lane by lane on the fibre of `q k` (the four positions of leaf `q k`),
  `V` at `q k`, and `V` on the four children of `parentIndex (q k)`.

`six_w9`: Q0Facts, match0 and match1 at every `q k` follow from `MatchW9` and
`matching_any_challenges`, with no other premise (`match0_of`, `match1_of`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.MatchW9
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisWideTower AspisRefine.HonestOpeningClaims
open AspisPool.AlgorithmicCircleDecoderV7

/-! ### The restored word is zero off the opened leaves -/

theorem word0_zero (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (i : Fin 1048576)
    (hi : ∀ pos, pos < 22 → OraclePortSelectedDraft.index q 0 pos ≠ i.val / 4) :
    LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (OraclePortStoredDecisionDraftC4.words p q).c1 (OraclePortStoredDecisionDraftC4.words p q).c2
      0 i = 0 := by
  have hsel : OraclePortStoredDecisionDraftC4.selectedPosition q 0 (i.val / 4) = none := by
    unfold OraclePortStoredDecisionDraftC4.selectedPosition
    rw [List.find?_eq_none]
    intro pos hpos
    simp only [decide_eq_true_eq]
    exact hi pos (List.mem_range.mp hpos)
  have hp : OraclePortStoredDecisionDraftC4.packed p q 0 (i.val / 4) = none := by
    unfold OraclePortStoredDecisionDraftC4.packed
    rw [hsel]
    rfl
  show (if hbase : (0 : Fin 29).val < 26 then
      ExactBaseProjection.embed
        ((TypedRecoveredWords.c1Value (fun j => OraclePortStoredDecisionDraftC4.packed p q 0 j.val) i).1
          ⟨(0 : Fin 29).val, hbase⟩)
    else _) = 0
  rw [dif_pos (by decide)]
  simp only [TypedRecoveredWords.c1Value, TypedRecoveredWords.decodeC1At,
    TypedRecoveredWords.queryLeaf, hp, Option.bind_none, Option.getD_none,
    TypedRecoveredWords.zeroC1, map_zero]

open Classical in
/-- At most 88 positions of the initial domain lie in an opened lane-0 leaf. -/
theorem unopened_card (q : Fin 22 → Fin 262144) :
    1048576 - 88 ≤ (Finset.univ.filter (fun i : Fin 1048576 =>
      ∀ pos, pos < 22 → OraclePortSelectedDraft.index q 0 pos ≠ i.val / 4)).card := by
  have hS : (Finset.univ.filter (fun i : Fin 1048576 =>
      ∀ pos, pos < 22 → OraclePortSelectedDraft.index q 0 pos ≠ i.val / 4))ᶜ.card ≤ 88 := by
    calc _ = ((Finset.univ.filter (fun i : Fin 1048576 =>
          ∀ pos, pos < 22 → OraclePortSelectedDraft.index q 0 pos ≠ i.val / 4))ᶜ.map
            Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ (((Finset.range 22) ×ˢ (Finset.range 4)).image
            (fun x : ℕ × ℕ => 4 * OraclePortSelectedDraft.index q 0 x.1 + x.2)).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply] at hn
          obtain ⟨i, hi, rfl⟩ := hn
          push_neg at hi
          obtain ⟨pos, hpos, he⟩ := hi
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
          exact ⟨pos, i.val % 4, ⟨hpos, Nat.mod_lt _ (by norm_num)⟩, by rw [he]; omega⟩
      _ ≤ ((Finset.range 22) ×ˢ (Finset.range 4)).card := Finset.card_image_le
      _ = 88 := by simp
  have htot := Finset.card_add_card_compl (Finset.univ.filter (fun i : Fin 1048576 =>
      ∀ pos, pos < 22 → OraclePortSelectedDraft.index q 0 pos ≠ i.val / 4))
  rw [Fintype.card_fin] at htot
  omega

theorem encoder_zero :
    AspisWide.InitialEncoder.exactInitialEncoder (0 : InitialMessage WideExact) = 0 := by
  simpa only [AspisWide.Agreement.exactInitialLinear_apply] using
    (AspisWide.Agreement.exactInitialLinear (E := WideExact)).map_zero

/-- FINDING F-W9-1. The data read off a run equals `matching m ..` only if lane 0 of `m` is zero
and the restored lane-0 word is zero everywhere. -/
theorem match_forces_zero (stored : Bytes) (H : Bytes → AspisV8R19.SourceDuplexStep.State)
    (pub : LiteralTranscript.Public) (step : HonestTranscriptW5.Step)
    (o : SelectedOpeningData.Payloads) (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (m : Coeffs) (rr : Rows) (g k a0 a1 : WideExact) (root : AspisV8R19.SourceDuplexStep.State)
    (h : HonestOpeningReadW5.dataOf stored H pub step o semRule p q =
      HonestOpeningMatches.matching m rr g k a0 a1 root) :
    tuple m 0 = 0 ∧ ∀ i, (HonestOpeningReadW5.dataOf stored H pub step o semRule p q).W 0 i = 0 := by
  have hW := congrArg MatchingSupport.Data.W h
  have hz : ∀ i : Fin 1048576, (∀ pos, pos < 22 → OraclePortSelectedDraft.index q 0 pos ≠ i.val / 4) →
      AspisWide.InitialEncoder.exactInitialEncoder (tuple m 0) i = 0 := by
    intro i hi
    have e := congrFun (congrFun hW 0) i
    have e2 : HonestOpeningMatches.W m 0 i = AspisWide.InitialEncoder.exactInitialEncoder (tuple m 0) i := rfl
    have e3 : (HonestOpeningMatches.matching m rr g k a0 a1 root).W 0 i = HonestOpeningMatches.W m 0 i := rfl
    rw [← e2, ← e3, ← e]
    exact word0_zero p q i hi
  have htup : tuple m 0 = 0 := by
    by_contra hne
    have cap := AspisWide.InitialEncoder.exactInitialEncoder_overlap_cap (K := WideExact) (tuple m 0) 0 hne
    unfold agreementCount at cap
    refine absurd (le_trans (le_trans (unopened_card q) (Finset.card_le_card ?_)) cap)
      (by norm_num : ¬ (1048576 - 88 ≤ 1024))
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hi
    rw [hz i hi, encoder_zero]
    rfl
  refine ⟨htup, fun i => ?_⟩
  rw [congrFun (congrFun hW 0) i]
  show AspisWide.InitialEncoder.exactInitialEncoder (tuple m 0) i = 0
  rw [htup, encoder_zero]
  rfl

/-! ### The replacement clause and its transport -/

/-- `data` is `D` except for the two words. -/
def OffWV (data D : MatchingSupport.Data WideExact) : Prop :=
  data = { D with W := data.W, V := data.V }

/-- The words agree where `match0` and `match1` read them at every sampled query. -/
def ReadAgree (q : Fin 22 → Fin 262144) (data D : MatchingSupport.Data WideExact) : Prop :=
  (∀ k l s, FirstFold.fibre (data.W l) (q k) s = FirstFold.fibre (D.W l) (q k) s) ∧
  (∀ k, data.V (q k) = D.V (q k)) ∧
  (∀ k t, data.V (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (n := 65536) (q k)) t) =
    D.V (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (n := 65536) (q k)) t))

/-- The W9 matching clause. -/
def MatchW9 (data : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144)
    (q0 : Fin 1024 → WideExact) : Prop :=
  ∃ (m : Coeffs) (rr : Rows) (g k a0 a1 : WideExact) (root : AspisV8R19.SourceDuplexStep.State),
    OffWV data (HonestOpeningMatches.matching m rr g k a0 a1 root) ∧
    ReadAgree q data (HonestOpeningMatches.matching m rr g k a0 a1 root) ∧
    q0 = batch m g

/-- The W8 clause implies the W9 clause (so W9 is a genuine weakening). -/
theorem matchW9_of_w8 (data : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144)
    (q0 : Fin 1024 → WideExact)
    (h : ∃ (m : Coeffs) (rr : Rows) (g k a0 a1 : WideExact) (root : AspisV8R19.SourceDuplexStep.State),
      data = HonestOpeningMatches.matching m rr g k a0 a1 root ∧ q0 = batch m g) :
    MatchW9 data q q0 := by
  obtain ⟨m, rr, g, k, a0, a1, root, hD, hq⟩ := h
  subst hD
  exact ⟨m, rr, g, k, a0, a1, root, rfl, ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, hq⟩

theorem match0_of (data D : MatchingSupport.Data WideExact) (u : Fin 262144)
    (hW : ∀ l s, FirstFold.fibre (data.W l) u s = FirstFold.fibre (D.W l) u s)
    (hV : data.V u = D.V u) (hg : data.gamma = D.gamma) (ha : data.alpha0 = D.alpha0)
    (h : MatchingSupport.match0 D u) : MatchingSupport.match0 data u := by
  unfold MatchingSupport.match0 at h ⊢
  have hf : FirstFold.fibre (TwoFoldExtraction.batchedWord data.W data.gamma) u =
      FirstFold.fibre (TwoFoldExtraction.batchedWord D.W D.gamma) u := by
    funext s
    unfold FirstFold.fibre TwoFoldExtraction.batchedWord
      AspisV6Width29CorrelatedAgreement.width29CurveValue
    rw [hg]
    congr 1
    funext l
    exact hW l s
  have e : FirstFold.foldWord data.alpha0 (TwoFoldExtraction.batchedWord data.W data.gamma) u =
      FirstFold.foldWord D.alpha0 (TwoFoldExtraction.batchedWord D.W D.gamma) u := by
    unfold FirstFold.foldWord FirstFold.channels
    rw [hf, ha]
  rw [e, h, hV]

theorem match1_of (data D : MatchingSupport.Data WideExact) (i : Fin 262144)
    (hV : ∀ t, data.V (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (n := 65536) i) t) =
      D.V (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (n := 65536) i) t))
    (ha : data.alpha1 = D.alpha1) (hf : data.f = D.f)
    (h : MatchingSupport.match1 D i) : MatchingSupport.match1 data i := by
  unfold MatchingSupport.match1 at h ⊢
  have hfun : (fun t => data.V (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (n := 65536) i) t)) =
      (fun t => D.V (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (n := 65536) i) t)) := funext hV
  have e : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels data.V) data.alpha1 (AspisR1.parentIndex i) =
      AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels D.V) D.alpha1 (AspisR1.parentIndex i) := by
    unfold AspisV5FriDegreeThreeCorrelatedAgreement.curveValue SecondFoldRestoration.channels
    rw [hfun, ha]
  rw [e, h, hf]

/-- The six algebraic attachments' content from the W9 clause. -/
theorem six_of_matchW9 (data : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144)
    (q0 : Fin 1024 → WideExact) (h : MatchW9 data q q0) :
    CompleteV2.Arith.Q0Facts data q0 ∧ (∀ i, MatchingSupport.match0 data (q i)) ∧
      (∀ i, MatchingSupport.match1 data (q i)) := by
  obtain ⟨m, rr, g, k, a0, a1, root, hoff, ⟨hW, hV, hV1⟩, hq⟩ := h
  obtain ⟨-, hq0, hm0, hm1, -⟩ := CompleteV2.Arith.matching_any_challenges m rr g k a0 a1 root
    (HonestOpeningMatches.matching m rr g k a0 a1 root) rfl q 0 0 (fun _ => 0)
  subst hq
  have hg := congrArg MatchingSupport.Data.gamma hoff
  have ha0 := congrArg MatchingSupport.Data.alpha0 hoff
  have ha1 := congrArg MatchingSupport.Data.alpha1 hoff
  have hf := congrArg MatchingSupport.Data.f hoff
  refine ⟨?_, fun i => match0_of data _ (q i) (hW i) (hV i) hg ha0 (hm0 i),
    fun i => match1_of data _ (q i) (hV1 i) ha1 hf (hm1 i)⟩
  unfold CompleteV2.Arith.Q0Facts at hq0 ⊢
  rw [hoff]
  dsimp only
  exact hq0

#print axioms word0_zero
#print axioms unopened_card
#print axioms encoder_zero
#print axioms match_forces_zero
#print axioms matchW9_of_w8
#print axioms match0_of
#print axioms match1_of
#print axioms six_of_matchW9
end AspisRefine.MatchW9
