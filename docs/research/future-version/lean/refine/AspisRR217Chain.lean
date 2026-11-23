import AspisRR216Count

/-! Round 217, item 2 (route (a)), the chain: the weighted decoded-start count of one honest call's
duplex chain log.

Round 216 charged each of the 34 chain reads that are not duplex advances `capMax`.  Here each of
them is charged the cap of its own row, as `verifierCharge40` does for the verifier's starts of the
same frames:

* index 0, the initialisation frame (`charge40_init`): `classCap 0`;
* index 1, the row-zero absorb (`PublicInitFrame.row0`, an absorb of row 0): `classCap 0`;
* odd indices 3 .. 53, absorbs of rows 1 .. 26: `classCap row`;
* index 55, the reseed frame: `capMax` (it can parse as a frame of any row);
* even indices 56 .. 64, absorbs of rows 27 .. 31: `classCap row`;
* every other index below 72 is an advance input: `decFinal` is `none` there (`advance_dead`).

`chain_weight`: for every table, the weighted count of decoded first reads of `buildLog` at index
`N <= 71` is at most the sum of `chainCap` over indices `0 .. N`.  `perCall` is the sum over `0 .. 71`.

The payloads of the honest call are `Round87.payload`; rows 0 .. 31 have length at most `3717`, the
message bound `D` of the selected parameters (`payload_len`), so the frames are absorb frames of the
parameter set (`absorb_eq`).

Nothing here constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round217
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisPerStep.RowCharge
open AspisCharge40 AspisRowStarts40
open DecodedFirstReadUnionBound
open AspisRR.Round216

/-- The cap of the chain read at index `n`. -/
def chainCap (n : Nat) : ℚ :=
  if n = 0 then classCap 0 else if n = 1 then classCap 0 else if n = 55 then capMax
  else if n ≤ 54 then (if n % 2 = 1 then classCap ((n - 1) / 2) else 0)
  else if n ≤ 64 then (if n % 2 = 0 then classCap ((n - 56) / 2 + 27) else 0) else 0

theorem chainCap_nonneg (n : Nat) : 0 ≤ chainCap n := by
  unfold chainCap
  split_ifs
  · exact classCap_nonneg 0
  · exact classCap_nonneg 0
  · exact capMax_nonneg
  · exact classCap_nonneg _
  · exact le_rfl
  · exact classCap_nonneg _
  · exact le_rfl
  · exact le_rfl

/-- The weighted charge of the chain of one honest call. -/
def perCall : ℚ := ((List.range 72).map chainCap).sum

theorem lengthBytes_len (n : Nat) :
    (AspisR1.RawTranscriptFrameBytes.lengthBytes n).length = 4 := by
  simp [AspisR1.RawTranscriptFrameBytes.lengthBytes]

theorem payload_len (row : Nat) (h : row ≤ 31) : (Round87.payload row).length ≤ 3717 := by
  unfold Round87.payload
  rcases hs : Round84.semanticShape row with _ | ⟨tag, n⟩
  · rcases ho : Round84.openingWidth row with _ | w
    · simp only [Option.getD_none, List.length_append, List.length_replicate, lengthBytes_len]
      omega
    · have hw : w ≤ 2048 := by
        unfold Round84.openingWidth at ho
        split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> omega
      simp only [Option.getD_some, List.length_append, List.length_replicate, lengthBytes_len]
      omega
  · have hn : n ≤ 3712 := by
      unfold Round84.semanticShape at hs
      split_ifs at hs <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs <;> omega
    simp only [List.length_append, List.length_singleton, List.length_replicate, lengthBytes_len]
    omega

theorem charge40_rawAbsorb (s : State) (row : Nat) (hr : row < 33) (data : Bytes)
    (hd : data.length ≤ 3717) (T : Table Bytes State) :
    charge40 (AspisR1.RawTranscriptFrameBytes.absorb s row data) T ≤ classCap row := by
  have h : AspisR1.RawTranscriptFrameBytes.absorb s row data =
      (absorbA SelectedTranscriptParams.params s (SelectedTranscriptParams.params.lbl row)
        (SelectedTranscriptParams.params.enc (⟨data, hd⟩ : SelectedTranscriptParams.Message))
        (SelectedTranscriptParams.params.encLen (⟨data, hd⟩ : SelectedTranscriptParams.Message))).toBytes :=
    AspisR1.RawTranscriptFrameBytes.absorb_eq s row ⟨data, hd⟩
  rw [h]
  exact charge40_absorb s row hr _ _ T

theorem charge40_rawInit (x : Public) (c1 : State) (T : Table Bytes State) :
    charge40 (AspisRR.Fixed.semanticStartAddress x c1) T ≤ classCap 0 := by
  have h : AspisRR.Fixed.semanticStartAddress x c1 =
      (PublicInitFrame.addr x.pubBytes x.initFits c1).toBytes :=
    AspisR1.RawTranscriptFrameBytes.publicInit_eq x.pubBytes x.initFits c1
  rw [h]
  exact charge40_init x.pubBytes x.initFits c1 T

theorem charge40_rawRowZero (s : State) (T : Table Bytes State) :
    charge40 (AspisR1.RawTranscriptFrameBytes.rowZero s) T ≤ classCap 0 := by
  have hD : 5 ≤ SelectedTranscriptParams.params.D := by
    norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have h := AspisR1.RawTranscriptFrameBytes.rowZero_eq SelectedTranscriptParams.params hD s
  rw [h]
  unfold PublicInitFrame.row0
  rw [← SelectedTranscriptParams.params_label_zero]
  exact charge40_absorb s 0 (by norm_num) PublicInitFrame.emptyRecord hD T

theorem entry_le_ite {c : Prop} {d : Decidable c} (x y : ℚ) (hx : x ≤ y) (hy : 0 ≤ y) :
    @ite ℚ c d x 0 ≤ y := by
  split_ifs
  · exact hx
  · exact hy

/-- A live chain read is charged at most its cap. -/
theorem charge_le_chainCap (x : Public) (c1 : State) (n : Nat) (hn : n ≤ 71)
    (hl : chainLiveB n = true) (s : State) (T : Table Bytes State) :
    charge40 (Round77.producingInput x c1 Round87.payload n s) T ≤ chainCap n := by
  have hc := chainLiveB_eq_true hl
  by_cases h0 : n = 0
  · subst h0
    have e : Round77.producingInput x c1 Round87.payload 0 s =
        AspisRR.Fixed.semanticStartAddress x c1 := by simp [Round77.producingInput]
    rw [e]
    have : chainCap 0 = classCap 0 := by simp [chainCap]
    rw [this]
    exact charge40_rawInit x c1 T
  by_cases h1 : n = 1
  · subst h1
    have e : Round77.producingInput x c1 Round87.payload 1 s =
        AspisR1.RawTranscriptFrameBytes.rowZero s := by simp [Round77.producingInput]
    rw [e]
    have : chainCap 1 = classCap 0 := by simp [chainCap]
    rw [this]
    exact charge40_rawRowZero s T
  by_cases h55 : n = 55
  · subst h55
    have e : Round77.producingInput x c1 Round87.payload 55 s =
        AspisR1.RawTranscriptFrameBytes.reseed x.tag s := by simp [Round77.producingInput]
    rw [e]
    have : chainCap 55 = capMax := by simp [chainCap]
    rw [this]
    exact charge40_le_capMax _ T
  rcases hc with h | h | h | ⟨hle, hodd⟩ | ⟨hlo, hhi, hev⟩ | ⟨h73, _⟩
  · exact absurd h h0
  · exact absurd h h1
  · exact absurd h h55
  · have e : Round77.producingInput x c1 Round87.payload n s =
        AspisR1.RawTranscriptFrameBytes.absorb s ((n - 1) / 2) (Round87.payload ((n - 1) / 2)) := by
      unfold Round77.producingInput
      rw [if_neg h0, if_neg h1, if_neg h55, if_pos hle, if_pos hodd]
    rw [e]
    have hcap : chainCap n = classCap ((n - 1) / 2) := by
      unfold chainCap
      rw [if_neg h0, if_neg h1, if_neg h55, if_pos hle, if_pos hodd]
    rw [hcap]
    exact charge40_rawAbsorb s _ (by omega) _ (payload_len _ (by omega)) T
  · have e : Round77.producingInput x c1 Round87.payload n s =
        AspisR1.RawTranscriptFrameBytes.absorb s ((n - 56) / 2 + 27)
          (Round87.payload ((n - 56) / 2 + 27)) := by
      unfold Round77.producingInput
      rw [if_neg h0, if_neg h1, if_neg h55, if_neg (by omega), if_pos hhi, if_pos hev]
    rw [e]
    have hcap : chainCap n = classCap ((n - 56) / 2 + 27) := by
      unfold chainCap
      rw [if_neg h0, if_neg h1, if_neg h55, if_neg (by omega), if_pos hhi, if_pos hev]
    rw [hcap]
    exact charge40_rawAbsorb s _ (by omega) _ (payload_len _ (by omega)) T
  · omega

/-- The contribution of the read at index `n` to the weighted count is at most its cap. -/
theorem entry_weight_le (x : Public) (c1 : State) (n : Nat) (hn : n ≤ 71) (s : State)
    (T : Table Bytes State) :
    (if T (Round77.producingInput x c1 Round87.payload n s) = none ∧
        AspisRows40.FinalStarts.decFinal (Round77.producingInput x c1 Round87.payload n s) T ≠ none
      then charge40 (Round77.producingInput x c1 Round87.payload n s) T else 0) ≤ chainCap n := by
  by_cases hl : chainLiveB n = true
  · exact entry_le_ite _ _ (charge_le_chainCap x c1 n hn hl s T) (chainCap_nonneg n)
  · have hf : chainLiveB n = false := by simpa using hl
    have hd : AspisRows40.FinalStarts.decFinal
        (Round77.producingInput x c1 Round87.payload n s) T = none := by
      rw [producing_adv x c1 Round87.payload n s hf]
      exact advance_dead s T
    rw [if_neg (by simp [hd])]
    exact chainCap_nonneg n

theorem chain_weight (K : Bytes → State) (x : Public) (c1 : State) :
    ∀ N, N ≤ 71 → ∀ t : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t
        (Round77.buildLog K x c1 Round87.payload N) ≤ ((List.range (N + 1)).map chainCap).sum := by
  intro N
  induction N with
  | zero =>
    intro _ t
    have e : Round77.producingInput x c1 Round87.payload 0 (K []) =
        AspisRR.Fixed.semanticStartAddress x c1 := by simp [Round77.producingInput]
    have h := entry_weight_le x c1 0 (by omega) (K []) t
    rw [e] at h
    simp only [Round77.buildLog, decoderFirstWeight, add_zero]
    simpa using h
  | succ N ih =>
    intro hN t
    have h1 := ih (by omega) t
    have h2 := entry_weight_le x c1 (N + 1) hN (Round77.buildState K x c1 Round87.payload N)
      (applyTrace t (Round77.buildLog K x c1 Round87.payload N))
    rw [Round77.buildLog, decoderFirstWeight_append]
    simp only [decoderFirstWeight, add_zero]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith

theorem chain_weight_perCall (K : Bytes → State) (x : Public) (c1 : State)
    (t : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t
      (Round77.buildLog K x c1 Round87.payload 71) ≤ perCall := by
  have h := chain_weight K x c1 71 le_rfl t
  exact h

#print axioms chainCap_nonneg
#print axioms payload_len
#print axioms charge40_rawAbsorb
#print axioms charge40_rawInit
#print axioms charge40_rawRowZero
#print axioms charge_le_chainCap
#print axioms entry_weight_le
#print axioms chain_weight
#print axioms chain_weight_perCall
end AspisRR.Round217
end
