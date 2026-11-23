import AspisRR217Chain

/-! Round 217, item 2 (route (a)), the weighted count of the `N`-call run.

Round 216 bounded the decoded first reads of the prover trace by `Q_H + 34 n` plus, on the
shift-coincidence event `Ev`, `262143 n`, and charged each of them `capMax`.  This module bounds the
weighted count of the same trace (each decoded first read charged `charge40` at its address and
table):

  weight of `prodN tape C` at most
    `Q_H * capMax + n * perCall + (if Ev then n * 262143 * capMax else 0)`.

* the adversary's reads: each at most `capMax` (`charge40_le_capMax`);
* the sampler reads of an honest call: no decoded first read (as in round 216), so weight `0`;
* the chain reads of an honest call: `perCall` (`chain_weight_perCall`);
* the tree-node reads of an honest call: decoded first reads only on `Ev`, each at most `capMax`;
* the challenge read and the two leaf reads: no decoded first read.

`joint_weight` is `joint_count` with weights; `blocks_weight_E`, `starts_weight_E` and
`prodN_weight_E` are `blocks_count_E`, `starts_E_of_blocks` and `prodN_starts_E` with weights.
Nothing constrains what the adversary submits or queries; `AdvReads` is the read-count premise of
round 203. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round217
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round190 AspisRR.Round196 AspisRR.Round203
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open DecodedFirstReadUnionBound
open AspisRR.Round216
attribute [local instance] Classical.propDecidable

/-- A trace whose decoded first reads number `c` has weight at most `c * capMax`. -/
theorem weight_le_count (t : Table Bytes State) (tr : List (Bytes × State)) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t tr ≤
      (decoderFirstReads AspisRows40.FinalStarts.decFinal t tr : ℚ) * capMax :=
  decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal charge40 capMax
    charge40_le_capMax t tr

/-- One honest call's simulator log: weight at most `perCall + nu * capMax` at any table whose
cells all lie in the full trace, where `nu` is at least `2^18 - 1` when `Ev` holds on it. -/
theorem joint_weight (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (x : Public)
    (full : List (Bytes × State)) (ν : Nat) (hν : Ev full → 262143 ≤ ν)
    (t : Table Bytes State) (htab : ∀ a v, t a = some v → (a, v) ∈ full)
    (hsub : ∀ q ∈ Round163Core.jointLog σ b 18 K x, q ∈ full) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t
        (Round163Core.jointLog σ b 18 K x) ≤ perCall + (ν : ℚ) * capMax := by
  have hsubI : ∀ q ∈ Round163Core.indexedLog σ b K 18 0, q ∈ full :=
    fun q hq => hsub q (by simp [Round163Core.jointLog, hq])
  unfold Round163Core.jointLog
  rw [decoderFirstWeight_append, decoderFirstWeight_append]
  have hI : decoderFirstReads AspisRows40.FinalStarts.decFinal t
      (Round163Core.indexedLog σ b K 18 0) ≤ ν := by
    by_cases hE : Ev full
    · have h1 := AspisRR.Round215.starts_le_liveB t (Round163Core.indexedLog σ b K 18 0)
      have h2 := AspisRR.Round215.indexed_live σ b K 18 0
      have h3 := hν hE
      have h4 : 2 ^ 18 - 1 = 262143 := by norm_num
      rw [h4] at h2
      omega
    · rw [indexed_count_zero σ b K full hE 18 0 t htab hsubI]
      exact Nat.zero_le _
  have hIw : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t
      (Round163Core.indexedLog σ b K 18 0) ≤ (ν : ℚ) * capMax := by
    refine (weight_le_count t _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) capMax_nonneg
  have hB := chain_weight_perCall K x (Round163Core.indexedValue σ b K 18 0)
    (applyTrace t (Round163Core.indexedLog σ b K 18 0))
  have hT : decoderFirstReads AspisRows40.FinalStarts.decFinal
      (applyTrace t (Round163Core.indexedLog σ b K 18 0 ++
        Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))
      [(AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71),
        K (AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))),
       (Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))] = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (starts_le_liveD _ _).trans (le_of_eq ?_)
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq hd
    have hl := of_decide_eq_true hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact liveD_not_of_chal _ _ rfl hl
    · exact liveD_not_of_leaf _ (AspisRR.Round215.indexedAddress_leafShape σ b 0) hl
    · exact liveD_not_of_leaf _ (AspisRR.Round215.indexedAddress_leafShape σ b 1) hl
  have hTw := weight_le_count (applyTrace t (Round163Core.indexedLog σ b K 18 0 ++
        Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))
      [(AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71),
        K (AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))),
       (Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))]
  rw [hT] at hTw
  rw [applyTrace_append] at hTw
  simp only [Nat.cast_zero, zero_mul] at hTw
  rw [← applyTrace_append] at hTw
  linarith

/-- The weighted count of the blocks of an `N`-call run, at a table whose cells and whose blocks
lie in the full trace. -/
theorem blocks_weight_E (tape : Nat → State) (H : Bytes → State)
    (full : List (Bytes × State)) (ν : Nat) (hν : Ev full → 262143 ≤ ν) :
    ∀ (bs : List Blk) (k : Nat), Good tape H bs k →
      ∀ (t : Table Bytes State), (∀ a v, t a = some v → (a, v) ∈ full) →
      (∀ q ∈ bs.flatMap Blk.log, q ∈ full) →
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t (bs.flatMap Blk.log) ≤
        (advCount bs : ℚ) * capMax + (callCount bs : ℚ) * (perCall + (ν : ℚ) * capMax) := by
  intro bs
  induction bs with
  | nil => intro k _ t _ _; simp [advCount, callCount, decoderFirstWeight]
  | cons b bs ih =>
    intro k g t htab hsub
    cases b with
    | adv L =>
      have hL : ∀ q ∈ L, q ∈ full := fun q hq => hsub q (by simp [Blk.log, hq])
      have hR : ∀ q ∈ bs.flatMap Blk.log, q ∈ full :=
        fun q hq => hsub q (by simp [hq])
      have ih' := ih k g (applyTrace t L) (applyTrace_cover t full L htab hL) hR
      have hq := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal t L
      have hw : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t L ≤
          (L.length : ℚ) * capMax :=
        (weight_le_count t L).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) capMax_nonneg)
      simp only [List.flatMap_cons, Blk.log]
      rw [decoderFirstWeight_append, advCount_adv, callCount_adv]
      push_cast
      linarith
    | call S CL v =>
      obtain ⟨hS, _, _, _, hCL, _, g'⟩ := g
      have hSs : ∀ q ∈ S, q ∈ full := fun q hq => hsub q (by simp [Blk.log, hq])
      have hCs : ∀ q ∈ CL, q ∈ full := fun q hq => hsub q (by simp [Blk.log, hq])
      have hR : ∀ q ∈ bs.flatMap Blk.log, q ∈ full :=
        fun q hq => hsub q (by simp [hq])
      have lS : decoderFirstReads AspisRows40.FinalStarts.decFinal t S = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (AspisRR.Round215.starts_le_liveB t S).trans (le_of_eq ?_)
        have := AspisRR.Round215.sampler_live tape H k
        rw [← hS] at this
        exact this
      have lSw : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t S ≤ 0 := by
        have := weight_le_count t S
        rw [lS] at this
        simpa using this
      have tabS := applyTrace_cover t full S htab hSs
      have lC : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 (applyTrace t S) CL ≤
          perCall + (ν : ℚ) * capMax := by
        rw [hCL] at hCs ⊢
        exact joint_weight _ _ H Round155.fixedPublic full ν hν (applyTrace t S) tabS hCs
      have tabSC := applyTrace_cover (applyTrace t S) full CL tabS hCs
      have ih' := ih (k + 1) g' (applyTrace (applyTrace t S) CL) tabSC hR
      simp only [List.flatMap_cons, Blk.log]
      rw [decoderFirstWeight_append, decoderFirstWeight_append, advCount_call, callCount_call,
        applyTrace_append]
      push_cast
      linarith

theorem starts_weight_E (tape : Nat → State) (H : Bytes → State) (bs : List Blk)
    (hg : Good tape H bs 0) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable (bs.flatMap Blk.log) ≤
      (advCount bs : ℚ) * capMax + (callCount bs : ℚ) * perCall +
        (if Ev (bs.flatMap Blk.log) then (callCount bs : ℚ) * 262143 * capMax else 0) := by
  have h := blocks_weight_E tape H (bs.flatMap Blk.log)
    (if Ev (bs.flatMap Blk.log) then 262143 else 0) (by intro hE; rw [if_pos hE])
    bs 0 hg emptyTable (by intro a v h; simp [emptyTable] at h) (fun q hq => hq)
  by_cases hE : Ev (bs.flatMap Blk.log)
  · rw [if_pos hE] at h ⊢
    push_cast at h
    linarith
  · rw [if_neg hE] at h ⊢
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    linarith

/-- The weighted decoded first reads of the prover of the `N`-call endpoint. -/
theorem prodN_weight_E {n : Nat} (tape : Nat → State) (C : CampN n) (H : Bytes → State)
    (Q_H : Nat) (adv : AdvReads tape C H Q_H) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 emptyTable
      (eval H (RoundKS1.prodN tape C)).1 ≤
      ((Q_H : ℚ) * capMax + (n : ℚ) * perCall) +
        (if Ev (eval H (RoundKS1.prodN tape C)).1 then (n : ℚ) * 262143 * capMax else 0) := by
  obtain ⟨l, o, _, cnt, g⟩ := canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  unfold AdvReads at adv
  unfold GR at l o
  rw [o] at adv
  generalize canonBlocks tape H 0 C Round168.Fixed.initial = bs at l adv cnt g
  rw [RoundKS1.prodN_eval]
  dsimp only
  rw [l]
  have hb := starts_weight_E tape H bs g
  have e1 : callCount bs = n := cnt
  have e2 : advCount bs ≤ Q_H := adv
  rw [e1] at hb
  have e3 : (advCount bs : ℚ) * capMax ≤ (Q_H : ℚ) * capMax :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast e2) capMax_nonneg
  split_ifs at hb ⊢ <;> linarith

#print axioms weight_le_count
#print axioms joint_weight
#print axioms blocks_weight_E
#print axioms starts_weight_E
#print axioms prodN_weight_E
end AspisRR.Round217
end
