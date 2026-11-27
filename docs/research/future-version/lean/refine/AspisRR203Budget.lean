import AspisRR202Inject

/-! Round 203, item 1: the first-read budget of the `N`-call experiment.

For EVERY number of calls `n`, tape, campaign (queries and honest calls in any order, any
submitted input), decoder and oracle: the first reads of the erased run of `genN` number at
most `Q_H + traceLenN n + 1111`, where `Q_H` bounds the adversary's own reads (the
query-count budget `advBudget` of round 196's `RR_end_collision_partition_N_average`),
`traceLenN n = n * (262145 + 524362)` is the honest read count (each honest call reads its
`2^18` derivation addresses and the trailing empty address, then its `524287 + 75` tree and
semantic reads), and `1111` is the terminal verifier's budget (`AspisR33.verifier_issued`).

* `jointLog_length`: the read list of one honest call has `524287 + 75` entries.
* `blocks_length`: on canonical blocks, the log length is the adversary-origin count plus
  the number of honest calls times `traceLenPerCall`.
* `genN_budget`: the budget, by first reads at most log length.
The only premise is the query-count budget on the adversary's reads. The honest-run
classification of `genN` for `N` calls is `Round196.saved_exactN` (round 196), unchanged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round203
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

theorem jointLog_length (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (x : Public) :
    (Round163Core.jointLog σ b 18 K x).length = Round89.cellCount 18 + 75 := by
  simp only [Round163Core.jointLog, List.length_append, Round163Core.indexed_log_length,
    Round77.build_length, List.length_cons, List.length_nil]

theorem blocks_length (tape : Nat → State) (H : Bytes → State) :
    ∀ (bs : List Blk) (k : Nat), Good tape H bs k →
      (bs.flatMap Blk.log).length =
        ((bs.flatMap Blk.orig).filter (fun o => o = VisitTrace.Origin.adversary)).length +
        (bs.filter Blk.isCall).length * traceLenPerCall := by
  intro bs
  induction bs with
  | nil => intro k _; simp
  | cons b bs ih =>
    intro k g
    cases b with
    | adv L =>
      have ih' := ih k g
      simp only [List.flatMap_cons, List.length_append, Blk.log, Blk.orig, List.filter_append,
        List.filter_replicate, Blk.isCall, List.filter_cons] at ih' ⊢
      simp only [decide_true, ite_true, List.length_replicate, Bool.false_eq_true, ite_false]
      omega
    | call S CL v =>
      obtain ⟨hS, _, _, _, hCL, _, g'⟩ := g
      have ih' := ih (k+1) g'
      have lS : S.length = 262144 + 1 := by rw [hS]; exact sampleN_length tape H k
      have lC : CL.length = 524287 + 75 := by
        rw [hCL, jointLog_length]; rfl
      simp only [List.flatMap_cons, List.length_append, Blk.log, Blk.orig, List.filter_append,
        List.filter_replicate, Blk.isCall, List.filter_cons] at ih' ⊢
      simp only [show VisitTrace.Origin.sampler ≠ VisitTrace.Origin.adversary from by decide,
        show VisitTrace.Origin.simulator ≠ VisitTrace.Origin.adversary from by decide,
        decide_false, Bool.false_eq_true, ite_false, List.length_nil, ite_true,
        List.length_cons, lS, lC]
      unfold traceLenPerCall at *
      omega

theorem genN_budget {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (Q_H : Nat)
    (advBudget : ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H) :
    firstReads emptyTable (eval H (erase (genN tape C D))).1 ≤ Q_H + traceLenN n + 1111 := by
  obtain ⟨l, o, _, cnt, g⟩ := canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  have ver : (verLog D H (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
      Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1).length ≤ 1111 :=
    AspisR33.verifier_issued D _ H _ _
  have full := run_experiment_full D H
    (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  have bl := blocks_length tape H _ 0 g
  unfold GR at l o
  rw [o] at advBudget
  apply (VerifierCallBudget.firstReads_le_length _ _).trans
  rw [← congrArg Prod.fst (run_projection H (genN tape C D))]
  unfold genN
  rw [full.1, List.length_append, l, bl, cnt]
  unfold traceLenN
  omega

/-- The same budget with round 191's per-call figure `Qc` (which exceeds the trace length). -/
theorem genN_budget_Qc {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (Q_H : Nat)
    (advBudget : ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H) :
    firstReads emptyTable (eval H (erase (genN tape C D))).1 ≤ Q_H + Qc n + 1111 := by
  have h := genN_budget tape C D H Q_H advBudget
  have := trace_vs_first n
  omega

#print axioms jointLog_length
#print axioms blocks_length
#print axioms genN_budget
#print axioms genN_budget_Qc
end AspisRR.Round203
end
