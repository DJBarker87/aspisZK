import AspisRR215Dead
import AspisRR203Budget
import AspisRR176Addresses
import AspisRR196_192Shape

/-! Round 215, item 1 (second part): the count of honest reads on which `decFinal` can start a
decode, per call, in the `N`-call run.

For every number of calls `n`, tape, campaign (adversary reads and honest calls in any order,
any submitted input) and oracle `H`:

* every sampler-origin entry is a derivation address or the empty read (`decFinal_none_derivation`);
* every honest leaf address is `[16, t] ++ 480 zero bytes ++ salt` (`decFinal_none_leaf`);
* so the decoded first reads of the log of `prodN tape C` number at most the adversary's reads
  plus `n * liveCall`, where `liveCall = (2^18 - 1) + 75 = 262,218` counts, per call, the
  `2^18 - 1` tree-node reads, the 72 duplex-chain reads, the challenge read and the two
  reopened leaf reads (the two reopened leaf reads are counted although they are dead; the
  bound is an upper bound).

Not shown: that the node reads or the chain reads cannot decode. `node_parse_witness`
(`AspisRR215Dead`) shows only that the node frame can parse as an absorb frame; a node read decodes
only at a table that contains a chain of earlier cells leading to its first 32 bytes, which is
a property of the oracle's answers, not of the address. Nothing here constrains what the
adversary submits or queries; `AdvReads` is the existing read-count premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round215
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round190 AspisRR.Round196 AspisRR.Round203
open DecodedFirstReadUnionBound
attribute [local instance] Classical.propDecidable

/-- The addresses not known to be rejected by `decFinal`. -/
def liveB (b : Bytes) : Prop := ¬ (SamplerShape b ∨ LeafShape b)

theorem hdead_live (b : Bytes) (h : ¬ liveB b) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal b T = none := by
  unfold liveB at h
  rw [not_not] at h
  rcases h with h | h
  · exact decFinal_none_derivation b h T
  · exact decFinal_none_leaf b h T

/-- Decoded first reads are at most the live entries of the trace. -/
theorem starts_le_liveB (T : Table Bytes State) (tr : List (Bytes × State)) :
    decoderFirstReads AspisRows40.FinalStarts.decFinal T tr ≤
      (tr.filter (fun q => decide (liveB q.1))).length :=
  starts_le_live _ liveB hdead_live T tr

/-- A leaf address is a leaf shape. -/
theorem indexedAddress_leafShape (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    LeafShape (Round163Core.indexedAddress σ b i) := by
  refine ⟨Round84.treeTag .C1, bytes (σ b i), ?_, ?_⟩
  · exact Round176.indexed_address_frame σ b i
  · have := Round196.leaf_width_N σ b i
    omega

/-- The live entries of an indexed tree log are at most its node entries. -/
theorem indexed_live (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ n i, (((Round163Core.indexedLog σ b K n i).filter
        (fun q => decide (liveB q.1))).length) ≤ 2 ^ n - 1 := by
  intro n
  induction n with
  | zero =>
    intro i
    have hd : ¬ liveB (Round163Core.indexedAddress σ b i) := by
      unfold liveB; rw [not_not]; exact Or.inr (indexedAddress_leafShape σ b i)
    simp [Round163Core.indexedLog, hd]
  | succ n ih =>
    intro i
    have h1 := ih (2 * i)
    have h2 := ih (2 * i + 1)
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hl : ((([(AspisRR.Fixed.nodeAddress ((Round163Core.indexedValue σ b K n (2*i)))
        ((Round163Core.indexedValue σ b K n (2*i+1))),
        Round163Core.indexedValue σ b K (n+1) i)] : List (Bytes × State)).filter
        (fun q => decide (liveB q.1))).length) ≤ 1 := by
      exact (List.length_filter_le _ _).trans (by simp)
    simp only [Round163Core.indexedLog, List.filter_append, List.length_append]
    rw [pow_succ]
    omega

/-- The live entries of one honest call's simulator log: tree nodes plus the 75 other reads. -/
theorem joint_live (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (x : Public) :
    (((Round163Core.jointLog σ b 18 K x).filter (fun q => decide (liveB q.1))).length) ≤
      (2 ^ 18 - 1) + 75 := by
  have hI := indexed_live σ b K 18 0
  unfold Round163Core.jointLog
  simp only [List.filter_append, List.length_append]
  have hB := (List.length_filter_le (fun q : Bytes × State => decide (liveB q.1))
    (Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))
  rw [Round77.build_length] at hB
  have hT := List.length_filter_le (fun q : Bytes × State => decide (liveB q.1))
    [(Fixed.challengeInput (Round77.buildState K x (Round163Core.indexedValue σ b K 18 0)
        Round87.payload 71),
      K (Fixed.challengeInput (Round77.buildState K x (Round163Core.indexedValue σ b K 18 0)
        Round87.payload 71))),
     (Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
     (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))]
  simp only [List.length_cons, List.length_nil] at hT
  omega

/-- The live entries of the sampler log of one call: none. -/
theorem sampler_live (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    (((eval H (sampleN tape a 0)).1.filter (fun q => decide (liveB q.1))).length) = 0 := by
  rw [sampleN_eval]
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [decide_eq_true_eq]
  unfold liveB
  rw [not_not]
  rcases List.mem_append.mp hq with m | m
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp m
    left; right
    unfold inputsN at hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    refine ⟨_, rfl, ?_⟩
    norm_num [deriveN, Round84.privateTag, bytes_length]
  · have : q = ([], H []) := List.mem_singleton.mp m
    subst this
    left; left; rfl

/-- Live entries of a block list: adversary reads plus `liveCall` per honest call. -/
theorem live_blocks (tape : Nat → State) (H : Bytes → State) :
    ∀ (bs : List Blk) (k : Nat), Good tape H bs k →
      (((bs.flatMap Blk.log).filter (fun q => decide (liveB q.1))).length) ≤
        ((bs.flatMap Blk.orig).filter (fun o => o = VisitTrace.Origin.adversary)).length +
        (bs.filter Blk.isCall).length * ((2 ^ 18 - 1) + 75) := by
  intro bs
  induction bs with
  | nil => intro k _; simp
  | cons b bs ih =>
    intro k g
    cases b with
    | adv L =>
      have ih' := ih k g
      have hf := List.length_filter_le (fun q : Bytes × State => decide (liveB q.1)) L
      simp only [List.flatMap_cons, List.filter_append, List.length_append, Blk.log, Blk.orig,
        List.filter_replicate, Blk.isCall, List.filter_cons] at ih' ⊢
      simp only [decide_true, ite_true, List.length_replicate, Bool.false_eq_true, ite_false]
      omega
    | call S CL v =>
      obtain ⟨hS, _, _, _, hCL, _, g'⟩ := g
      have ih' := ih (k+1) g'
      have lS : ((S.filter (fun q => decide (liveB q.1))).length) = 0 := by
        rw [hS]; exact sampler_live tape H k
      have lC := joint_live (saltsN tape v.history) (baseN k) H Round155.fixedPublic
      rw [← hCL] at lC
      simp only [List.flatMap_cons, List.filter_append, List.length_append, Blk.log, Blk.orig,
        List.filter_replicate, Blk.isCall, List.filter_cons] at ih' ⊢
      simp only [show VisitTrace.Origin.sampler ≠ VisitTrace.Origin.adversary from by decide,
        show VisitTrace.Origin.simulator ≠ VisitTrace.Origin.adversary from by decide,
        decide_false, Bool.false_eq_true, ite_false, List.length_nil, ite_true,
        List.length_cons]
      omega

/-- Per call, the reads on which `decFinal` can start a decode, as counted here. -/
abbrev liveCall : Nat := (2 ^ 18 - 1) + 75

theorem liveCall_val : liveCall = 262218 := by norm_num [liveCall]

/-- The decoded first reads of the prover `prodN` of the `N`-call endpoint: at most the
adversary's reads plus `liveCall` per honest call. -/
theorem prodN_starts {n : Nat} (tape : Nat → State) (C : CampN n) (H : Bytes → State)
    (Q_H : Nat) (adv : AdvReads tape C H Q_H) :
    decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (RoundKS1.prodN tape C)).1 ≤ Q_H + n * liveCall := by
  obtain ⟨l, o, _, cnt, g⟩ := canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  have bl := live_blocks tape H _ 0 g
  unfold AdvReads at adv
  unfold GR at l o
  rw [o] at adv
  rw [RoundKS1.prodN_eval]
  dsimp only
  rw [l]
  refine (starts_le_liveB emptyTable _).trans ?_
  rw [cnt] at bl
  rw [liveCall_val]
  omega

#print axioms hdead_live
#print axioms starts_le_liveB
#print axioms indexedAddress_leafShape
#print axioms indexed_live
#print axioms joint_live
#print axioms sampler_live
#print axioms live_blocks
#print axioms liveCall_val
#print axioms prodN_starts
end AspisRR.Round215
end
