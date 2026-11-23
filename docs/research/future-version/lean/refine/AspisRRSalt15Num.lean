import AspisRRSalt15Camp

/-! RR-SALT round 15, item 3 (part 2): the terms of the campaign bound at `n = 1` and `n = 1000`,
view budget `Q = 1` and `Q = 2^40`, in units of `2^-100`.

* `Bk_closed`, `nhCall_lin`: round 13's per-call bound `nhCall q` is affine in the cache size `q`:
  `nhCall q = nhCall 0 + (12,582,888 / 2^256) q`.
* `sum_nhCall`: the sum over the calls `m < n` at the cache sizes `Q + m * 18,874,353 + 6,291,457`
  (the view before call `m` has the adversary's `Q` entries and the `m` earlier calls, each with
  at most `6,291,457` sampler entries and `12,582,896` code entries; this per-call count is the
  parameter `grow`, an arithmetic count of the structure of `callCodeR3`, not a formal length
  theorem in this round).
* `touchT`, `seedColl`, `vfColl`: the terms of `genR2_touch_free` (round 10): the seed-guess and
  leaf-guess terms per call at the view budget `Q + m * grow` (NOT the cache size: the sampler log
  is not part of the view budget), the seed collision `C(8n,2)/(2^256 - 1)` and the salt-vector
  collision `C(6,291,456 n, 2)/2^256`, each once per experiment.
* `totalBound n Q` is the SUM of these terms. It is arithmetic, not a theorem about one experiment:
  the NodeHit terms are bounds for the experiment `genR3` (`campaign_nodehit_mean`, with the
  `NoTouch` event and `hg` charged separately), the touch terms are the bounds of `genR2_touch_free`
  for the shape `shapeR3` with its `WOK` premise (a payload table independent of the oracle), which
  `genR3` does not satisfy. The numerals below prove the sizes of those terms; they do not compose
  the two experiments.

Every numeral statement is `2^100 * term <= c` with `c` an explicit rational; the arithmetic is
`norm_num` on closed forms, not a kernel evaluation of a sum over the calls. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt15
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable

/-- Entries one earlier call adds to a later call's view: `6,291,457` sampler entries and
`12,582,896` code entries (`24` trees of `524,287` cells and `8` challenge reads). -/
def grow : Nat := 18874353

theorem Bk_closed (n k : Nat) : Bk n k =
    ((k : ℚ) * ((n : ℚ) + 1) * 262144 +
      262144 * 524288 * ((k : ℚ) * ((k : ℚ) - 1) / 2)) / (2 : ℚ) ^ 256 := by
  induction k generalizing n with
  | zero => simp [Bk]
  | succ k ih =>
    rw [Bk, ih (n + 524288)]
    push_cast
    ring

theorem nhCall_lin (q : Nat) :
    nhCall q = nhCall 0 + 12582888 / (2 : ℚ) ^ 256 * (q : ℚ) := by
  unfold nhCall nodeTotal
  rw [Bk_closed, Bk_closed]
  push_cast
  ring

theorem sum_nhCall (Q0 : Nat) : ∀ n : Nat,
    ∑ m ∈ Finset.range n, nhCall (Q0 + m * grow) =
      (n : ℚ) * nhCall Q0 + 12582888 / (2 : ℚ) ^ 256 * (grow : ℚ) *
        ((n : ℚ) * ((n : ℚ) - 1) / 2) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, nhCall_lin (Q0 + n * grow), nhCall_lin Q0]
    push_cast
    ring

/-- The seed-guess and leaf-guess terms of `genR2_touch_free` for one call with view budget `v`. -/
def touchT (v : Nat) : ℚ :=
  (8 * (v : ℚ)) / ((2 : ℚ) ^ 256 - 1) + (v : ℚ) * 6291456 / (2 : ℚ) ^ 256

theorem touchT_lin (v : Nat) :
    touchT v = (8 / ((2 : ℚ) ^ 256 - 1) + 6291456 / (2 : ℚ) ^ 256) * (v : ℚ) := by
  unfold touchT
  ring

theorem sum_touchT (Q : Nat) : ∀ n : Nat,
    ∑ m ∈ Finset.range n, touchT (Q + m * grow) =
      (8 / ((2 : ℚ) ^ 256 - 1) + 6291456 / (2 : ℚ) ^ 256) *
        ((n : ℚ) * (Q : ℚ) + (grow : ℚ) * ((n : ℚ) * ((n : ℚ) - 1) / 2)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, touchT_lin]
    push_cast
    ring

def seedColl (n : Nat) : ℚ := ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1)
def vfColl (n : Nat) : ℚ := ((n * 6291456).choose 2 : ℚ) / (2 : ℚ) ^ 256

/-- The NodeHit terms summed over the calls. -/
def nodeSum (n Q : Nat) : ℚ := ∑ m ∈ Finset.range n, nhCall (Q + m * grow + 6291457)
/-- The seed-guess and leaf-guess terms summed over the calls. -/
def touchSum (n Q : Nat) : ℚ := ∑ m ∈ Finset.range n, touchT (Q + m * grow)
/-- The two once-per-experiment collision terms. -/
def collSum (n : Nat) : ℚ := seedColl n + vfColl n
/-- The sum of all the terms. -/
def totalBound (n Q : Nat) : ℚ := nodeSum n Q + touchSum n Q + collSum n

theorem nodeSum_eq (n Q : Nat) : nodeSum n Q =
    (n : ℚ) * nhCall (Q + 6291457) + 12582888 / (2 : ℚ) ^ 256 * (grow : ℚ) *
      ((n : ℚ) * ((n : ℚ) - 1) / 2) := by
  unfold nodeSum
  have := sum_nhCall (Q + 6291457) n
  rw [← this]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  ring

theorem touchSum_eq (n Q : Nat) : touchSum n Q =
    (8 / ((2 : ℚ) ^ 256 - 1) + 6291456 / (2 : ℚ) ^ 256) *
        ((n : ℚ) * (Q : ℚ) + (grow : ℚ) * ((n : ℚ) * ((n : ℚ) - 1) / 2)) :=
  sum_touchT Q n

theorem nhCall0_eval : nhCall 0 =
    (24 + 524288 * 276) * 262143 / (2 : ℚ) ^ 256 +
    (24 * 262144 + 262144 * 524288 * 276) / (2 : ℚ) ^ 256 +
    24 * (((262144 * 262143 / 2 : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
    24 * ((524287 * 524286 / 2 : ℚ) / (2 : ℚ) ^ 256) := by
  unfold nhCall nodeTotal
  rw [Bk_closed, PalT, Nat.choose_two_right]
  norm_num

/-- `nhCall 0`, written out. -/
def nhA : ℚ :=
  (24 + 524288 * 276) * 262143 / (2 : ℚ) ^ 256 +
    (24 * 262144 + 262144 * 524288 * 276) / (2 : ℚ) ^ 256 +
    24 * (((262144 * 262143 / 2 : ℕ) : ℚ) / (2 : ℚ) ^ 256) +
    24 * ((524287 * 524286 / 2 : ℚ) / (2 : ℚ) ^ 256)

theorem nhCall_aff (q : Nat) : nhCall q = nhA + 12582888 / (2 : ℚ) ^ 256 * (q : ℚ) := by
  rw [nhCall_lin, nhCall0_eval]
  rfl

/-! ### The numerals -/

theorem num_nodeSum_1_1 :
    (2 : ℚ) ^ 100 * nodeSum 1 1 ≤ 9 / 5000000000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_touchSum_1_1 :
    (2 : ℚ) ^ 100 * touchSum 1 1 ≤ 69 / 1000000000000000000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_collSum_1_1 :
    (2 : ℚ) ^ 100 * collSum 1 ≤ 11 / 50000000000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_totalBound_1_1 :
    (2 : ℚ) ^ 100 * totalBound 1 1 ≤ 1 / 500000000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_nodeSum_1_2p40 :
    (2 : ℚ) ^ 100 * nodeSum 1 1099511627776 ≤ 1 / 6250000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_touchSum_1_2p40 :
    (2 : ℚ) ^ 100 * touchSum 1 1099511627776 ≤ 19 / 250000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_totalBound_1_2p40 :
    (2 : ℚ) ^ 100 * totalBound 1 1099511627776 ≤ 23 / 100000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_nodeSum_1000_1 :
    (2 : ℚ) ^ 100 * nodeSum 1000 1 ≤ 7 / 5000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_touchSum_1000_1 :
    (2 : ℚ) ^ 100 * touchSum 1000 1 ≤ 13 / 20000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_collSum_1000_1 :
    (2 : ℚ) ^ 100 * collSum 1000 ≤ 11 / 50000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_totalBound_1000_1 :
    (2 : ℚ) ^ 100 * totalBound 1000 1 ≤ 11 / 5000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_nodeSum_1000_2p40 :
    (2 : ℚ) ^ 100 * nodeSum 1000 1099511627776 ≤ 1 / 6250000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_touchSum_1000_2p40 :
    (2 : ℚ) ^ 100 * touchSum 1000 1099511627776 ≤ 77 / 1000000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num_totalBound_1000_2p40 :
    (2 : ℚ) ^ 100 * totalBound 1000 1099511627776 ≤ 23 / 100000000000000000000000000 := by
  norm_num [totalBound, nodeSum_eq, touchSum_eq, collSum, seedColl, vfColl, nhCall_aff, nhA, grow, Nat.choose_two_right]

#print axioms num_nodeSum_1_1
#print axioms num_touchSum_1_1
#print axioms num_collSum_1_1
#print axioms num_totalBound_1_1
#print axioms num_nodeSum_1_2p40
#print axioms num_touchSum_1_2p40
#print axioms num_totalBound_1_2p40
#print axioms num_nodeSum_1000_1
#print axioms num_touchSum_1000_1
#print axioms num_collSum_1000_1
#print axioms num_totalBound_1000_1
#print axioms num_nodeSum_1000_2p40
#print axioms num_touchSum_1000_2p40
#print axioms num_totalBound_1000_2p40
#print axioms sum_nhCall
#print axioms nodeSum_eq

end AspisRR.RoundSalt15
end
