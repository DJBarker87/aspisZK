import AspisRRSalt16Comb
import AspisRRSalt15Num

/-! RR-SALT round 16: the terms of `combined_touch_nodehit_ask` in closed form, and their sizes in
units of `2^-100` at `n = 1` and `n = 1000`, `Q = 1` and `Q = 2^40`.

`total16 n Q = seedColl n + touchSum16 n Q + nodeSum n Q` is the right-hand side of
`combined_touch_nodehit_ask` with `Qv m = Q + m * 18,874,353`:

* `seedColl n = C(8n,2) / (2^256 - 1)`: the seed-collision term, once;
* `touchSum16 n Q = sum_{m<n} 8 (Q + m * 18,874,353) / (2^256 - 1)`: TouchLab, both arms, every view
  entry (adversary or honest) charged at its own seed-guess probability;
* `nodeSum n Q = sum_{m<n} nhCall (Q + m * 18,874,353 + 6,291,457)`: round 15's NodeHit terms.

The bounds are `norm_num` on closed forms, not kernel evaluation of a sum over the calls. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt16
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
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6 AspisRR.RoundSalt15
attribute [local instance] Classical.propDecidable

def touchSum16 (n Q : Nat) : ℚ :=
  ∑ m ∈ Finset.range n, (8 * ((Q + m * grow : Nat) : ℚ)) / ((2 : ℚ) ^ 256 - 1)

def total16 (n Q : Nat) : ℚ := seedColl n + touchSum16 n Q + nodeSum n Q

theorem touchSum16_eq (n Q : Nat) : touchSum16 n Q =
    8 / ((2 : ℚ) ^ 256 - 1) *
      ((n : ℚ) * (Q : ℚ) + (grow : ℚ) * ((n : ℚ) * ((n : ℚ) - 1) / 2)) := by
  unfold touchSum16
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The right-hand side of `combined_touch_nodehit_ask` is `total16 n Q`. -/
theorem rhs_eq_total16 (n Q : Nat) :
    ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * ((Q + m.val * 18874353 : Nat) : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Q + m.val * 18874353 + 6291457) = total16 n Q := by
  unfold total16 touchSum16 nodeSum seedColl grow
  rw [Fin.sum_univ_eq_sum_range (fun m => (8 * ((Q + m * 18874353 : Nat) : ℚ)) / ((2 : ℚ) ^ 256 - 1)) n,
    Fin.sum_univ_eq_sum_range (fun m => nhCall (Q + m * 18874353 + 6291457)) n]

/-- The combined theorem with the closed-form total. -/
theorem combined_total {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State)
    (hτ : D.tag ≠ 16) (Q : Nat)
    (hq : ∀ (m : Fin n) (t : Fin (8 * n) → RoundSalt2.NZ) (K : Bytes → State),
      askBlocks (before m.val (canonS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K 0 C
        Round168.Fixed.initial)) ≤ Q) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w)) ≤ total16 n Q := by
  rw [← rhs_eq_total16]
  exact combined_touch_nodehit_ask D C H hτ Q hq

/-- Satisfiability: on the one-call campaign `C1 P`, every hypothesis of `combined_total` holds at
`Q = 0` (the blocks before call `0` are empty), so the theorem applies to a real-shaped instance. -/
theorem sat_combined (D : R3Data) (H : Bytes → State) (hτ : D.tag ≠ 16)
    (P : Program Bytes State Input) :
    mean (fun t : Fin (8 * 1) → RoundSalt2.NZ =>
      mean (fun w : Fin 1 → Fin 24 → Om1 => TotR3 D (C1 P) H t w)) ≤ total16 1 0 :=
  combined_total D (C1 P) H hτ 0 (fun m t K => by
    have : m.val = 0 := by have := m.isLt; omega
    rw [this]
    simp only [canonS_call_eq, C1, before_zero_call, askBlocks]
    simp)

theorem num16_seed_1_1 :
    (2 : ℚ) ^ 100 * seedColl 1 ≤ 31 / 100000000000000000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_touch_1_1 :
    (2 : ℚ) ^ 100 * touchSum16 1 1 ≤ 88 / 1000000000000000000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_node_1_1 :
    (2 : ℚ) ^ 100 * nodeSum 1 1 ≤ 18 / 10000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_total_1_1 :
    (2 : ℚ) ^ 100 * total16 1 1 ≤ 18 / 10000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_seed_1_2p40 :
    (2 : ℚ) ^ 100 * seedColl 1 ≤ 31 / 100000000000000000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_touch_1_2p40 :
    (2 : ℚ) ^ 100 * touchSum16 1 1099511627776 ≤ 97 / 1000000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_node_1_2p40 :
    (2 : ℚ) ^ 100 * nodeSum 1 1099511627776 ≤ 16 / 100000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_total_1_2p40 :
    (2 : ℚ) ^ 100 * total16 1 1099511627776 ≤ 16 / 100000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_seed_1000_1 :
    (2 : ℚ) ^ 100 * seedColl 1000 ≤ 36 / 100000000000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_touch_1000_1 :
    (2 : ℚ) ^ 100 * touchSum16 1000 1 ≤ 83 / 100000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_node_1000_1 :
    (2 : ℚ) ^ 100 * nodeSum 1000 1 ≤ 14 / 10000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_total_1000_1 :
    (2 : ℚ) ^ 100 * total16 1000 1 ≤ 14 / 10000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_seed_1000_2p40 :
    (2 : ℚ) ^ 100 * seedColl 1000 ≤ 36 / 100000000000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_touch_1000_2p40 :
    (2 : ℚ) ^ 100 * touchSum16 1000 1099511627776 ≤ 98 / 1000000000000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_node_1000_2p40 :
    (2 : ℚ) ^ 100 * nodeSum 1000 1099511627776 ≤ 16 / 100000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

theorem num16_total_1000_2p40 :
    (2 : ℚ) ^ 100 * total16 1000 1099511627776 ≤ 16 / 100000000000000000000000000 := by
  norm_num [total16, touchSum16_eq, seedColl, nodeSum_eq, nhCall_aff, nhA, grow, Nat.choose_two_right]

#print axioms num16_seed_1_1
#print axioms num16_touch_1_1
#print axioms num16_node_1_1
#print axioms num16_total_1_1
#print axioms num16_seed_1_2p40
#print axioms num16_touch_1_2p40
#print axioms num16_node_1_2p40
#print axioms num16_total_1_2p40
#print axioms num16_seed_1000_1
#print axioms num16_touch_1000_1
#print axioms num16_node_1000_1
#print axioms num16_total_1000_1
#print axioms num16_seed_1000_2p40
#print axioms num16_touch_1000_2p40
#print axioms num16_node_1000_2p40
#print axioms num16_total_1000_2p40
#print axioms touchSum16_eq
#print axioms rhs_eq_total16
#print axioms combined_total
#print axioms sat_combined

end AspisRR.RoundSalt16
end
