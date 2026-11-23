import AspisRR224Routes
import AspisRRKS2Campaign

/-! Round 225, item 1 (first part): the shared-oracle union over `k` end experiments.

`jointRec P k` runs the programs `P 0, ..., P (k-1)` one after the other against ONE lazily sampled
table, recording the view (log and outcome) of each.  Every program is deterministic given the
oracle, so under every oracle `H` the `i`-th recorded view is `eval H (P i)` (`joint_get`).
`campRRMass P k` is the mass of the event "for some `i < k` the `i`-th run is a weak win
(`AspisRR.WinRR`) under the one extractor-coin vector".

* `campRRMass_le_sum`: `campRRMass P k <= sum_i weakMass (P i)`.  This is a union bound for ANY family of
  `k` programs sharing one oracle; it says nothing about how the family arises.
* `RR_campaign_blackbox_ev`: for a family `C i : CampN n` (the prefix adversaries of a campaign, each
  with the earlier verifier passes inside its own program), the mean over honest tapes of the union mass is at
  most the sum of the `RR_end_N_comp_G_ev` bounds at the budgets of each prefix.  Each budget is a premise
  of round 224's theorem; nothing constrains what any adversary submits or queries.
* `bbUnits`: the dominant terms of that sum, in units of `2^-100`, in closed form. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round225
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
open AspisRR.Round211 AspisRR.Round214
open AspisRR.Round216 (shiftEps)
open AspisRR.Round224
attribute [local instance] Classical.propDecidable

def jointRec {O : Type} (P : Nat → Program Bytes State O) :
    Nat → Program Bytes State (List (View Bytes State O))
  | 0 => .done []
  | k+1 => bind (jointRec P k) fun rs =>
      bind (OracleProgramRecording.record (P k)) fun r => .done (rs ++ [r])

theorem joint_eval2 {O : Type} (P : Nat → Program Bytes State O) (H : Bytes → State) (k : Nat) :
    (eval H (jointRec P k)).2 = (List.range k).map (fun i => eval H (P i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [jointRec, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil,
        List.range_succ, List.map_append, List.map_cons, List.map_nil, ih]

theorem joint_get {O : Type} (P : Nat → Program Bytes State O) (H : Bytes → State) (k i : Nat)
    (hi : i < k) : (eval H (jointRec P k)).2[i]? = some (eval H (P i)) := by
  rw [joint_eval2]
  simp [hi]

theorem joint_length {O : Type} (P : Nat → Program Bytes State O) (H : Bytes → State) (k : Nat) :
    (eval H (jointRec P k)).2.length = k := by
  rw [joint_eval2]
  simp

def winU (k : Nat) (v : List Run) (c : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ i, i < k ∧ ∃ r, v[i]? = some r ∧ WinRR r c

def campRRMass (P : Nat → Program Bytes State (Outcome × Bool)) (k : Nat) : ℚ :=
  lazyMean (jointRec P k) emptyTable
    (fun v => mean (fun c : GSConcreteByteDecoderBank.RawCoins => if winU k v.2 c then (1:ℚ) else 0))

theorem campRRMass_le_sum (P : Nat → Program Bytes State (Outcome × Bool)) (k : Nat) :
    campRRMass P k ≤ ∑ i ∈ Finset.range k, weakMass (P i) := by
  unfold campRRMass
  have h1 : lazyMean (jointRec P k) emptyTable
      (fun v => mean (fun c : GSConcreteByteDecoderBank.RawCoins =>
        if winU k v.2 c then (1:ℚ) else 0)) ≤
      lazyMean (jointRec P k) emptyTable (fun v => ∑ i ∈ Finset.range k,
        mean (fun c : GSConcreteByteDecoderBank.RawCoins =>
          if (∃ r, v.2[i]? = some r ∧ WinRR r c) then (1:ℚ) else 0)) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [← AspisRR.RoundKS2.mean_sum_range]
    refine mean_mono (fun c => ?_)
    by_cases hw : winU k (eval H (jointRec P k)).2 c
    · obtain ⟨i, hik, r, hr, hwin⟩ := hw
      rw [if_pos ⟨i, hik, r, hr, hwin⟩]
      have hnn : ∀ j ∈ Finset.range k, (0:ℚ) ≤
          (if (∃ r, (eval H (jointRec P k)).2[j]? = some r ∧ WinRR r c) then (1:ℚ) else 0) := by
        intro j _
        split_ifs <;> norm_num
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.mpr hik))
      rw [if_pos ⟨r, hr, hwin⟩]
    · rw [if_neg hw]
      apply Finset.sum_nonneg
      intro j _
      split_ifs <;> norm_num
  refine h1.trans ?_
  rw [AspisRR.RoundKS2.lazyMean_sum_range (jointRec P k) emptyTable
    (fun i v => mean (fun c : GSConcreteByteDecoderBank.RawCoins =>
      if (∃ r, v.2[i]? = some r ∧ WinRR r c) then (1:ℚ) else 0)) k]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  unfold weakMass
  apply le_of_eq
  apply AspisR1.OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [joint_get P H k i hik, Option.some.injEq, exists_eq_left']

theorem mean_sum_tape {n : Nat} (f : Nat → (Fin n → State) → ℚ) (k : Nat) :
    mean (fun t : Fin n → State => ∑ i ∈ Finset.range k, f i t) =
      ∑ i ∈ Finset.range k, mean (f i) :=
  AspisRR.RoundKS2.mean_sum_range f k

/-- The right-hand side of round 224's `RR_end_N_comp_G_ev`. -/
def endBound (n Q_H : Nat) (Qv : Nat → Nat) (c : Nat) : ℚ :=
  ksEpsG (Round191.traceLenN n + Q_H) Q_H (shiftEps (Round191.traceLenN n + Q_H + 1111)) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n (64 * QRef n c) (QRef n c) + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256

theorem RR_campaign_blackbox_ev {n k : Nat} (C : Nat → CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat → Nat)
    (coins : HonestIdeal.Coins) (Qv : Nat → Nat → Nat)
    (viewBudget : ∀ i, i < k → ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' (C i) m).1.length ≤ Qv i m)
    (advBudget : ∀ i, i < k → AdvBudgetN (C i) (Q_H i))
    (c : Nat → Nat) (hcomp : ∀ i, i < k → ∀ J : Bytes → State, CampComp J (C i) 0 (c i)) :
    mean (fun t : Fin n → State =>
        campRRMass (fun i => erase (genN (extTape t) (C i) D)) k) ≤
      ∑ i ∈ Finset.range k, endBound n (Q_H i) (Qv i) (c i) := by
  have h1 : mean (fun t : Fin n → State =>
        campRRMass (fun i => erase (genN (extTape t) (C i) D)) k) ≤
      mean (fun t : Fin n → State => ∑ i ∈ Finset.range k,
        weakMass (erase (genN (extTape t) (C i) D))) :=
    mean_mono (fun t => campRRMass_le_sum _ k)
  refine h1.trans ?_
  rw [mean_sum_tape (fun i t => weakMass (erase (genN (extTape t) (C i) D))) k]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  exact RR_end_N_comp_G_ev (C i) D iv (Q_H i) coins (Qv i) (viewBudget i hik) (advBudget i hik)
    (c i) (hcomp i hik)

/-- Dominant terms of the sum, in units of `2^-100`: prefix `i` has `Q + V * i` adversary-origin reads
(its own `Q` and `V` for each earlier verifier pass), each charged at the proved upper bound
`9063/320000` units, and the fixed verifier charge `0.15068` units. -/
def bbUnits (k Q V : Nat) : ℚ :=
  ∑ i ∈ Finset.range k, (((Q + V * i : Nat) : ℚ) * (9063 / 320000) + 15068 / 100000)

theorem bbUnits_closed (k Q V : Nat) :
    bbUnits k Q V = (k : ℚ) * Q * (9063 / 320000) +
      (V : ℚ) * (9063 / 320000) * ((k : ℚ) * ((k : ℚ) - 1) / 2) + (k : ℚ) * (15068 / 100000) := by
  unfold bbUnits
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

theorem bb_k1 (Q V : Nat) :
    bbUnits 1 Q V = (Q : ℚ) * (9063 / 320000) + 15068 / 100000 := by
  rw [bbUnits_closed]; push_cast; ring

/-- At `k = 2^20`, `Q = 0`, `V = 1111`: the dominant terms exceed `(Q + k)` units. -/
theorem bb_exceeds_q0 : ((0 : Nat) : ℚ) + ((2^20 : Nat) : ℚ) < bbUnits (2^20) 0 1111 := by
  rw [bbUnits_closed]; norm_num

/-- At `k = 2^20`, `Q = 2^40`, `V = 1111`. -/
theorem bb_exceeds_q40 : ((2^40 : Nat) : ℚ) + ((2^20 : Nat) : ℚ) < bbUnits (2^20) (2^40) 1111 := by
  rw [bbUnits_closed]; norm_num

/-- Two submissions, no adversary reads of its own, already exceed `Q + k` units. -/
theorem bb_exceeds_k2 : ((0 : Nat) : ℚ) + ((2 : Nat) : ℚ) < bbUnits 2 0 1111 := by
  rw [bbUnits_closed]; norm_num

#print axioms joint_eval2
#print axioms joint_get
#print axioms joint_length
#print axioms mean_sum_tape
#print axioms bb_k1
#print axioms campRRMass_le_sum
#print axioms RR_campaign_blackbox_ev
#print axioms bbUnits_closed
#print axioms bb_exceeds_q0
#print axioms bb_exceeds_q40
#print axioms bb_exceeds_k2
end AspisRR.Round225
end
