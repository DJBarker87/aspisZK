import AspisRRSalt16Touch
import AspisRRSalt7Seeds
import AspisRRSalt15Sat

/-! RR-SALT round 16, item 3: one combined theorem over the `genR3` experiment, TouchLab and NodeHit
for all `n` calls at once.

The randomness is the `8 n` seeds `t` (uniform non-zero) and the answers `w m : Fin 24 -> Om1` at the
`24 * 2^18` derivation addresses of every call `m`, pre-sampled (round 160's pre-sampling at the
honest derivation addresses, as `ovAll`). The oracle elsewhere is any fixed complete oracle `H`.
The quantity `TotR3 D C H t w` is a charge sheet, not a probability of one event:

* if the seeds are not pairwise distinct (`t` not injective): `1` (the seed-collision event);
* otherwise the sum over the calls `m < n` of: `1` if the view of `genR3` before call `m` (under the
  oracle `ovAll D tape H w`) contains a derivation address of call `m` (the event `not NoTouch`,
  TouchLab, both arms), else the NodeHit quantity of call `m` (`NodeHitCall`).

`combined_touch_nodehit`: for every complete oracle `H`, every campaign `C` and every `D` with
`D.tag != 16`, and every view-length bound `Qv m` valid on every tape and oracle, the mean of
`TotR3` over `(t, w)` is at most
`C(8n,2) / (2^256 - 1) + sum_m 8 Qv(m) / (2^256 - 1) + sum_m nhCall (Qv m + 6,291,457)`.
The premises are the tag, and the view-length budgets. `combined_touch_nodehit_ask` takes them from
a count `Q` of adversary blocks before every call (`viewR3_length_budget`): `Qv m = Q + m *
18,874,353`.

The oracle outside the derivation addresses is arbitrary and fixed; every bound is uniform in it, so
any mixture over `H` (a lazily sampled or uniform oracle outside the derivation addresses, the
uniform measure on the oracle space being the product of the measure on the derivation addresses and
the measure outside) obeys the same bound. `combined_mixture` records the mixture over a finite
family of oracles. The identification of the uniform mean over the full oracle space with that
mixture is not a finite mean in this development and is not compiled here. -/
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

/-- Pairwise distinct seeds give injective derivation addresses over all calls. -/
theorem inj_derivAll {n : Nat} (D : R3Data) (t : Fin (8 * n) → RoundSalt2.NZ)
    (ht : Function.Injective t) : Function.Injective (derivAll (n := n) D (tapeOf t)) :=
  derivAll_inj_of_seeds D (tapeOf t) (fun m m' k k' hk hk' e => by
    rw [tapeOf_at t m.val k m.isLt hk, tapeOf_at t m'.val k' m'.isLt hk'] at e
    have h1 := ht (Subtype.ext e)
    have h2 := congrArg Fin.val h1
    simp only [idxF] at h2
    exact ⟨Fin.ext (by omega), by omega⟩)

/-- The charge sheet of the experiment. -/
def TotR3 {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State)
    (t : Fin (8 * n) → RoundSalt2.NZ) (w : Fin n → Fin 24 → Om1) : ℚ :=
  if Function.Injective t then
    ∑ m : Fin n, (if NoTouch D (tapeOf t) m.val
        (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t))
          (ovAll D (tapeOf t) H w) C m.val).1
      then NodeHitCall D (tapeOf t) C (ovAll D (tapeOf t) H w) m.val else 1)
  else 1

/-- The background touch indicator of call `m`. -/
def bgInd {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (t : Fin (8 * n) → RoundSalt2.NZ) (w : Fin n → Fin 24 → Om1) : ℚ :=
  if ∃ e ∈ bgView D C H m w t, ∃ ju, derivA D (tapeOf t) m.val ju = e.1 then 1 else 0

theorem bgInd_nonneg {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (t : Fin (8 * n) → RoundSalt2.NZ) (w : Fin n → Fin 24 → Om1) : 0 ≤ bgInd D C H m t w := by
  unfold bgInd; split <;> norm_num

/-- Pointwise, on injective seeds, the charge sheet is the NodeHit sum plus the background touch
indicators. -/
theorem tot_pointwise {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State)
    (t : Fin (8 * n) → RoundSalt2.NZ) (ht : Function.Injective t) (w : Fin n → Fin 24 → Om1) :
    TotR3 D C H t w ≤ NHtot D (tapeOf t) C H w + ∑ m : Fin n, bgInd D C H m t w := by
  have hg := inj_derivAll D t ht
  unfold TotR3 NHtot
  rw [if_pos ht, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  have hinj := derivInj_of_global D (tapeOf t) hg m
  by_cases hnt : NoTouch D (tapeOf t) m.val (viewS (sampleR D.P D.acc (tapeOf t))
      (callCodeR3 D (tapeOf t)) (ovAll D (tapeOf t) H w) C m.val).1
  · rw [if_pos hnt, if_pos hnt]
    have := bgInd_nonneg D C H m t w
    linarith
  · rw [if_neg hnt, if_neg hnt]
    have h1 := ovAll_eq D (tapeOf t) hg m H w
    rw [h1] at hnt
    have h2 : ¬ NoTouch D (tapeOf t) m.val (viewS (sampleR D.P D.acc (tapeOf t))
        (callCodeR3 D (tapeOf t)) (ovExc D (tapeOf t) m H w) C m.val).1 :=
      fun h => hnt ((noTouch_ov_iff D (tapeOf t) C m.val hinj (ovExc D (tapeOf t) m H w)
        (w m)).mpr h)
    have gd : GuardM D (tapeOf t) m := fun x y _ _ e => hg e
    have hb : bgInd D C H m t w = 1 := by
      unfold bgInd bgView
      rw [if_pos gd]
      unfold NoTouch at h2
      push_neg at h2
      rw [if_pos h2]
    rw [hb]
    norm_num

/-- The conditional-on-seeds bound: for fixed seeds the mean over the answers `w` of the charge
sheet is at most the seed-collision indicator, the NodeHit terms and the mean of the background
touch indicators. -/
theorem tot_inner {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (hτ : D.tag ≠ 16)
    (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State) (t : Fin (8 * n) → RoundSalt2.NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv m)
    (t : Fin (8 * n) → RoundSalt2.NZ) :
    mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w) ≤
      ((if Function.Injective t then (0 : ℚ) else 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457)) +
        ∑ m : Fin n, mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w) := by
  have hnn : 0 ≤ ∑ m : Fin n, nhCall (Qv m + 6291457) :=
    Finset.sum_nonneg (fun m _ => nhCall_nonneg _)
  have hnn2 : 0 ≤ ∑ m : Fin n, mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w) :=
    Finset.sum_nonneg (fun m _ => FS.mean_nonneg (fun w => bgInd_nonneg D C H m t w))
  by_cases ht : Function.Injective t
  · rw [if_pos ht]
    have hg := inj_derivAll D t ht
    calc mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w)
        ≤ mean (fun w : Fin n → Fin 24 → Om1 =>
            NHtot D (tapeOf t) C H w + ∑ m : Fin n, bgInd D C H m t w) :=
          FS.mean_mono (fun w => tot_pointwise D C H t ht w)
      _ = mean (fun w : Fin n → Fin 24 → Om1 => NHtot D (tapeOf t) C H w) +
          ∑ m : Fin n, mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w) := by
          rw [FS.mean_add (fun w : Fin n → Fin 24 → Om1 => NHtot D (tapeOf t) C H w)
            (fun w : Fin n → Fin 24 → Om1 => ∑ m : Fin n, bgInd D C H m t w)]
          rw [mean_sum_fin (fun (m : Fin n) (w : Fin n → Fin 24 → Om1) => bgInd D C H m t w)]
      _ ≤ _ := by
          have := campaign_nodehit_mean D (tapeOf t) C H hτ hg Qv (fun m K => budget m K t)
          linarith
  · rw [if_neg ht]
    have e : mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w) = 1 := by
      have : (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w) = fun _ => (1 : ℚ) := by
        funext w; simp only [TotR3, if_neg ht]
      rw [this]
      exact mean_const 1
    rw [e]
    linarith

/-- The combined theorem. -/
theorem combined_touch_nodehit {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State)
    (hτ : D.tag ≠ 16) (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State) (t : Fin (8 * n) → RoundSalt2.NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv m) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w)) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457) := by
  set S : ℚ := ∑ m : Fin n, nhCall (Qv m + 6291457) with hS
  have step1 : mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w)) ≤
      mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        ((if Function.Injective t then (0 : ℚ) else 1) + S) +
          ∑ m : Fin n, mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w)) :=
    FS.mean_mono (fun t => tot_inner D C H hτ Qv budget t)
  have eA : mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        ((if Function.Injective t then (0 : ℚ) else 1) + S) +
          ∑ m : Fin n, mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w)) =
      (mean (fun t : Fin (8 * n) → RoundSalt2.NZ => if Function.Injective t then (0 : ℚ) else 1) + S) +
        ∑ m : Fin n, mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
          mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w)) := by
    rw [FS.mean_add (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        (if Function.Injective t then (0 : ℚ) else 1) + S)
      (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        ∑ m : Fin n, mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w))]
    rw [FS.mean_add (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        (if Function.Injective t then (0 : ℚ) else 1)) (fun _ => S)]
    rw [mean_const S]
    rw [mean_sum_fin (fun (m : Fin n) (t : Fin (8 * n) → RoundSalt2.NZ) =>
      mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w))]
  have hA : mean (fun t : Fin (8 * n) → RoundSalt2.NZ => if Function.Injective t then (0 : ℚ) else 1) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
    have h := AspisRR.RoundSalt7.seeds_not_inj_gen (A := RoundSalt2.NZ) (8 * n)
    have c := RoundSalt2.card_NZ_rat
    rw [c] at h
    convert h using 3
    rename_i x
    by_cases hp : Function.Injective x <;> simp [hp]
  have hB : ∀ m : Fin n, mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w)) ≤
      (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) := by
    intro m
    rw [mean_comm (fun (t : Fin (8 * n) → RoundSalt2.NZ) (w : Fin n → Fin 24 → Om1) =>
      bgInd D C H m t w)]
    calc mean (fun w : Fin n → Fin 24 → Om1 =>
          mean (fun t : Fin (8 * n) → RoundSalt2.NZ => bgInd D C H m t w))
        ≤ mean (fun _ : Fin n → Fin 24 → Om1 => (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1)) :=
          FS.mean_mono (fun w => touch_bg_mean D C H m w (Qv m) (fun K t => budget m K t))
      _ = _ := mean_const _
  have hB' : ∑ m : Fin n, mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      mean (fun w : Fin n → Fin 24 → Om1 => bgInd D C H m t w)) ≤
      ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) :=
    Finset.sum_le_sum (fun m _ => hB m)
  rw [eA] at step1
  linarith

/-- Any mixture over a finite family of oracles outside the derivation addresses obeys the same
bound. -/
theorem combined_mixture {n : Nat} (D : R3Data) (C : CampN n) (r : Nat) [NeZero r]
    (Hs : Fin r → Bytes → State)
    (hτ : D.tag ≠ 16) (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State) (t : Fin (8 * n) → RoundSalt2.NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv m) :
    mean (fun i : Fin r => mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C (Hs i) t w))) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457) := by
  calc _ ≤ mean (fun _ : Fin r => ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457)) :=
        FS.mean_mono (fun i => combined_touch_nodehit D C (Hs i) hτ Qv budget)
    _ = _ := mean_const _

/-- The same with the view-length budgets taken from a count `Q` of adversary blocks before every
call (on every oracle and tape): `Qv m = Q + m * 18,874,353`. -/
theorem combined_touch_nodehit_ask {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State)
    (hτ : D.tag ≠ 16) (Q : Nat)
    (hq : ∀ (m : Fin n) (t : Fin (8 * n) → RoundSalt2.NZ) (K : Bytes → State),
      askBlocks (before m.val (canonS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K 0 C
        Round168.Fixed.initial)) ≤ Q) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C H t w)) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * ((Q + m.val * 18874353 : Nat) : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Q + m.val * 18874353 + 6291457) :=
  combined_touch_nodehit D C H hτ (fun m => Q + m.val * 18874353)
    (fun m K t => viewR3_length_budget D (tapeOf t) C m.val m.isLt Q (fun K' => hq m t K') K)

#print axioms inj_derivAll
#print axioms tot_pointwise
#print axioms tot_inner
#print axioms combined_touch_nodehit
#print axioms combined_mixture
#print axioms combined_touch_nodehit_ask

end AspisRR.RoundSalt16
end
