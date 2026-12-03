import RplBoundDefs

/-! Complete FixE multi-row redirect-resistance bound `B(b, m)` matching
`AspisRRFixEFinal.rr_contract_generic_final_fixE_of_withheld` (archive
`aspis/rr-released-20261202` at `420599e3bdf`, `AspisRRFixEFinal.lean:343-393`):
* `K = 1408` (per-row inventory cap, independent of `m`)
* `P = 10464 * m` (labels and targets unioned over `Fin m`)
* `M = b.calls * (10464 * m)` (`extra = []`)
* Root term carries factor `b.calls * m * 3`
* Unrounded transport `eps0Unrounded` (`V = 1111`, `Pw = 0`, `Np = 0`, `epsChk = 0`),
  `S = 1252 * calls`, `I = 1111 * submissions`, `P_actual = 120` in `B4Prime`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.MultiRplBound

open ManySpend.RplBound

def P_labels_multi (m : Nat) : Nat := 10464 * m

def M_targets_multi (b : HonestCall.Budget) (m : Nat) : Nat :=
  b.calls * P_labels_multi m

/-- Term 2 (FixE): Root / row-indexed inventory (`K = 1408`, factor `calls * m * 3`) /
collision / target-set (`P = 10464 * m`) term. -/
def term2RootMulti (b : HonestCall.Budget) (m : Nat) : ℚ :=
  ((b.calls * m * 3 : Nat) : ℚ) * ((Nr b : ℚ) * AspisRR.RealCaseR.kernelC 1408) +
  AspisR1.BinCombinedMerkleCollision.kappa (Nr b) +
  ((Nr b : ℚ) * (M_targets_multi b m : ℚ) / (2 : ℚ)^256) +
  ((Nr b : ℚ) * 16842752 / (2 : ℚ)^256)

/-- Term 5 (FixE): `MultiTable.provider` / `MultiRpl.provider` swap term with
`P = 10464 * m` (matching the literal FixE RHS `b.calls * ((Nr + b.calls * P) * epsRead + delta0)`). -/
def term5SwapMulti (b : HonestCall.Budget) (m : Nat) : ℚ :=
  (b.calls : ℚ) * (((Nr b + b.calls * P_labels_multi m : Nat) : ℚ) * epsRead + delta0)

/-- Sum of all 6 explicit (non-witness-hardness) terms of FixE `B(b, m)`. -/
def B_explicit_multi (b : HonestCall.Budget) (m initLen : Nat) : ℚ :=
  term1Klevel b + term2RootMulti b m + term3B4 b + term4B3w b + term5SwapMulti b m + term6Eps0 b initLen

/-- Complete FixE delivered bound including symbolic witness-extractor advantage `epsWH`. -/
def B_delivered_multi (b : HonestCall.Budget) (m initLen : Nat) (epsWH : ℚ) : ℚ :=
  B_explicit_multi b m initLen + epsWH

/-- Complete FixE contract bound including both symbolic witness-hardness terms. -/
def B_contract_multi (b : HonestCall.Budget) (m initLen : Nat) (epsWH_ext epsWH_own : ℚ) : ℚ :=
  B_explicit_multi b m initLen + epsWH_ext + epsWH_own

theorem term2RootMulti_one (b : HonestCall.Budget) :
    term2RootMulti b 1 = term2Root b := by
  unfold term2RootMulti term2Root M_targets_multi M_targets P_labels_multi
  simp only [Nat.mul_one]

theorem term5SwapMulti_one (b : HonestCall.Budget) :
    term5SwapMulti b 1 = term5Swap b := by
  unfold term5SwapMulti term5Swap P_labels_multi
  simp only [Nat.mul_one]

theorem B_explicit_multi_one (b : HonestCall.Budget) (initLen : Nat) :
    B_explicit_multi b 1 initLen = B_explicit b initLen := by
  unfold B_explicit_multi B_explicit
  rw [term2RootMulti_one, term5SwapMulti_one]

theorem term2RootMulti_nonneg (b : HonestCall.Budget) (m : Nat) :
    0 ≤ term2RootMulti b m := by
  unfold term2RootMulti
  rw [kappa_eq]
  have hk := kernelC_1408_nonneg
  positivity

theorem term5SwapMulti_nonneg (b : HonestCall.Budget) (m : Nat) :
    0 ≤ term5SwapMulti b m := by
  unfold term5SwapMulti
  rw [epsRead_eq, delta0_eq]
  positivity

theorem B_explicit_multi_nonneg (b : HonestCall.Budget) (m initLen : Nat) :
    0 ≤ B_explicit_multi b m initLen :=
  add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (term1Klevel_nonneg b) (term2RootMulti_nonneg b m))
          (term3B4_nonneg b))
        (term4B3w_nonneg b))
      (term5SwapMulti_nonneg b m))
    (term6Eps0_nonneg b initLen)

end ManySpend.MultiRplBound
end
