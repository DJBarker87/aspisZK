import AspisNumeric
import AspisRRBlitzLevelBridge
import AspisRRRealCaseR
import RplB4Defs
import RplInstHiddenWFinalCore
import ManyPaymentBoundNamed
import SimConsBound

/-! Complete term-by-term bound `B(b)` of `ManySpend.RplFixD.rr_delivered_rpl_fixD`
as a function of the budget `b = (work, submissions, calls)` with `eps0Unrounded`
(`epsChk = 0`, `V = 1111`, `Pw = 0`, `Np = 0`, `I = 1111 * submissions`,
`S = 1252 * calls`, `P = 10464`, `K = 1408`, `P_actual = 120`), plus symbolic
witness-extractor term `epsWH` (and `epsWH_own` for the contract form). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RplBound

def mkBudget (w s c : Nat) : HonestCall.Budget where
  work := w
  submissions := s
  calls := c
  total := w + s + c
  total_eq := rfl

def contractCount (b : HonestCall.Budget) : Nat :=
  b.work + b.submissions + b.calls

def S_reads (b : HonestCall.Budget) : Nat := 1252 * b.calls
def I_reads (b : HonestCall.Budget) : Nat := 1111 * b.submissions
def NrJournal (b : HonestCall.Budget) : Nat := b.work + S_reads b + I_reads b
def Nr (b : HonestCall.Budget) : Nat := NrJournal b + b.submissions * 1111
def M_targets (b : HonestCall.Budget) : Nat := b.calls * 10464

def epsRead : ℚ := ManySpend.SimFresh.epsPProved
def delta0 : ℚ := ManySpend.SimFresh.epsPProved + ManySpend.SimCons.epsCProved

def bndVal (V Pw Np : Nat) (b : HonestCall.Budget) : Nat :=
  b.work + b.submissions * V + Np * Pw + b.calls * ManySpend.Capacity.providerReadCap

def footprintVal (V Pw Np : Nat) (b : HonestCall.Budget) : ℚ :=
  ((bndVal V Pw Np b + b.calls * 1437 + 1 : Nat) : ℚ)

/-- Unrounded transport bound `eps0Unrounded` (matching `ManySpend.RplEps0.eps0Unrounded`,
with `PTOP.CallLawPivot.K = 8`). -/
def eps0Unrounded (n V Pw Np initLen : Nat) (epsChk : ℚ) (b : HonestCall.Budget) : ℚ :=
  ManySpend.Arithmetic.manyPaymentBound b.calls n 8 initLen
    (bndVal V Pw Np b) (bndVal V Pw Np b)
    epsChk ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
    (footprintVal V Pw Np b)

/-- Term 1: `Klevel` soundness-extractor / blitz level bound. -/
def term1Klevel (b : HonestCall.Budget) : ℚ :=
  AspisRR.BlitzLevelBridge.Klevel b.work b.calls (NrJournal b) b.submissions

/-- Term 2: Root / inventory (`K = 1408`) / collision / target-set (`P = 10464`) term. -/
def term2Root (b : HonestCall.Budget) : ℚ :=
  ((b.calls * 3 : Nat) : ℚ) * ((Nr b : ℚ) * AspisRR.RealCaseR.kernelC 1408) +
  AspisR1.BinCombinedMerkleCollision.kappa (Nr b) +
  ((Nr b : ℚ) * (M_targets b : ℚ) / (2 : ℚ)^256) +
  ((Nr b : ℚ) * 16842752 / (2 : ℚ)^256)

/-- Term 3: Adaptive `B4Prime` (`P_actual = 120`). -/
def term3B4 (b : HonestCall.Budget) : ℚ :=
  ManySpend.Rpl.B4.B4Prime b.calls (NrJournal b) 120

/-- Term 4: `B3w` withheld-only hidden reads. -/
def term4B3w (b : HonestCall.Budget) : ℚ :=
  ManySpend.RplHiddenW.B3w b (S_reads b) (I_reads b)

/-- Term 5: `RP_pub` / `RPL_inst` swap term (excluding `eps0`). -/
def term5Swap (b : HonestCall.Budget) : ℚ :=
  (b.calls : ℚ) * (((Nr b + b.calls * 10464 : Nat) : ℚ) * epsRead + delta0)

/-- Term 6: Unrounded transport `eps0Unrounded` at `n = b.calls`, `V = 1111`, `Pw = 0`,
`Np = 0`, `epsChk = 0`. -/
def term6Eps0 (b : HonestCall.Budget) (initLen : Nat) : ℚ :=
  eps0Unrounded b.calls 1111 0 0 initLen 0 b

/-- Sum of all 6 explicit (non-witness-hardness) terms of `B(b)`. -/
def B_explicit (b : HonestCall.Budget) (initLen : Nat) : ℚ :=
  term1Klevel b + term2Root b + term3B4 b + term4B3w b + term5Swap b + term6Eps0 b initLen

/-- Complete delivered redirect-resistance bound including symbolic witness-extractor advantage `epsWH`. -/
def B_delivered (b : HonestCall.Budget) (initLen : Nat) (epsWH : ℚ) : ℚ :=
  B_explicit b initLen + epsWH

/-- Complete contract redirect-resistance bound including both symbolic witness-hardness terms. -/
def B_contract (b : HonestCall.Budget) (initLen : Nat) (epsWH_ext epsWH_own : ℚ) : ℚ :=
  B_explicit b initLen + epsWH_ext + epsWH_own

theorem kappa_eq (n : Nat) :
    AspisR1.BinCombinedMerkleCollision.kappa n = 6 * (n : ℚ)^2 / (256^32 : ℚ) := rfl

theorem epsRead_eq : epsRead = 1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256 := by
  unfold epsRead
  exact ManySpend.SimFresh.epsPProved_eq

theorem delta0_eq : delta0 = 1 / (2 : ℚ)^186 + 28783104 / (2 : ℚ)^256 := by
  unfold delta0
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq]
  ring

theorem kernelC_1408_eq :
    AspisRR.RealCaseR.kernelC 1408 =
      ((Nat.descFactorial 1408 22 : Nat) : ℚ) / ((Nat.descFactorial 262144 22 : Nat) : ℚ) := by
  unfold AspisRR.RealCaseR.kernelC
  have h1 : ((Nat.descFactorial 1408 22 : Nat) : ℚ) =
      ((Nat.factorial 22 : Nat) : ℚ) * ((Nat.choose 1408 22 : Nat) : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose 1408 22
  have h2 : ((Nat.descFactorial 262144 22 : Nat) : ℚ) =
      ((Nat.factorial 22 : Nat) : ℚ) * ((Nat.choose 262144 22 : Nat) : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose 262144 22
  have hne : ((Nat.factorial 22 : Nat) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero 22
  rw [h1, h2, mul_div_mul_left _ _ hne]

theorem kernelC_1408_nonneg : 0 ≤ AspisRR.RealCaseR.kernelC 1408 := by
  rw [kernelC_1408_eq]
  positivity

theorem kernelC_1408_le_tight :
    AspisRR.RealCaseR.kernelC 1408 ≤ (9775657 : ℚ) / 10^57 := by
  rw [kernelC_1408_eq]
  norm_num [Nat.descFactorial]

theorem kernelC_1408_le_pow :
    AspisRR.RealCaseR.kernelC 1408 ≤ 1 / (2 : ℚ)^166 :=
  le_trans kernelC_1408_le_tight (by norm_num)

theorem term1Klevel_nonneg (b : HonestCall.Budget) : 0 ≤ term1Klevel b := by
  unfold term1Klevel AspisRR.BlitzLevelBridge.Klevel
  rw [kappa_eq]
  have hcap : (0 : ℚ) ≤ AspisPerStep.RowStarts.capMax :=
    le_trans (by norm_num) AspisNumeric.capMax_ge
  have hver : (0 : ℚ) ≤ AspisRowStarts40.verifierCharge40 :=
    le_trans (by norm_num) AspisNumeric.verifierCharge40_ge
  positivity

theorem term2Root_nonneg (b : HonestCall.Budget) : 0 ≤ term2Root b := by
  unfold term2Root
  rw [kappa_eq]
  have hk := kernelC_1408_nonneg
  positivity

theorem term3B4_nonneg (b : HonestCall.Budget) : 0 ≤ term3B4 b := by
  unfold term3B4
  rw [ManySpend.Rpl.B4.B4Prime_eq]
  positivity

theorem term4B3w_nonneg (b : HonestCall.Budget) : 0 ≤ term4B3w b := by
  unfold term4B3w ManySpend.RplHiddenW.B3w
  positivity

theorem term5Swap_nonneg (b : HonestCall.Budget) : 0 ≤ term5Swap b := by
  unfold term5Swap
  rw [epsRead_eq, delta0_eq]
  positivity

theorem term6Eps0_nonneg (b : HonestCall.Budget) (initLen : Nat) : 0 ≤ term6Eps0 b initLen := by
  unfold term6Eps0 eps0Unrounded ManySpend.Arithmetic.manyPaymentBound
    ManySpend.Arithmetic.localTotal ManySpend.Arithmetic.keyTerm ManySpend.Arithmetic.progTerm
    footprintVal bndVal
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq,
      ManySpend.Capacity.providerReadCap_eq]
  positivity

theorem B_explicit_nonneg (b : HonestCall.Budget) (initLen : Nat) : 0 ≤ B_explicit b initLen :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (term1Klevel_nonneg b) (term2Root_nonneg b)) (term3B4_nonneg b))
    (term4B3w_nonneg b)) (term5Swap_nonneg b)) (term6Eps0_nonneg b initLen)

end ManySpend.RplBound
end
