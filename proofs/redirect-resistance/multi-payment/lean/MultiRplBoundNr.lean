import MultiRplBoundTerms
import RrFinalBound
import FootprintTDef

/-! FixE multi-row numeric bound with `Nr b = NrJournal b + 1111 * b.submissions` in
Term 3 (`B4Prime b.calls (Nr b) 120`), matching the assembly's prior-length bound,
plus exact match lemmas for Term 4 (`inst_hWithheld` from `MultiRplWithheld`) and
Term 6 (`tableEps0Unrounded` from `familyVisibleTransport_lawInd_unrounded_noOwn_of_superset`,
`MultiRplTrCarrier.lean:264`) at `V = 1111`, `Pw = 0`, `Np = 0`, `epsChk = 0`.
Kept in the bound lane (importing `FootprintTDef` rather than `MultiRplTrPrivacy`) so
the module compiles within `-M5000` (5G/6G); the Term 6 LHS is definitionally equal to
`ManySpend.MultiRplTr.tableEps0Unrounded b.calls 1111 0 0 initLen 0 b`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.MultiRplBound

open ManySpend.RplBound

/-- `Nr b` written with `1111 * b.submissions` (commutativity of `b.submissions * 1111`). -/
theorem Nr_eq_add_mul (b : HonestCall.Budget) :
    Nr b = NrJournal b + 1111 * b.submissions := by
  unfold Nr
  rw [Nat.mul_comm]

/-- Sum of all 6 explicit (non-witness-hardness) terms of FixE `B(b, m)` with
Term 3 = `B4Prime b.calls (Nr b) 120` (`Nr b = NrJournal b + b.submissions * 1111`). -/
def B_explicit_multi_nr (b : HonestCall.Budget) (m initLen : Nat) : ℚ :=
  term1Klevel b + term2RootMulti b m +
    ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 +
    term4B3w b + term5SwapMulti b m + term6Eps0 b initLen

/-- Complete FixE delivered bound (with `Nr b` in Term 3) including symbolic `epsWH`. -/
def B_delivered_multi_nr (b : HonestCall.Budget) (m initLen : Nat) (epsWH : ℚ) : ℚ :=
  B_explicit_multi_nr b m initLen + epsWH

/-- Complete FixE contract bound (with `Nr b` in Term 3) including both witness-hardness terms. -/
def B_contract_multi_nr (b : HonestCall.Budget) (m initLen : Nat) (epsWH_ext epsWH_own : ℚ) : ℚ :=
  B_explicit_multi_nr b m initLen + epsWH_ext + epsWH_own

theorem B_explicit_multi_nr_nonneg (b : HonestCall.Budget) (m initLen : Nat) :
    0 ≤ B_explicit_multi_nr b m initLen := by
  unfold B_explicit_multi_nr
  have h3 : 0 ≤ ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 := by
    rw [ManySpend.Rpl.B4.B4Prime_eq]
    positivity
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (term1Klevel_nonneg b) (term2RootMulti_nonneg b m))
          h3)
        (term4B3w_nonneg b))
      (term5SwapMulti_nonneg b m))
    (term6Eps0_nonneg b initLen)

/-- Uniform 101-bit security bound for FixE `B_explicit_multi_nr b m initLen` on
`1 ≤ w + s + c`, `w ≤ 2^100`, `s ≤ 2^100`, `c ≤ 2^20`, `m ≤ 2^20`, `initLen ≤ 2^32`. -/
theorem uniform_101bit_multi_nr (b : HonestCall.Budget) (m initLen : Nat)
    (hpos : 1 ≤ contractCount b)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20) (hinit : initLen ≤ 2^32) :
    B_explicit_multi_nr b m initLen ≤ (contractCount b : ℚ) / (2 : ℚ)^101 := by
  have hc29 : b.calls ≤ 2^29 := le_trans hc (by norm_num)
  have hc32 : b.calls ≤ 2^32 := le_trans hc (by norm_num)
  have h1 := term1_linear_bound b hpos hw hs hc32
  have h2 := term2Multi_linear_bound b m hw hs hc hm
  have h3 := ManySpend.RrFinal.term3_nr_linear_bound b hc32
  have h4 := term4_linear_bound b hc32
  have h5 := term5Multi_linear_bound b m hc hm
  have h6 := term6_linear_bound_29 b initLen hc29 hinit
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcnt : (contractCount b : ℚ) = (b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ) := by
    unfold contractCount; push_cast; ring
  rw [hcnt]
  unfold B_explicit_multi_nr
  have hsum : (term1Klevel b + term2RootMulti b m + ManySpend.Rpl.B4.B4Prime b.calls (Nr b) 120 +
      term4B3w b + term5SwapMulti b m + term6Eps0 b initLen) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 2 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
    linarith
  linarith

/-- Uniform 100-bit security bound for FixE `B_explicit_multi_nr b m initLen`. -/
theorem uniform_100bit_multi_nr (b : HonestCall.Budget) (m initLen : Nat)
    (hpos : 1 ≤ contractCount b)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20) (hinit : initLen ≤ 2^32) :
    B_explicit_multi_nr b m initLen ≤ (contractCount b : ℚ) / (2 : ℚ)^100 := by
  have h := uniform_101bit_multi_nr b m initLen hpos hw hs hc hm hinit
  have hc0 : (0 : ℚ) ≤ (contractCount b : ℚ) := Nat.cast_nonneg _
  linarith

/-- Term 4 (`inst_hWithheld` from `MultiRplWithheld`): exact equality with `term4B3w b`
at `S_reads = 1252 * b.calls`, `I_reads = 1111 * b.submissions` (`V = 1111`, `Pw = Np = 0`, `epsChk = 0`). -/
theorem term4_withheld_eq (b : HonestCall.Budget) :
    ManySpend.RplHiddenW.B3w b (1252 * b.calls) (1111 * b.submissions) = term4B3w b := rfl

/-- Term 4 (`inst_hWithheld` from `MultiRplWithheld`): upper bound by `term4B3w b`
for any `S_r ≤ 1252 * b.calls`, `I_r ≤ 1111 * b.submissions` (covers `b.submissions * 1111` as well). -/
theorem term4_withheld_le (b : HonestCall.Budget) (S_r I_r : Nat)
    (hS : S_r ≤ 1252 * b.calls) (hI : I_r ≤ 1111 * b.submissions) :
    ManySpend.RplHiddenW.B3w b S_r I_r ≤ term4B3w b := by
  unfold term4B3w S_reads I_reads ManySpend.RplHiddenW.B3w
  have hnat : ((b.work + S_r + I_r + 120 * b.calls : Nat) : ℚ) ≤
      ((b.work + 1252 * b.calls + 1111 * b.submissions + 120 * b.calls : Nat) : ℚ) := by
    exact_mod_cast (show b.work + S_r + I_r + 120 * b.calls ≤
      b.work + 1252 * b.calls + 1111 * b.submissions + 120 * b.calls by omega)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hnat (show (0 : ℚ) ≤ 1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256 by positivity)]

/-- General equality between the expanded `tableEps0Unrounded` expression (returned by
`familyVisibleTransport_lawInd_unrounded_noOwn_of_superset`) and `ManySpend.RplBound.eps0Unrounded`. -/
theorem tableEps0Unrounded_eq_eps0Unrounded (n V Pw Np initLen : Nat) (epsChk : ℚ)
    (b : HonestCall.Budget) :
    ManySpend.Arithmetic.manyPaymentBound b.calls n PTOP.CallLawPivot.K initLen
      (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
      (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
      epsChk ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampaignBound.footprintT V Pw Np b) =
    eps0Unrounded n V Pw Np initLen epsChk b := by
  unfold eps0Unrounded bndVal footprintVal
  unfold ManySpend.CampaignBound.bnd ManySpend.CampaignBound.footprintT
  rfl

/-- Term 6 (`eps0` of `familyVisibleTransport_lawInd_unrounded_noOwn_of_superset`,
`MultiRplTrCarrier.lean:264`, definitionally `tableEps0Unrounded b.calls 1111 0 0 initLen 0 b`):
exact equality with `term6Eps0 b initLen` at `n = b.calls`, `V = 1111`, `Pw = 0`, `Np = 0`, `epsChk = 0`. -/
theorem term6_tableEps0_eq (b : HonestCall.Budget) (initLen : Nat) :
    ManySpend.Arithmetic.manyPaymentBound b.calls b.calls PTOP.CallLawPivot.K initLen
      (ManySpend.CampaignBound.bnd 1111 0 ManySpend.Capacity.providerReadCap b.work b.submissions b.calls 0)
      (ManySpend.CampaignBound.bnd 1111 0 ManySpend.Capacity.providerReadCap b.work b.submissions b.calls 0)
      0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampaignBound.footprintT 1111 0 0 b) =
    term6Eps0 b initLen :=
  tableEps0Unrounded_eq_eps0Unrounded b.calls 1111 0 0 initLen 0 b

/-- Term 6 (`eps0` of `familyVisibleTransport_lawInd_unrounded_noOwn_of_superset`):
`≤ term6Eps0 b initLen` at `n = b.calls`, `V = 1111`, `Pw = 0`, `Np = 0`, `epsChk = 0`. -/
theorem term6_tableEps0_le (b : HonestCall.Budget) (initLen : Nat) :
    ManySpend.Arithmetic.manyPaymentBound b.calls b.calls PTOP.CallLawPivot.K initLen
      (ManySpend.CampaignBound.bnd 1111 0 ManySpend.Capacity.providerReadCap b.work b.submissions b.calls 0)
      (ManySpend.CampaignBound.bnd 1111 0 ManySpend.Capacity.providerReadCap b.work b.submissions b.calls 0)
      0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampaignBound.footprintT 1111 0 0 b) ≤
    term6Eps0 b initLen :=
  le_of_eq (term6_tableEps0_eq b initLen)

end ManySpend.MultiRplBound
end

#print axioms ManySpend.MultiRplBound.Nr_eq_add_mul
#print axioms ManySpend.MultiRplBound.B_explicit_multi_nr_nonneg
#print axioms ManySpend.MultiRplBound.uniform_101bit_multi_nr
#print axioms ManySpend.MultiRplBound.uniform_100bit_multi_nr
#print axioms ManySpend.MultiRplBound.term4_withheld_eq
#print axioms ManySpend.MultiRplBound.term4_withheld_le
#print axioms ManySpend.MultiRplBound.tableEps0Unrounded_eq_eps0Unrounded
#print axioms ManySpend.MultiRplBound.term6_tableEps0_eq
#print axioms ManySpend.MultiRplBound.term6_tableEps0_le
