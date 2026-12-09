import AspisHonestHelperSumW2
import AspisCompleteV2ArithHelper
import AspisHonestCopyHelperT
import AspisHonestWalletHonest

/-! W2, part 2: the three named helper properties of `AspisCompleteV2ArithHelper.inactive_H1_zero`
(`hpad`, `hbase`, `hzero`) and the two sums `A_H1`, `A_H1inactive` of
`AspisCompleteV2ArithTerminal.originalTotal_zero`, for the column-26 the Rust prover writes
(`withHelper` with a `ProverPad` padding, see AspisHonestHelperSumW2), at the run's own lam and chi,
on the W1 traces of every wallet-honest withdrawal (`traceOf`) and private transfer (`traceOfT`).

Exact forms (ArithHelper at 5e7ef974a69, compiled unmodified in this lane's environment):
* `hpad : ∀ r, t 26 r = base r + PTOP.LateRows.balanced inactiveB C (rowBits r)`
* `hbase : ∀ r ∈ copyInactiveRows, base r = 0`
* `hzero : ¬ CopyActiveRow (rowOf zeroRow)`
with `base = helperBase` (the Rust builder's value on active rows, 0 elsewhere) and
`C = padColumn pad` (the padding read through the Boolean row address). LateRows' dependent
Boolean row `zeroRow` is source row 0 (`rowOf_zeroRow`), which is the Rust `first_inactive_row`.

Premises of the instantiated theorems: the wallet-honest instance (W1), `ProverPad pad` (the
padding is one the sampler can produce; `samplePad_prover` shows every sample is one) and
`OffPole` (the native pole refusal, used only by the copy family, not by the sums). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestHelperW2
open R0P R0P.Sumcheck AspisR1 AspisRefine.HonestCopyHelper AspisRefine.CompleteV2.Arith
attribute [local instance] Classical.propDecidable

section Generic
variable {K : Type} [Field K]

/-- Column 26 before padding: the Rust builder's value on active rows, 0 on inactive rows. -/
def helperBase (pub : Public K) (lam chi : K) (A : Trace K) (r : Fin 1024) : K :=
  if CopyActiveRow r then rowHelper pub lam chi A r else 0

/-- The padding read through the Boolean row address. -/
def padColumn (pad : Fin 1024 → K) : PTOP.EarlyRows.Column K 10 := fun bits => pad (rowOf bits)

theorem rowOf_rowBits (r : Fin 1024) : rowOf (rowBits r) = r := by
  obtain ⟨b, rfl⟩ := rowOf_surjective r
  rw [rowBits_rowOf]

theorem rowBits_zero : rowBits (0 : Fin 1024) = zeroRow := by
  funext i
  simp only [rowBits, Fin.val_zero, Nat.zero_testBit]

theorem rowOf_zeroRow : rowOf zeroRow = 0 := by
  rw [← rowBits_zero, rowOf_rowBits]

theorem rowBits_ne_zeroRow {r : Fin 1024} (hr : r ≠ 0) : rowBits r ≠ zeroRow := by
  intro h
  apply hr
  rw [← rowOf_rowBits r, h, rowOf_zeroRow]

/-- `hzero`. -/
theorem hzero : ¬ CopyActiveRow (rowOf zeroRow) := by
  rw [rowOf_zeroRow]
  exact row0_inactive

/-- `hbase`. -/
theorem hbase (pub : Public K) (lam chi : K) (A : Trace K) :
    ∀ r ∈ copyInactiveRows, helperBase pub lam chi A r = 0 := by
  intro r hr
  simp only [helperBase, if_neg (Finset.mem_filter.mp hr).2]

theorem balanced_zeroRow (C : PTOP.EarlyRows.Column K 10) :
    PTOP.LateRows.balanced inactiveB C zeroRow = -(∑ j ∈ inactiveB, C j) := by
  simp only [PTOP.LateRows.balanced, LinearMap.coe_mk, AddHom.coe_mk]
  exact if_pos trivial

theorem balanced_ne (C : PTOP.EarlyRows.Column K 10) (bits : Fin 10 → Bool)
    (h : bits ≠ zeroRow) : PTOP.LateRows.balanced inactiveB C bits = C bits := by
  simp only [PTOP.LateRows.balanced, LinearMap.coe_mk, AddHom.coe_mk]
  exact if_neg h

/-- The Boolean inactive set of LateRows is source rows `copyInactiveRows` without row 0. -/
theorem sum_inactiveB (f : Fin 1024 → K) :
    ∑ j ∈ inactiveB, f (rowOf j) = ∑ r ∈ copyInactiveRows.erase 0, f r := by
  apply Finset.sum_bij' (fun b _ => rowOf b) (fun r _ => rowBits r)
  · intro b hb
    simp only [inactiveB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩⟩
    intro h
    apply hb.2
    apply rowOf_injective
    rw [h, rowOf_zeroRow]
  · intro r hr
    obtain ⟨hna, hr0⟩ := mem_erase_inactive hr
    simp only [inactiveB, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [rowOf_rowBits]; exact hna, rowBits_ne_zeroRow hr0⟩
  · intro b _
    exact rowBits_rowOf b
  · intro r _
    exact rowOf_rowBits r
  · intro b _
    rfl

/-- `hpad`, for every prover padding. -/
theorem hpad (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) :
    ∀ r, withHelper pub lam chi pad A 26 r =
      helperBase pub lam chi A r + PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r) := by
  intro r
  by_cases h0 : r = 0
  · subst h0
    rw [rowBits_zero, balanced_zeroRow, col26_inactive pub lam chi pad A 0 row0_inactive]
    simp only [helperBase, if_neg row0_inactive, zero_add, padColumn]
    rw [sum_inactiveB pad]
    exact hp.2
  · rw [balanced_ne _ _ (rowBits_ne_zeroRow h0)]
    simp only [padColumn, rowOf_rowBits, helperBase]
    by_cases ha : CopyActiveRow r
    · rw [col26_active pub lam chi pad A r ha, if_pos ha, hp.1 r ha, add_zero]
    · rw [col26_inactive pub lam chi pad A r ha, if_neg ha, zero_add]

/-- The facts W2 owes, for any trace with `CopyLinkBalance` and any prover padding: the three
ArithHelper properties and the two ArithTerminal sums (the inactive one also re-derived through
ArithHelper's own `inactive_H1_zero` from `hpad`, `hbase`, `hzero`). -/
theorem helper_facts (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) (hbal : CopyLinkBalance pub A) :
    (∀ r, withHelper pub lam chi pad A 26 r =
      helperBase pub lam chi A r + PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase pub lam chi A r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => withHelper pub lam chi pad A 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      withHelper pub lam chi pad A 26 (rowOf b)) = 0 :=
  ⟨hpad pub lam chi pad A hp, hbase pub lam chi A, hzero, A_H1 pub lam chi pad A hp hbal,
    inactive_H1_zero (withHelper pub lam chi pad A) (helperBase pub lam chi A) (padColumn pad)
      (hpad pub lam chi pad A hp) (hbase pub lam chi A) hzero⟩

end Generic

/-! ### At the W1 traces -/

/-- Withdrawals: W1 (`production_balance_wallet`) with the W2 helper facts, at the run's lam, chi,
for every prover padding. -/
theorem helper_facts_withdrawal (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31) (hp : ProverPad pad)
    (hpole : OffPole lam chi (traceOf x w h.1 hv)) :
    let t := withHelper x lam chi pad (traceOf x w h.1 hv)
    (ProductionHolds x lam chi t ∧ CopyLinkBalance x t) ∧
    (∀ r, t 26 r = helperBase x lam chi (traceOf x w h.1 hv) r +
      PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase x lam chi (traceOf x w h.1 hv) r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      t 26 (rowOf b)) = 0 := by
  have hw := HonestWallet.production_balance_wallet x w h hv lam chi pad hpole
  have hbal : CopyLinkBalance x (traceOf x w h.1 hv) := (balance_withHelper _ _ _ _ _).mp hw.2
  exact ⟨hw, helper_facts x lam chi pad _ hp hbal⟩

/-- Private transfers: W1 (`production_balance_general_transfer`) with the W2 helper facts. -/
theorem helper_facts_transfer (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31) (hp : ProverPad pad)
    (hpole : OffPole lam chi (traceOfT x w h hv)) :
    let t := withHelper x lam chi pad (traceOfT x w h hv)
    (ProductionHolds x lam chi t ∧ CopyLinkBalance x t) ∧
    (∀ r, t 26 r = helperBase x lam chi (traceOfT x w h hv) r +
      PTOP.LateRows.balanced inactiveB (padColumn pad) (rowBits r)) ∧
    (∀ r ∈ copyInactiveRows, helperBase x lam chi (traceOfT x w h hv) r = 0) ∧
    ¬ CopyActiveRow (rowOf zeroRow) ∧
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 ∧
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      t 26 (rowOf b)) = 0 := by
  have hw := production_balance_general_transfer x w h hv lam chi pad hpole
  have hbal : CopyLinkBalance x (traceOfT x w h hv) := (balance_withHelper _ _ _ _ _).mp hw.2
  exact ⟨hw, helper_facts x lam chi pad _ hp hbal⟩

#print axioms rowOf_zeroRow
#print axioms hzero
#print axioms hbase
#print axioms sum_inactiveB
#print axioms balanced_zeroRow
#print axioms balanced_ne
#print axioms hpad
#print axioms helper_facts
#print axioms helper_facts_withdrawal
#print axioms helper_facts_transfer
end AspisRefine.HonestHelperW2
