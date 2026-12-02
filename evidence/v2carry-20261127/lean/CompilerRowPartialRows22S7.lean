import CompilerRowValueForest22
import PartialWriterValueS7Core
import CompilerRowMergedBank23

/-! Bank-level facts about the 30 partial-bit cells of the postwriter stable bank: each cell holds a
bit (the writer's own mask), and the bits reconstruct the partial cell when it is below 2^30.
Mirrors `ValueRangeRows22` of the three older range blocks. -/
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R15.ExactTowerBase
open PVQM31
open PartialWriterValueS7Core PartialWriterCellsS7Core PartialWriterFrameS7Core
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The bank word of bit `b` of the partial block. -/
def partialBitWord (c : I1.Compilation) (b : Nat) : aspis_core.field.M31 :=
  bankWord9 c (cellOf b).2 (cellOf b).1

def PartialRows22 (c : I1.Compilation) : Prop :=
  (∀ b, b < 30 → absM31 (partialBitWord c b) * absM31 (partialBitWord c b) - absM31 (partialBitWord c b) = 0) ∧
  absM31 (bankWord9 c 2 1014) - ∑ b ∈ Finset.range 30, absM31 (partialBitWord c b) * 2 ^ b = 0

theorem bankWord9_stable (c : I1.Compilation) (col row : Nat) (hr : 864 ≤ row) (hr2 : row < 1024) :
    bankWord9 c col row = (c.trace.stable.c1[col]!).val[row]! := by
  have hk : intendedLate row = false := by unfold intendedLate; simp; omega
  unfold bankWord9 registryBankKind
  rw [hk]
  simp only [Bool.false_eq_true,↓reduceIte,bankByKind]

theorem partial_rows22 (platform : I1.PlatformWord64) (c : I1.Compilation) (hs : CompilationStorage c)
    (hlt : (bankWord9 c 2 1014).val < 1073741824) : PartialRows22 c := by
  obtain ⟨w,p,sb0,mb0,base,raw,hbase,hws,hwm⟩ := hs
  have hb1008 : base = 1008#usize := partial_base_valueS7 platform base hbase
  subst hb1008
  have hv := write_partial_bits_value1008 platform sb0 c.trace.stable.c1 hws
  have hpart : bankWord9 c 2 1014 = (sb0[2]!).val[1014]! := by
    rw [bankWord9_stable c 2 1014 (by omega) (by omega)]
    exact protected_read platform sb0 _ hws 2 1014 (by unfold Protected; omega)
  have cell : ∀ b, b < 30 → (partialBitWord c b).val = (((bankWord9 c 2 1014).val) >>> b) % 2 := by
    intro b hb
    have hcell : 864 ≤ (cellOf b).1 ∧ (cellOf b).1 < 1024 := by
      unfold cellOf; split_ifs <;> omega
    have := hv b hb
    unfold CellHolds at this
    unfold partialBitWord
    rw [bankWord9_stable c _ _ hcell.1 hcell.2, hpart]
    exact this
  constructor
  · intro b hb
    have h := cell b hb
    have h2 : (partialBitWord c b).val = 0 ∨ (partialBitWord c b).val = 1 := by
      rw [h]; omega
    unfold absM31
    rcases h2 with h2 | h2 <;> simp [h2]
  · have hsum := bits_sum_exact (bankWord9 c 2 1014).val hlt
    unfold absM31
    have : ((bankWord9 c 2 1014).val : M31Exact) =
        ∑ b ∈ Finset.range 30, ((partialBitWord c b).val : M31Exact) * 2 ^ b := by
      conv_lhs => rw [← hsum]
      push_cast
      apply Finset.sum_congr rfl
      intro b hb
      rw [cell b (Finset.mem_range.mp hb)]
      push_cast
      ring
    rw [this]; ring

#print axioms partial_rows22
end I2
end
