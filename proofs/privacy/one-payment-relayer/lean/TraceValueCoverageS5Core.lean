import R0P.Value

/-! Small congruence core for the emitted partial-range read shape.
The three opening intervals are the three partial_bit_cell branches. -/
noncomputable section
namespace PTOP.TraceValueCoverageS5Core
variable {F : Type} [Field F]

theorem feeBit_congr (U V : R0P.Openings F)
    (hz : ∀ l : Fin 16, l.val < 13 → U.z l = V.z l)
    (hs : ∀ l : Fin 16, 2 ≤ l.val → U.succ l = V.succ l)
    (hx : ∀ l : Fin 16, 10 ≤ l.val → U.xor12 l = V.xor12 l)
    (b : Nat) (hb : b < 30) : R0P.feeBit U b = R0P.feeBit V b := by
  unfold R0P.feeBit
  split_ifs
  all_goals first
    | rfl
    | (apply hz; change 3 + b < 13; omega)
    | (apply hs; change 2 ≤ b - 8; omega)
    | (apply hx; change 10 ≤ b - 14; omega)

theorem feePartialRange_congr (U V : R0P.Openings F)
    (hz : ∀ l : Fin 16, l.val < 13 → U.z l = V.z l)
    (hs : ∀ l : Fin 16, 2 ≤ l.val → U.succ l = V.succ l)
    (hx : ∀ l : Fin 16, 10 ≤ l.val → U.xor12 l = V.xor12 l) :
    R0P.feePartialRange U = R0P.feePartialRange V := by
  unfold R0P.feePartialRange
  apply congrArg List.ofFn
  funext j
  split_ifs with hj
  · rw [feeBit_congr U V hz hs hx j.val hj]
  · rw [hz 2 (by decide)]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    rw [feeBit_congr U V hz hs hx b (Finset.mem_range.mp hb)]

#print axioms feeBit_congr
#print axioms feePartialRange_congr
end PTOP.TraceValueCoverageS5Core
