import ValidJoin47b

namespace I3

/-- Pure bit-level bridge; the proof reduces only the remainder modulo two. -/
theorem parity_testBit47 (n k : Nat) :
    decide (n / 2 ^ k % 2 ≠ 0) = n.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hm : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hz : n / 2 ^ k % 2 = 0
  · simp [hz]
  · have ho : n / 2 ^ k % 2 = 1 := by omega
    simp [ho]

/-- R2 settled for all rows by the bit lemma, without row enumeration. -/
theorem rowBits42_physical47 (r : Fin 1024) :
    rowBits42 r = PTOP.TraceModelP.physicalRow r := by
  funext i
  exact parity_testBit47 r.val (9 - i.val)

#print axioms parity_testBit47
#print axioms rowBits42_physical47
end I3
