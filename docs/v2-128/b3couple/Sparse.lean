import Couple.Cells

noncomputable section
namespace V2Model.B3.Build
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (K : Payment.Digest)

theorem node_init (b i : ℕ) (hn : Payment.node b)
    (he : ¬((10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ false = false)) ∨ (b = 4 ∧ i = 22))) :
    wBlockInit K b i = Payment.suffixB3 b 0 i := by
  unfold Payment.node at hn
  by_cases h4 : b = 4
  · subst b
    change pairInit i = _
    simp [pairInit,Payment.suffixB3]
  by_cases h33 : b = 33
  · subst b
    change pairInit i = _
    simp [pairInit,Payment.suffixB3]
  have hmid : ¬(10 ≤ i ∧ i < 20) := by omega
  have init : ∃ s, wBlockInit K b = wNodeInit s := by
    unfold wBlockInit
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    split
    · exact ⟨_,rfl⟩
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    split
    · exact ⟨_,rfl⟩
    rw [ite_eq_left (by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨s,e⟩ := init
  rw [e]
  simp [wNodeInit,hmid,Payment.suffixB3,h4,h33]

theorem absorb (b j : ℕ) (hb : b < 57) (h : Payment.chunk (wStmt K) b ≤ j) :
    wBlockAbs K b j = Payment.domainWordB3 (wStmt K) b j := by
  have hf : (wStmt K).transfer = false := rfl
  by_cases hn : Payment.node b
  · unfold Payment.node at hn
    have hj : 10 ≤ j := by
      unfold Payment.chunk Payment.fixed Payment.node at h
      split_ifs at h <;> omega
    have abs : ∃ s, wBlockAbs K b = wDigestAbs s := by
      unfold wBlockAbs
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      split
      · exact ⟨_,rfl⟩
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      split
      · exact ⟨_,rfl⟩
      split
      · exact ⟨_,rfl⟩
      rw [ite_eq_left (by omega)]
      exact ⟨_,rfl⟩
    obtain ⟨s,e⟩ := abs
    rw [e]
    simp [wDigestAbs,show ¬j < 10 by omega,Payment.domainWordB3,hf,show b ≠ 29 by omega]
  unfold Payment.node at hn
  have cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 25 ∨ b = 26 ∨ b = 30 ∨ b = 31 ∨
      b = 3 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 32 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wSk K j = 0
    simp [wSk,show ¬j < 10 by omega]
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wAbs1 K j = 0
    simp [wAbs1,show ¬j < 10 by omega,show ¬j < 14 by omega]
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wAbs2 j = 0
    simp [wAbs2,show ¬j < 6 by omega,show j ≠ 6 by omega,show j ≠ 7 by omega]
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wAbs25 K j = 0
    simp [wAbs25,show ¬j < 10 by omega,show ¬j < 14 by omega]
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wAbs26 j = 0
    simp [wAbs26,show ¬j < 6 by omega]
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wAbs30 K j = 0
    simp [wAbs30,show ¬j < 10 by omega,show ¬j < 14 by omega]
  · simp [Payment.chunk,Payment.fixed,Payment.node,hf] at h
    change wAbs31 K j = 0
    simp [wAbs31,show ¬j < 6 by omega,show j ≠ 7 by omega]
  all_goals rfl

#print axioms node_init
#print axioms absorb
end V2Model.B3.Build
