import Read14

namespace V2.Prover14.Opening
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

def clearWords : ℕ → Bytes → Bool
  | 0,_ => true
  | n+1,x => decide (Payload.word x 0 < p) && clearWords n (x.drop 4)

theorem shift_word (x : Bytes) (k n : ℕ) :
    Payload.word (x.drop k) n = Payload.word x (k+n) := by
  simp only [Payload.word,List.getElem?_drop,Nat.add_assoc]

theorem valid_words (n : ℕ) (x : Bytes) (h : clearWords n x = true) :
    ∀ j : Fin n, Payload.word x (4*j.val) < p := by
  induction n generalizing x with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    rw [clearWords,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j
    cases j using Fin.cases with
    | zero => exact h.1
    | succ i =>
      have e := ih _ h.2 i
      rw [shift_word] at e
      rw [Fin.val_succ,Nat.mul_succ,Nat.add_comm]
      exact e

#print axioms valid_words
end V2.Prover14.Opening
