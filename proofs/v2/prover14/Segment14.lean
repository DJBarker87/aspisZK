import Compression13
import Recording9

namespace V2.Prover14
open V2.Prover8 V2.Prover9 V2.Prover13 V2.ProverRefine2 V2.Sound.RO.Exchange

theorem one {msg b : Bytes} {t : State} (p : Sha256.padMessage msg = b)
    (lb : b.length = 64) (x : compress initial b = t) :
    Sha256.hashBytes msg = output t := by
  apply finish (n := 1) p
  · rw [lb]
  rw [← List.append_nil b]
  exact block_step lb x (n := 0) rfl

/-- The counters start at lo, whereas each piece of the table starts at index zero. -/
def Segment (key : ℕ → Bytes) (lo hi : ℕ) (xs : List ℕ) : Prop :=
  lo + xs.length = hi ∧ ∀ j, lo ≤ j → j < hi → sha256Real (key j) = reply xs (j - lo)

theorem empty (key : ℕ → Bytes) (lo : ℕ) : Segment key lo lo [] :=
  ⟨rfl, fun _ h g => False.elim (Nat.not_lt_of_ge h g)⟩

theorem prepend {key : ℕ → Bytes} {lo hi d : ℕ} {xs : List ℕ}
    (h : Sha256.hashBytes (key lo) = unpack d) (tail : Segment key (lo + 1) hi xs) :
    Segment key lo hi (d :: xs) := by
  obtain ⟨len,eq⟩ := tail
  refine ⟨by rw [List.length_cons]; omega, ?_⟩
  intro j a b
  rcases eq_or_lt_of_le a with e|lt
  · subst j
    rw [Nat.sub_self]
    exact congrArg blockOfBytes h
  rw [show j - lo = (j - (lo + 1)) + 1 by omega]
  exact eq j lt b

theorem merge {key : ℕ → Bytes} {lo mid hi : ℕ} {xs ys : List ℕ}
    (l : Segment key lo mid xs) (r : Segment key mid hi ys) :
    Segment key lo hi (xs ++ ys) := by
  obtain ⟨lx,hx⟩ := l
  obtain ⟨ly,hy⟩ := r
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  intro j a b
  rcases lt_or_ge j mid with u|u
  · rw [hx j a u]
    unfold reply
    rw [List.getElem?_append_left (by omega : j - lo < xs.length)]
  rw [hy j u b]
  unfold reply
  rw [List.getElem?_append_right (by omega : xs.length ≤ j - lo),
      show j - lo - xs.length = j - mid by omega]

#print axioms one
#print axioms prepend
#print axioms merge
end V2.Prover14
