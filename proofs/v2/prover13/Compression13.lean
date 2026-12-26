import Blocks8

namespace V2.Prover13
open V2.Prover8 V2.ProverRefine2 V2.Sound.RO.Exchange

/-- A single kernel comparison covers exactly eight output words. -/
def checkBlock (s : State) (b : Bytes) (t : State) : Bool :=
  compress s b == t

theorem compression {s : State} {b : Bytes} {t : State}
    (checked : checkBlock s b t = true) : compress s b = t :=
  eq_of_beq checked

theorem two {msg a b : Bytes} {s t : State}
    (p : Sha256.padMessage msg = a ++ b)
    (la : a.length = 64) (lb : b.length = 64)
    (x : compress initial a = s) (y : compress s b = t) :
    Sha256.hashBytes msg = output t := by
  apply finish (n := 2) p
  · rw [List.length_append,la,lb]
  apply block_step la x
  rw [← List.append_nil b]
  exact block_step lb y (n := 0) rfl

#print axioms compression
#print axioms two
end V2.Prover13
