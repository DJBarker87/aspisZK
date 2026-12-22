import AspisV2Client.Funs
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std
set_option autoImplicit false

def inc (a : Usize) := Usize.wrapping_add a 1#usize
theorem number (a b : Usize) (h : a.val < b.val) : (inc a).val = a.val+1 := by
  rw [inc,Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt]
  have := UScalar.hSize b
  omega

-- Adapted from ProjectedRefine.range_next_lt and range_next_ge on PIN-5.
theorem more (a b : Usize) (h : a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (some a, { start := inc a, «end» := b }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.clone.CloneUsize, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, core.iter.range.UScalarStep.forward_checked, h]
  have small : b.val ≤ UScalar.max .Usize := by scalar_tac
  rw [dite_eq_left (by omega), bind_ok]
  dsimp only
  congr 3
  apply UScalar.eq_of_val_eq
  rw [number a b h]
  rfl

theorem ended (a : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := a } =
      Result.ok (none, { start := a, «end» := a }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]

variable {S : Type}
abbrev Run (S : Type) := Usize → Usize → S → Result S
structure Iterates (run : Run S) (one : Usize → S → Result S) : Prop where
  empty : ∀ a s, run a a s = .ok s
  next : ∀ a b, a.val < b.val → ∀ s,
    run a b s = Std.bind (one a s) (run (inc a) b)

theorem split {run : Run S} {one} (iter : Iterates run one)
    (a m b : Usize) (left : a.val ≤ m.val) (right : m.val ≤ b.val) (s : S) :
    run a b s = Std.bind (run a m s) (run m b) := by
  suffices ∀ n : Nat, ∀ x : Usize, n+x.val = m.val → ∀ y,
      run x b y = Std.bind (run x m y) (run m b) from
    this (m.val-a.val) a (by omega) s
  intro n
  induction n with
  | zero =>
    intro x h y
    have eq := UScalar.val_eq_imp x m (by omega)
    rw [eq,iter.empty,bind_ok]
  | succ n ih =>
    intro x h y
    have lt : x.val < m.val := by omega
    rw [iter.next x b (by omega),iter.next x m lt,Std.bind_assoc]
    have val := number x m lt
    exact congrArg (Std.bind (one x y)) (funext (ih _ (by omega : n+(inc x).val = m.val)))

#print axioms split
end V2.ClientProof.Interval
