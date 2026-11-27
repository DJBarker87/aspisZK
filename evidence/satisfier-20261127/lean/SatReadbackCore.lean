import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

namespace PTOP.Satisfier.Readback
set_option autoImplicit false

/-- A bounded list head reads an uninterpreted value, never field arithmetic. -/
theorem read_zero {A : Type} (x : A) (xs : List A) (d : A) :
    (x :: xs).getD 0 d = x := rfl

theorem read_succ {A : Type} (x : A) (xs : List A) (n : Nat) (d v : A)
    (h : xs.getD n d = v) : (x :: xs).getD (n+1) d = v := h

/-- Symbolic skip step: generated source decompositions contain at most 32
new list constructors and leave the remaining suffix opaque. -/
theorem skip_append {A : Type} (xs ys : List A) (n : Nat) (d : A) :
    (xs ++ ys).getD (xs.length+n) d = ys.getD n d := by
  induction xs with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih =>
    simpa only [List.cons_append, List.length_cons, Nat.succ_add] using
      read_succ x (xs ++ ys) (xs.length+n) d (ys.getD n d) ih

theorem skip_block {A : Type} (source segment rest : List A)
    (h : source = segment ++ rest) (hl : segment.length = 32) (n : Nat) (d : A) :
    source.getD (32+n) d = rest.getD n d := by
  rw [h, ← hl]
  exact skip_append segment rest n d

/-- Read only the bounded block: the potentially long suffix is never
inserted into each successor proof. -/
theorem read_append_left {A : Type} (xs ys : List A) (n : Nat) (d : A)
    (h : n < xs.length) : (xs ++ ys).getD n d = xs.getD n d := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact ih n (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h)

theorem read_block {A : Type} (source segment rest : List A)
    (h : source = segment ++ rest) (hl : segment.length = 32)
    (n : Nat) (hn : n < 32) (d : A) : source.getD n d = segment.getD n d := by
  rw [h]
  exact read_append_left segment rest n d (hl.symm ▸ hn)

/-- A binary arithmetic certificate records high-prefix balance. Each emitted
step checks only four bits and a signed carry of magnitude at most two. -/
def Balance (a b c d : Nat) (k : Int) : Prop :=
  (a : Int) + (b : Int) - (c : Int) - (d : Int) = k

theorem balance_zero : Balance 0 0 0 0 0 := rfl

theorem balance_step (a b c d x y u v : Nat) (k next : Int)
    (h : Balance a b c d k)
    (small : 2*k + (x : Int) + (y : Int) - (u : Int) - (v : Int) = next) :
    Balance (2*a+x) (2*b+y) (2*c+u) (2*d+v) next := by
  unfold Balance at h ⊢
  omega

theorem balance_correct (a b c d : Nat) (h : Balance a b c d 0) :
    a+b = c+d := by
  unfold Balance at h
  omega

#print axioms skip_block
#print axioms balance_step
#print axioms balance_correct
end PTOP.Satisfier.Readback
