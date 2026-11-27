import Mathlib.Data.List.Basic
import Mathlib.Algebra.Field.Defs

namespace PTOP.Satisfier.CopyCertificate
set_option autoImplicit false

/-- Each native registry link is retained even when its public weight is zero. -/
structure Entry where
  active : Bool
  producer : List Nat
  consumer : List Nat

def entryCheck (e : Entry) : Bool := !e.active || decide (e.producer = e.consumer)

def check : List Entry → Bool
  | [] => true
  | e :: es => entryCheck e && check es

theorem entry_correct (e : Entry) (h : entryCheck e = true) :
    e.active = false ∨ e.producer = e.consumer := by
  cases ha : e.active <;> simp_all [entryCheck]

theorem check_correct (es : List Entry) (h : check es = true) :
    ∀ e ∈ es, e.active = false ∨ e.producer = e.consumer := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have hh : entryCheck a = true ∧ check es = true := by
      simpa only [check, Bool.and_eq_true] using h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact entry_correct e hh.1
    · exact ih hh.2 e he

theorem check_nil : check [] = true := rfl

theorem check_cons (e : Entry) (es : List Entry)
    (he : entryCheck e = true) (hs : check es = true) : check (e :: es) = true := by
  simp only [check, he, hs, Bool.and_self]

theorem check_append (xs ys : List Entry)
    (hx : check xs = true) (hy : check ys = true) : check (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    have hh : entryCheck x = true ∧ check xs = true := by
      simpa only [check, Bool.and_eq_true] using hx
    exact check_cons x (xs ++ ys) hh.1 (ih hh.2)

theorem entry_equal (xs : List Nat) : entryCheck ⟨true,xs,xs⟩ = true := by
  simp only [entryCheck, Bool.not_true, decide_true, Bool.false_or]

theorem entry_inactive (xs ys : List Nat) : entryCheck ⟨false,xs,ys⟩ = true := rfl

/-- Equality of limbs transports any source-defined compression, at every
challenge. No inverse, concrete field numeral, or pole test is evaluated. -/
theorem check_transport {K : Type} (compress : List Nat → K) (es : List Entry)
    (h : check es = true) :
    ∀ e ∈ es, e.active = false ∨ compress e.producer = compress e.consumer := by
  intro e he
  rcases check_correct es h e he with hz | ht
  · exact Or.inl hz
  · exact Or.inr (congrArg compress ht)

#print axioms check_correct
#print axioms check_transport
end PTOP.Satisfier.CopyCertificate
