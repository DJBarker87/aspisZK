import Inverse
import Sound.Quintic

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

def five {α : Type} (a b c d e : α) : Array α 5#usize :=
  Array.make 5#usize [a,b,c,d,e]

def limb {α : Type} [Inhabited α] (x : Array α 5#usize) (i : ℕ) : α :=
  x.val[i]?.getD default

theorem expand_five {α : Type} [Inhabited α] (x : Array α 5#usize) :
    five (limb x 0) (limb x 1) (limb x 2) (limb x 3) (limb x 4) = x := by
  apply Aeneas.Std.Array.ext
  have h : x.val.length = 5 := x.property
  simp only [five, Array.make_val, limb]
  generalize x.val = l at h ⊢
  match l with
  | [a,b,c,d,e] => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ =>
    simp at h

theorem idx0 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 0#usize = Result.ok (limb x 0) := by
  rw [← expand_five x]
  rfl

theorem idx1 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 1#usize = Result.ok (limb x 1) := by
  rw [← expand_five x]
  rfl

theorem idx2 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 2#usize = Result.ok (limb x 2) := by
  rw [← expand_five x]
  rfl

theorem idx3 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 3#usize = Result.ok (limb x 3) := by
  rw [← expand_five x]
  rfl

theorem idx4 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 4#usize = Result.ok (limb x 4) := by
  rw [← expand_five x]
  rfl

def CanonF (x : Quintic) : Prop :=
  CanonM31 (limb x 0) ∧
  CanonM31 (limb x 1) ∧
  CanonM31 (limb x 2) ∧
  CanonM31 (limb x 3) ∧
  CanonM31 (limb x 4)

def eval5 (a b c d e : M) : F :=
  let t := AdjoinRoot.root V2.Sound.quintic
  let j := algebraMap M F
  j a + j b*t + j c*t^2 + j d*t^3 + j e*t^4

def absF (x : Quintic) : F :=
  eval5 (absM31 (limb x 0))
    (absM31 (limb x 1))
    (absM31 (limb x 2))
    (absM31 (limb x 3))
    (absM31 (limb x 4))

def CanonG (x : Decic) := CanonF x.lo ∧ CanonF x.hi
def absG (x : Decic) : G :=
  algebraMap F G (absF x.lo) + AdjoinRoot.root (quadratic F) * algebraMap F G (absF x.hi)

theorem eval5_add (a b c d e f g h i j : M) :
    eval5 (a+f) (b+g) (c+h) (d+i) (e+j) = eval5 a b c d e + eval5 f g h i j := by
  simp only [eval5, map_add]
  ring

theorem eval5_sub (a b c d e f g h i j : M) :
    eval5 (a-f) (b-g) (c-h) (d-i) (e-j) = eval5 a b c d e - eval5 f g h i j := by
  simp only [eval5, map_sub]
  ring

def plus (a b : U32) :=
  let s := U32.wrapping_add a b
  if s ≥ P_U32 then U32.wrapping_sub s P_U32 else s

def minus (a b : U32) :=
  if a ≥ b then U32.wrapping_sub a b else U32.wrapping_add a (U32.wrapping_sub P_U32 b)

theorem plus_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (plus a b) ∧ absM31 (plus a b) = absM31 a + absM31 b := by
  have ep : P_U32 = aspis_core.field.P := by unfold P_U32 aspis_core.field.P; rfl
  simp only [plus, ep]
  have h := m31_add_no_wrap a b ha hb
  have c := m31_cond_sub (U32.wrapping_add a b) (by unfold CanonM31 at ha hb; omega)
  exact ⟨c.1, c.2.trans (by rw [h, Nat.cast_add]; rfl)⟩

theorem minus_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (minus a b) ∧ absM31 (minus a b) = absM31 a - absM31 b := by
  unfold CanonM31 at *
  unfold minus absM31
  have hp : P_U32.val = p := by rw [P_U32]; rfl
  split
  · rename_i h
    rw [u32_sub_no_wrap _ _ h, Nat.cast_sub (show b.val ≤ a.val from h)]
    exact ⟨by omega,rfl⟩
  · rename_i h
    have hl : a.val < b.val := lt_of_not_ge h
    have he := u32_sub_no_wrap P_U32 b (by omega)
    rw [hp] at he
    rw [u32_add_no_wrap _ _ (by have : p = 2147483647 := rfl; omega), he,
      Nat.cast_add, Nat.cast_sub hb.le, ZMod.natCast_self, zero_sub, sub_eq_add_neg]
    exact ⟨by omega,rfl⟩

#print axioms expand_five
#print axioms idx0
#print axioms idx1
#print axioms idx2
#print axioms idx3
#print axioms idx4
#print axioms eval5_add
#print axioms eval5_sub
#print axioms plus_ok
#print axioms minus_ok
end
end V2.Refine
