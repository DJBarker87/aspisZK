import AspisFirstBaseProduct

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseIndex (lane : Fin 26) (k j : Fin 4) : Nat := 16*lane.val+4*k.val+j.val

theorem first_base_index_bound (lane : Fin 26) (k j : Fin 4) : firstBaseIndex lane k j < 416 := by
  have hl := lane.isLt
  have hk := k.isLt
  have hj := j.isLt
  unfold firstBaseIndex
  omega

theorem first_base_index_injective (a d : Fin 26) (b c e f : Fin 4)
    (h : firstBaseIndex a b c = firstBaseIndex d e f) : a = d ∧ b = e ∧ c = f := by
  have ha := a.isLt
  have hd := d.isLt
  have hb := b.isLt
  have hc := c.isLt
  have he := e.isLt
  have hf := f.isLt
  unfold firstBaseIndex at h
  have hv : a.val = d.val ∧ b.val = e.val ∧ c.val = f.val := by omega
  exact ⟨Fin.ext hv.1,Fin.ext hv.2.1,Fin.ext hv.2.2⟩

def firstBaseAt (acc : Array U64 416#usize) (lane : Fin 26) (k j : Fin 4) : U64 :=
  acc.val[firstBaseIndex lane k j]'(by simpa using first_base_index_bound lane k j)

theorem first_base_at_set (acc : Array U64 416#usize) (i : Usize) (x : U64)
    (lane : Fin 26) (k j : Fin 4) :
    firstBaseAt (Aeneas.Std.Array.set acc i x) lane k j =
      if i.val = firstBaseIndex lane k j then x else firstBaseAt acc lane k j := by
  simp only [firstBaseAt,Aeneas.Std.Array.set_val_eq,List.getElem_set]

def firstBaseLimb (l : Array U64 16#usize) (k j : Fin 4) : U64 :=
  l.val[4*k.val+j.val]'(by simp; have := k.isLt; have := j.isLt; omega)

def firstBaseAdd (l : Array U64 16#usize) (signed : Array U64 4#usize)
    (k j : Fin 4) (s : U64) : U64 :=
  U64.wrapping_add s (U64.wrapping_mul (firstBaseLimb l k j) (signed.val[k.val]'(by simp)))

theorem first_base_add_refines (l : Array U64 16#usize) (signed : Array U64 4#usize)
    (k j : Fin 4) (s : U64) (n : Nat) (hn : n < 3)
    (hl : (l.val[4*k.val+j.val]'(by simp; have := k.isLt; have := j.isLt; omega)).val < P)
    (hs : (signed.val[k.val]'(by simp)).val ≤ 2147483650)
    (ha : s.val ≤ 10737418238+n*4611686018427387900) :
    (firstBaseAdd l signed k j s).val =
      s.val+(l.val[4*k.val+j.val]'(by simp; have := k.isLt; have := j.isLt; omega)).val*(signed.val[k.val]'(by simp)).val ∧
    (firstBaseAdd l signed k j s).val ≤ 10737418238+(n+1)*4611686018427387900 ∧
    ((firstBaseAdd l signed k j s).val : M31Exact) = (s.val : M31Exact)+
      ((l.val[4*k.val+j.val]'(by simp; have := k.isLt; have := j.isLt; omega)).val : M31Exact)*
        ((signed.val[k.val]'(by simp)).val : M31Exact) := by
  obtain ⟨_,hv,hb,he⟩ := first_base_product
    (l.val[4*k.val+j.val]'(by simp; have := k.isLt; have := j.isLt; omega)) (signed.val[k.val]'(by simp)) s n hl hs hn ha
  exact ⟨hv,hb,he⟩

#print axioms first_base_index_bound
#print axioms first_base_index_injective
#print axioms first_base_at_set
#print axioms first_base_add_refines
end AspisRefine
