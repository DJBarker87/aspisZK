import CheckedNodes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

structure Cell where
  key : U32
  a : Digest
  b : Digest

abbrev Bank := Buffer × Buffer
abbrev Slots := Slice U8 × Slice U8

def Tagged (d : Bool) (dst : Bank) :=
  ∀ j : Usize, j.val < 21 → tag (get21 dst.1 j) ∧ (d → tag (get21 dst.2 j))

def Holds (d : Bool) (src : Bank) (i : Usize) (x : Cell) :=
  Prefixed (get21 src.1 i) x.a ∧ (d → Prefixed (get21 src.2 i) x.b)

def Span (d : Bool) (ix : Keys) (src : Bank) (n : Usize) : Usize → List Cell → Prop
  | i, [] => i = n
  | i, x::xs => i < n ∧ get21 ix i = x.key ∧ Holds d src i x ∧ Span d ix src n (inc i) xs

def Sorted (xs : List Cell) := xs.Pairwise (fun x y => x.key.val < y.key.val)

def storeNode (d : Bool) (dst : Bank) (w : Usize) (a b : Block) : Bank :=
  (put dst.1 w (replaceD (get21 dst.1 w) a),
    if d then put dst.2 w (replaceD (get21 dst.2 w) b) else dst.2)

theorem untouched {α : Type} [Inhabited α] (a : Array α 21#usize) (w i : Usize)
    (x : α) (ne : w.val ≠ i.val) : get21 (put a w x) i = get21 a i := by
  rw [get21,put,Array.set_val_eq,List.getElem?_set_ne ne]; rfl

theorem span_put {d : Bool} {ix : Keys} {src : Bank} {n i w : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (lt : w.val < i.val) (k : U32) :
    Span d (put ix w k) src n i xs := by
  induction xs generalizing i with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hi,e,a,r⟩ := h
    exact ⟨hi, (untouched ix w i k lt.ne).trans e,a,
      ih r (by rw [inc,next_val i n hi]; omega)⟩

theorem store_tag {d : Bool} {dst : Bank} (t : Tagged d dst) (w : Usize)
    (hw : w.val < 21) (a b : Block) : Tagged d (storeNode d dst w a b) := by
  have write (x : PrefixedNode) (y : Block) (h : tag x) : tag (replaceD x y) := by
    rw [tag,replaceD,Array.from_val,List.take_append_of_le_length (by simp),List.take_take,min_self]
    exact h
  intro j hj
  by_cases eq : w.val = j.val
  · have e := UScalar.val_eq_imp w j eq
    subst j
    simp only [storeNode,get_after_put _ _ _ hw]
    exact ⟨write _ _ (t w hw).1,fun hd => by
      rw [ite_eq_left hd,get_after_put _ _ _ hw]; exact write _ _ ((t w hw).2 hd)⟩
  · simp only [storeNode,untouched _ _ _ _ eq]
    exact ⟨(t j hj).1,fun hd => by rw [ite_eq_left hd,untouched _ _ _ _ eq]; exact (t j hj).2 hd⟩

theorem store_holds {d : Bool} {dst : Bank} (t : Tagged d dst) (w : Usize)
    (hw : w.val < 21) (p : U32) (a b : Block) :
    Holds d (storeNode d dst w a b) w ⟨p,value a,value b⟩ := by
  simp only [Holds,storeNode,get_after_put _ _ _ hw]
  exact ⟨write_prefixed _ _ (t w hw).1,fun hd => by
    rw [ite_eq_left hd,get_after_put _ _ _ hw]; exact write_prefixed _ _ ((t w hw).2 hd)⟩

theorem sibling_value (nodes : Slice U8) (k : Usize) (hk : k.val + 32 ≤ nodes.val.length) :
    ∃ b, bytes ((nodes.val.drop k.val).take 32) = octets b := by
  let s := (nodes.val.drop k.val).take 32
  let a : Block := Array.from s (by simp [s, show 32 ≤ nodes.val.length-k.val by omega])
  exact ⟨value a,by simp only [octets_value,a,Array.from_val,s]⟩

theorem step_two (i n : Usize) (hi : i < n) (hj : inc i < n) :
    Usize.wrapping_add i 2#usize = inc (inc i) := by
  apply UScalar.val_eq_imp
  have b := n.hBounds
  have h : i.val + 1 < n.val := (next_val i n hi) ▸ (show (inc i).val < n.val from hj)
  rw [inc,next_val _ n hj,inc,next_val _ n hi,Usize.wrapping_add_val_eq,
    UScalar.size_def,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]

#print axioms untouched
#print axioms span_put
#print axioms store_tag
#print axioms store_holds
#print axioms sibling_value
#print axioms step_two
end
end V2.Refine
