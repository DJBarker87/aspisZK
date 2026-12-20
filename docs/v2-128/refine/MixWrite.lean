import MixRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

abbrev Wide5 := Array U64 5#usize
abbrev Grid (n : Usize) := Array Wide5 n
variable {n : Usize}

def row (a : Grid n) (j : ℕ) : Wide5 := a.val[j]?.getD default
def atW (a : Grid n) (j : ℕ) : W := limb (row a j)
def changeW (a : Grid n) (i k : Usize) (v : U64) : Grid n :=
  Aeneas.Std.Array.set a i (Aeneas.Std.Array.set (row a i.val) k v)

theorem read_row_w (a : Grid n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (row a i.val) := by
  have he : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_usize,row,List.getElem?_eq_getElem he]

theorem read_mut_w (a : Grid n) (i : Usize) (hi : i.val < n.val) :
    Array.index_mut_usize a i = Result.ok (row a i.val,Aeneas.Std.Array.set a i) := by
  simp [Array.index_mut_usize,read_row_w _ _ hi]

theorem read_w (a : Wide5) (k : Usize) (hk : k.val < 5) :
    Array.index_usize a k = Result.ok (limb a k.val) := by
  have he : k.val < a.val.length := by rw [a.property]; exact hk
  simp [Array.index_usize,limb,List.getElem?_eq_getElem he]

theorem write_w (a : Wide5) (k : Usize) (hk : k.val < 5) (v : U64) :
    Array.update a k v = Result.ok (Aeneas.Std.Array.set a k v) := by
  have he : k.val < a.val.length := by rw [a.property]; exact hk
  simp [Array.update,Aeneas.Std.Array.set,List.getElem?_eq_getElem he]

theorem read_change (a : Grid n) (i k : Usize) (hi : i.val < n.val) (hk : k.val < 5)
    (v : U64) (j t : ℕ) :
    atW (changeW a i k v) j t = if j = i.val ∧ t = k.val then v else atW a j t := by
  by_cases e : j = i.val
  · subst j
    have er : row (changeW a i k v) i.val = Aeneas.Std.Array.set (row a i.val) k v := by
      simp [row,changeW,Aeneas.Std.Array.set,hi]
    by_cases eq : t = k.val <;> simp [atW,er,limb,Aeneas.Std.Array.set,hk,eq,Ne.symm]
  · have er : row (changeW a i k v) j = row a j := by
      simp [row,changeW,Aeneas.Std.Array.set,Ne.symm e]
    simp [atW,er,e]

#print axioms read_row_w
#print axioms read_mut_w
#print axioms read_w
#print axioms write_w
#print axioms read_change
end Mixing
end
end V2.Refine
