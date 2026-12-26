import MixWrite
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

variable {n : Usize}

def write4 (a : Grid n) (i j l m k : Usize) (w : ℕ → W) :=
  let u := changeW a i k (w 0 k.val)
  let v := changeW u j k (w 1 k.val)
  let x := changeW v l k (w 2 k.val)
  changeW x m k (w 3 k.val)

theorem four_changes (a : Grid n) (i j l m k : Usize) (w : ℕ → W)
    (ej : j.val = i.val+1) (el : l.val = i.val+2) (em : m.val = i.val+3)
    (hi : i.val+4 ≤ n.val) (hk : k.val < 5) (u t : ℕ) :
    atW (write4 a i j l m k w) u t =
      if i.val ≤ u ∧ u < i.val+4 ∧ t = k.val then w (u-i.val) t else atW a u t := by
  unfold write4
  rw [read_change _ _ _ (by omega) hk,read_change _ _ _ (by omega) hk,
    read_change _ _ _ (by omega) hk,read_change _ _ _ (by omega) hk]
  by_cases h : t = k.val
  · subst t
    by_cases e : i.val ≤ u ∧ u < i.val+4
    · have b : u-i.val < 4 := by omega
      generalize he : u-i.val = r at *
      interval_cases r <;> split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  · simp [h]

theorem offset4 (i : Usize) (hi : i.val+4 ≤ 24) (j : Usize) (hj : j.val ≤ 3) :
    (Usize.wrapping_add i j).val = i.val+j.val := by
  have lim : 24 < UScalar.size .Usize := UScalar.hSize 24#usize
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by omega)]

abbrev Tiles := Grid 24#usize
abbrev Totals := Grid 4#usize

def raw4 (x : Tiles) (i k : Usize) (w : ℕ → W) :=
  write4 x i (Usize.wrapping_add i 1#usize) (Usize.wrapping_add i 2#usize)
    (Usize.wrapping_add i 3#usize) k w

def sum4 (y : Totals) (k : Usize) (w : ℕ → W) :=
  write4 y 0#usize 1#usize 2#usize 3#usize k (fun j => addW (atW y j) (w j))

#print axioms four_changes
#print axioms offset4
end Mixing
end
end V2.Refine
