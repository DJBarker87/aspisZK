import PublicSlices
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem wrote_prefix {n : Usize} {x : Array U8 n} {i j : Usize} {y a out : Slice U8}
    {back : Slice U8 → Array U8 n} {p : List U8}
    (eq : x.val.take i.val = p)
    (ea : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x {start := i,«end» := j}
        = Result.ok (a,back))
    (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 a y = Result.ok out)
    (le : i.val + y.val.length = j.val) (lt : j.val ≤ n.val) :
    (back out).val.take j.val = p ++ y.val := by
  obtain ⟨u,f,eu,ec,ev⟩ := write_prefix x i j y p eq le lt
  rw [ea,Result.ok.injEq,Prod.mk.injEq] at eu
  rw [← eu.1,copy,Result.ok.injEq] at ec
  rw [eu.2,ec]
  exact ev

theorem wrote_byte {n : Usize} {x u : Array U8 n} {i : Usize} {a : U8}
    {p : List U8} (eq : x.val.take i.val = p) (e : Array.update x i a = Result.ok u)
    (lt : i.val < n.val) : u.val.take (i.val+1) = p ++ [a] := by
  obtain ⟨v,ev,r⟩ := set_byte x i a lt
  rw [e,Result.ok.injEq] at ev
  rw [ev,r,List.take_add_one,List.getElem?_set_self (by rw [x.property]; exact lt),
    List.take_set_of_le (Nat.le_refl _),eq]
  rfl

theorem read_header {x : Array U8 80#usize} {u : Slice U8}
    (e : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x {«end» := 78#usize} =
      Result.ok u) : u.val = x.val.take 78 := by
  have ok : ∃ a, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x {«end» := 78#usize} =
        Result.ok a ∧ a.val = x.val.take 78 := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,Array.to_slice,Slice.length,List.slice]
  obtain ⟨a,ea,r⟩ := ok
  rw [e,Result.ok.injEq] at ea
  exact ea ▸ r

#print axioms wrote_prefix
#print axioms wrote_byte
#print axioms read_header
end
end V2.Refine
