import I3DotChunkStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem slice_index_read_i3 {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (out : T)
    (success : Slice.index_usize s i=ok out) : out=s.val[i.val]! := by
  unfold Slice.index_usize at success
  split at success
  · simp at success
  · rename_i y he
    have hi : s.val[i.val]?=some y := by simpa only [Slice.getElem?_Usize_eq] using he
    have hy := List.getElem!_of_getElem? hi
    cases Result.ok_injective success
    exact hy.symm

def dotChunkSum (weights : Slice aspis_core.field.QM31) (values : Slice U32) (start count l : Nat) : Nat :=
  ∑ k ∈ Finset.range count, (limbWord weights.val[start+k]! l).val*values.val[start+k]!.val

theorem dotChunkSum_zero (w : Slice aspis_core.field.QM31) (v : Slice U32) (start l : Nat) :
    dotChunkSum w v start 0 l=0 := by simp [dotChunkSum]

theorem dotChunkSum_succ (w : Slice aspis_core.field.QM31) (v : Slice U32) (start count l : Nat) :
    dotChunkSum w v start (count+1) l=dotChunkSum w v start count l+
      (limbWord w.val[start+count]! l).val*v.val[start+count]!.val := Finset.sum_range_succ _ _

theorem dotChunkSum_bound (w : Slice aspis_core.field.QM31) (v : Slice U32) (start count : Nat) (l : Fin 4)
    (cw : ∀ q ∈ w.val, CanonQM31 q) (cv : ∀ m ∈ v.val, CanonM31 m)
    (hw : start+count≤w.val.length) (hv : start+count≤v.val.length) :
    dotChunkSum w v start count l.val≤count*(P-1)^2 := by
  unfold dotChunkSum
  calc
    _ ≤ ∑ k ∈ Finset.range count, (P-1)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hklt := Finset.mem_range.mp hk
      have cq := list_get_preserves CanonQM31 w.val cw (start+k) (by omega)
      have cm := list_get_preserves CanonM31 v.val cv (start+k) (by omega)
      have cq' : (limbWord w.val[start+k]! l.val).val<P := canonical_limbWord _ cq l
      have cm' : v.val[start+k]!.val<P := cm
      have hq : (limbWord w.val[start+k]! l.val).val≤P-1 := by omega
      have hm : v.val[start+k]!.val≤P-1 := by omega
      nlinarith
    _ = count*(P-1)^2 := by simp

#print axioms slice_index_read_i3
#print axioms dotChunkSum_bound
end I3
