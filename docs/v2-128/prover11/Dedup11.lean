import Contracts11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open V2.Prover10

theorem mem_dedup (xs : List U16) (x : U16) : x ∈ listDedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [listDedup]
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      rw [listDedup]
      split
      · subst a; simp [ih]
      · simp only [List.mem_cons,ih]

theorem strict (xs : List U16) (h : xs.Pairwise (fun x y => x.val ≤ y.val)) :
    (listDedup xs).Pairwise (fun x y => x.val < y.val) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact List.pairwise_singleton _ _
    | cons b ys =>
      obtain ⟨le,tail⟩ := List.pairwise_cons.mp h
      have hab := le b (by simp)
      rw [listDedup]
      split
      · exact ih tail
      · refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro x hx
        have lt := lt_of_le_of_ne hab (fun e => ‹a ≠ b› (UScalar.val_eq_imp _ _ e))
        rcases List.mem_cons.mp ((mem_dedup _ _).mp hx) with rfl | hx
        · exact lt
        · exact lt_of_lt_of_le lt ((List.pairwise_cons.mp tail).1 x hx)

theorem sort_dedup {s : SortOp} {d : DedupOp} (hs : SliceSortUnstableU16Spec s)
    (hd : VecDedupSpec d) (v : Vec U16) :
    sort16 s v.slice = ok (sorted v.slice) ∧
    dedup16 d (Vec.mk (sorted v.slice)) = ok (unique (Vec.mk (sorted v.slice))) ∧
    (unique (Vec.mk (sorted v.slice))).val.Nodup ∧
    ∀ x, x ∈ (unique (Vec.mk (sorted v.slice))).val ↔ x ∈ v.val := by
  obtain ⟨ys,hy,perm,ord⟩ := hs.sort16_eq v.slice
  obtain ⟨p,q⟩ := sorted_ok v.slice
  have eq : ys = sorted v.slice := by
    apply Slice.ext
    exact List.Perm.eq_of_pairwise (fun a b _ _ h k => UScalar.val_eq_imp _ _ (le_antisymm h k))
      ord q (perm.trans p.symm)
  subst ys
  obtain ⟨zs,hz,ez⟩ := hd.dedup16_eq (Vec.mk (sorted v.slice))
  have ez' : zs = unique (Vec.mk (sorted v.slice)) := by
    cases zs with
    | mk z => apply congrArg Vec.mk; apply Slice.ext; rw [Slice.from_val]; exact ez
  refine ⟨hy,hz.trans (congrArg ok ez'),?_,?_⟩
  · rw [unique,Vec.from_val]
    exact (strict _ q).imp (S := fun a b => a ≠ b) (by intro a b lt e; subst a; exact Nat.lt_irrefl _ lt)
  · intro x
    rw [unique,Vec.from_val]
    exact (mem_dedup _ x).trans p.mem_iff

#print axioms strict
#print axioms sort_dedup
end
end V2.Prover11
