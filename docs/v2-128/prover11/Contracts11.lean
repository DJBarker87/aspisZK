import Boundary10

namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover alloc.vec
open V2.ProverRefine2 V2.ProverRefine4 V2.Prover7 V2.Prover8 V2.Prover9 V2.Prover10
open V2.Sound.RO.Exchange core.iter.traits.iterator
open scoped Classical
noncomputable section

/-- Rust library/core/src/slice/mod.rs:3150–3152, called at
crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:273.
Sorting a slice of u16 terminates with a nondecreasing permutation. -/
structure SliceSortUnstableU16Spec (s : SortOp) : Prop where
  sort16_eq : ∀ xs, ∃ ys, sort16 s xs = .ok ys ∧ ys.val.Perm xs.val ∧
    ys.val.Pairwise (fun a b => a.val ≤ b.val)

/-- Rust library/alloc/src/vec/mod.rs:3802, called at
crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:274.
Retain a single entry from each consecutive run in the original order. -/
structure VecDedupSpec (d : DedupOp) : Prop where
  dedup16_eq : ∀ xs, ∃ ys, dedup16 d xs = .ok ys ∧ ys.val = listDedup xs.val

/-- Both widths specialise the same pair of polymorphic functions. -/
structure AllAt11 (O : Bytes → Block) {S Z E} (l : Library S Z E) (host : Hashv)
    (op : AnyOp) (s : SortOp) (d : DedupOp) : Prop extends
    AllAt O (at32 l s d) host op, SliceSortUnstableU16Spec s, VecDedupSpec d

abbrev PinnedAt11 (O : Bytes → Block) :=
  AllAt11 O pinned aspis_prover.host_hashv (@Iterator.any.default)
    (@core.slice.Slice.sort_unstable) (@Vec.dedup)

abbrev Pinned11 := PinnedAt11 sha256Real

theorem old {O} (h : PinnedAt11 O) : PinnedAt O := h.toAllAt

private theorem shorter (xs : List U16) : (listDedup xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons b ys =>
      rw [listDedup]
      split <;> simp only [List.length_cons] at * <;> omega

def le16 (x y : U16) := decide (x.val ≤ y.val)
def sorted (s : Slice U16) := Slice.from (s.val.mergeSort le16)
  ((List.mergeSort_perm _ _).length_eq.le.trans s.property)
def unique (v : Vec U16) := Vec.from (listDedup v.val) ((shorter _).trans v.property)

def choose16 {F : Type → Type} (f : F U16) (other : ∀ T, F T) (T : Type) : F T :=
  if h : T = U16 then h.symm ▸ f else other T

def sort : SortOp := fun {T} _ =>
  extend (F := fun A => Slice A → Result (Slice A)) reference.sort
    (choose16 (F := fun A => Slice A → Result (Slice A))
      (fun xs => .ok (sorted xs)) (fun _ xs => .ok xs)) T

def dedup : DedupOp := fun {T} _ _ =>
  extend (F := fun A => Vec A → Result (Vec A)) reference.dedup
    (choose16 (F := fun A => Vec A → Result (Vec A))
      (fun xs => .ok (unique xs)) (fun _ xs => .ok xs)) T

theorem sorted_ok (xs : Slice U16) :
    (sorted xs).val.Perm xs.val ∧ (sorted xs).val.Pairwise (fun a b => a.val ≤ b.val) := by
  rw [sorted,Slice.from_val]
  have h := List.pairwise_mergeSort (le := le16)
    (by simp only [le16, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [le16, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) xs.val
  exact ⟨List.mergeSort_perm _ _, by simpa only [le16,decide_eq_true_eq] using h⟩

theorem reference_ok (O : Bytes → Block) :
    AllAt11 O (referenceAt O) (fun p => .ok (O (keyBytes p))) (@runAny) (@sort) (@dedup) := by
  refine ⟨?_,⟨?_⟩,⟨?_⟩⟩
  · simpa only [referenceAt,at32,sort,dedup,extend,_root_.dite_true] using Prover9.reference_ok O
  · intro xs
    refine ⟨sorted xs,?_,sorted_ok xs⟩
    simp only [sort16,sort,extend,dite_eq_right widths,choose16,_root_.dite_true]
  · intro xs
    refine ⟨unique xs,?_,Vec.from_val _ _⟩
    simp only [dedup16,dedup,extend,dite_eq_right widths,choose16,_root_.dite_true]

#print axioms old
#print axioms sorted_ok
#print axioms V2.Prover11.reference_ok
end
end V2.Prover11
