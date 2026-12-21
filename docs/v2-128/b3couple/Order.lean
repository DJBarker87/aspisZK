import Couple.Legacy
import Couple.Reorder
import b3model.Coupling

noncomputable section
namespace V2Model.B3.Order
open V2 V2.Sound V2.ZK5 V2.ZK5.Concrete V2.ZK5.Hybrid.Lazy V2.MultiRho5
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The Rust loop visits columns first, then logical rows. -/
def address (u : Free) : ℕ :=
  1024 * (Concrete.col u).val + (finProdFinEquiv u.1).val

theorem distinct : Function.Injective address := by
  intro i j h
  have hi := (finProdFinEquiv i.1).isLt
  have hj := (finProdFinEquiv j.1).isLt
  unfold address at h
  apply Concrete.independent
  exact Prod.ext (Fin.ext (by dsimp; omega))
    (congrArg IOP.Payment.swapDigits (Fin.ext (by dsimp; omega)))

local instance : LinearOrder Free := LinearOrder.lift' address distinct

def visitOrder : Free ≃ Fin 8246 :=
  (Fintype.orderIsoFinOfCardEq Free sizeFree).symm.toEquiv

private theorem sorted {α : Type} [LinearOrder α] [Fintype α] {n : ℕ}
    (e : Fintype.card α = n) (i j : α) :
    (Fintype.orderIsoFinOfCardEq α e).symm.toEquiv i <
    (Fintype.orderIsoFinOfCardEq α e).symm.toEquiv j ↔ i < j :=
  (Fintype.orderIsoFinOfCardEq α e).symm.lt_iff_lt

theorem visit_lt (i j : Free) : visitOrder i < visitOrder j ↔ address i < address j :=
  sorted sizeFree i j

/-- Convert a column and coefficient to the column and row hashed by the prover. -/
def logical (k : Fin 3072) : Fin 3072 :=
  let j : Fin 1024 := ⟨k.val % 1024, by omega⟩
  ⟨1024 * (k.val / 1024) + (IOP.Payment.swapDigits j).val, by omega⟩

theorem logical_inj : Function.Injective logical := by
  intro i j h
  let f (x : Fin 3072) : Fin 1024 := ⟨x.val % 1024,by omega⟩
  have e : 1024 * (i.val / 1024) + (IOP.Payment.swapDigits (f i)).val =
      1024 * (j.val / 1024) + (IOP.Payment.swapDigits (f j)).val := congrArg Fin.val h
  have a := (IOP.Payment.swapDigits (f i)).isLt
  have b := (IOP.Payment.swapDigits (f j)).isLt
  have eq : f i = f j := IOP.Payment.involution.injective (Fin.ext (by omega))
  have md : i.val % 1024 = j.val % 1024 := congrArg Fin.val eq
  exact Fin.ext (by omega)

theorem column_inj (p : ℕ → Bool) (i j : ℕ)
    (hi : i < ((List.range 1024).filter p).length)
    (hj : j < ((List.range 1024).filter p).length)
    (he : column p i = column p j) : i = j := by
  unfold column at he
  simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at he
  exact (List.Nodup.getElem_inj_iff (List.Nodup.filter p List.nodup_range)).mp he

attribute [local irreducible] column
theorem spare_inj : Function.Injective spareCol := by
  intro i j h
  have e := congrArg Fin.val h
  have a := (column_spec inactive (i.val % 811)).1
  have b := (column_spec inactive (j.val % 811)).1
  unfold spareCol at e
  split_ifs at e with u v <;> dsimp only at e
  · have := column_inj inactive (i.val % 811) (j.val % 811)
      (by rw [inactiveSize]; omega) (by rw [inactiveSize]; omega) (by omega)
    exact Fin.ext (by omega)
  · omega
  · omega
  · have := column_inj (fun j => !selected j) (i.val-1622) (j.val-1622)
      (by rw [spareSize]; omega) (by rw [spareSize]; omega) (Nat.add_left_cancel e)
    exact Fin.ext (by omega)

def roundOf (k : Fin 280) : Fin 10 :=
  ⟨if k.val < 270 then k.val / 27 else k.val - 270,by split <;> omega⟩
def degreeOf (k : Fin 280) : Fin 28 :=
  ⟨if k.val < 270 then k.val % 27 + 1 else 0,by split <;> omega⟩

theorem mask_inj : Function.Injective maskCol := by
  intro i j h
  obtain ⟨a,b⟩ := Concrete.unique (roundOf i) (roundOf j) (degreeOf i) (degreeOf j)
    (Nat.add_left_cancel (n := 2048) (congrArg Fin.val h))
  have u := congrArg Fin.val a
  have v := congrArg Fin.val b
  simp only [roundOf,degreeOf] at u v
  apply Fin.ext
  split_ifs at u v <;> omega

theorem separate (i : Fin 2366) (j : Fin 280) : spareCol i ≠ maskCol j := by
  intro h
  have e : (spareCol i).val = 2048 + maskIndex (roundOf j) (degreeOf j) := congrArg Fin.val h
  have a := (column_spec inactive (i.val % 811)).1
  unfold spareCol at e
  split at e
  · dsimp only at e; omega
  · rename_i hi
    have bad := unselected ⟨i.val-1622,by omega⟩
    rw [Nat.add_left_cancel e,(position _ _).1] at bad
    contradiction

def fieldSite (i : Fin 3072) :=
  if h : i.val < 2366 then logical (spareCol ⟨i.val,h⟩)
  else if k : i.val < 2646 then logical (maskCol ⟨i.val-2366,by omega⟩)
  else 0

theorem reorder :
    ∃ π : Equiv.Perm (Fin 3072), ∀ i, i.val < 2646 → π i = fieldSite i := by
  apply V2.ZK3.Campaign.Seeded.Online.Wire.Joint.extendInjection
  intro i j hi hj e
  unfold fieldSite at e
  simp only [hi,hj,↓reduceDIte] at e
  split_ifs at e
  · exact Fin.ext (congrArg (@Fin.val 2366) (spare_inj (logical_inj e)))
  · exact (separate _ _ (logical_inj e)).elim
  · exact (separate _ _ (logical_inj e.symm)).elim
  · have q := congrArg Fin.val (mask_inj (logical_inj e))
    dsimp only at q
    exact Fin.ext (by omega)

def shuffle {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → PrivateDraws.Pair) :=
  ⟨fun x i => x (p i),fun x i => x (p.symm i),
   fun x => by funext i; simp,fun x => by funext i; simp⟩

def layout : Equiv.Perm Observer.Expansion :=
  Forest.tapes.trans ((Equiv.prodCongr (Legacy.layout 21353) (Equiv.prodCongr
    ((rolling 8246).trans (shuffle (Concrete.source.symm.trans visitOrder)))
    (shuffle reorder.choose))).trans Forest.tapes.symm)

theorem baseSite (x : Observer.Expansion) (u : Free) :
    (Forest.tapes (layout x)).2.1 (Concrete.source u) =
      (rolling 8246 (Forest.tapes x).2.1) (visitOrder u) := by
  simp only [layout,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,
    Prod.map,shuffle,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

theorem fieldRow (x : Observer.Expansion) (i : Fin 3072) (h : i.val < 2646) :
    (Forest.tapes (layout x)).2.2 i = (Forest.tapes x).2.2 (fieldSite i) := by
  simp only [layout,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,
    Prod.map,shuffle,Equiv.coe_fn_mk,reorder.choose_spec i h]

#print axioms visit_lt
#print axioms reorder
#print axioms baseSite
#print axioms fieldRow
#print axioms V2.MultiRho5.running
#print axioms V2.MultiRho5.rowLaw
#print axioms V2.MultiRho5.permSeedOnly
end V2Model.B3.Order
