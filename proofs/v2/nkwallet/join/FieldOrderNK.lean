import FieldValues
import nkwallet.mask.B12P14RealArithNK
import nkwallet.arith.ArithModelBalanceNK

/-!
# V2-PIN-8 (`NKSPLIT`) Field-Draw Layout Permutation (`FieldOrderNK`)

Adapts `V2.Coupling.R3.FieldOrder.{layout, spare, selectedValue}` to the V2-PIN-8 (`NKSPLIT`)
809-inactive-row layout (`2,362 = 809 + 809 + 744` spare coordinates in `spareColNK`, `280`
selected mask coordinates in `V2.ZK5.Concrete.maskCol`, `430` active helper coordinates).

Because `layoutNK` agrees identically with `R3.FieldOrder.layout` on the `21,345`-draw base
route and the `8,246` `baseWord` draws (permuting only the `3,072` `F`-draw coordinates among
themselves), `X (layoutNK raw) = X (layout raw)`, `usable e (layoutNK raw) ↔ usable e (layout raw)`,
and `(permSeed layoutNK ...).ok = (permSeed layout ...).ok` hold unconditionally.
-/

noncomputable section
namespace V2.NKWallet.Join.FieldOrderNK

open V2.Sound V2.Sound.RO V2.ZK3 V2.ZK3.Hybrid.Lazy V2.MultiRho3
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.R3.FieldOrder
open V2Model.NK.Rank V2.NKWallet.Mask.RealArithNK V2.NKWallet.Arith
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-- Physical `drawAt` index corresponding to each of the `2,642 = 2,362 + 280` NKSPLIT
spare/mask draw slots. -/
def fieldSiteNK (i : Fin 3072) : Fin 3072 :=
  if h : i.val < 2362 then logical (spareColNK ⟨i.val, h⟩)
  else if k : i.val < 2642 then logical (V2.ZK5.Concrete.maskCol ⟨i.val - 2362, by omega⟩)
  else 0

theorem reorderNK :
    ∃ π : Equiv.Perm (Fin 3072), ∀ i, i.val < 2642 → π i = fieldSiteNK i := by
  apply V2.ZK3.Campaign.Seeded.Online.Wire.Joint.extendInjection
  intro i j hi hj e
  unfold fieldSiteNK at e
  simp only [hi, hj, ↓reduceDIte] at e
  split_ifs at e
  · exact Fin.ext (congrArg (@Fin.val 2362) (spareColNK_inj (logical_inj e)))
  · exact (separate_nk _ _ (logical_inj e)).elim
  · exact (separate_nk _ _ (logical_inj e.symm)).elim
  · have q := congrArg Fin.val (maskCol5_inj (logical_inj e))
    dsimp only at q
    exact Fin.ext (by omega)

/-- Exact NKSPLIT `Observer.Expansion` permutation aligning `takeNK (Ydraw e₀ (layoutNK raw))`
with `spareColNK` (`0..2361`) and `V2.ZK5.Concrete.maskCol` (`2362..2641`), while keeping
the `21,345` route and `8,246` `baseWord` draws identical to `R3.FieldOrder.layout`. -/
def layoutNK : Equiv.Perm Observer.Expansion :=
  Forest.tapes.trans ((Equiv.prodCongr (V2.Coupling.Route.perm 21345) (Equiv.prodCongr
    ((V2.MultiRho3.rolling 8246).trans (shuffle V2.ProverRefine3.rustToModelOrder.symm))
    (shuffle reorderNK.choose))).trans Forest.tapes.symm)

theorem fieldsNK (x : Observer.Expansion) (i : Fin 3072) (h : i.val < 2642) :
    (Forest.tapes (layoutNK x)).2.2 i = (Forest.tapes x).2.2 (fieldSiteNK i) := by
  simp only [layoutNK, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map, shuffle, Equiv.coe_fn_mk, reorderNK.choose_spec i h]

theorem base_layoutNK_eq (x : Observer.Expansion) :
    (Forest.tapes (layoutNK x)).2.1 = (Forest.tapes (layout x)).2.1 := by
  simp only [layoutNK, layout, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply, Prod.map]

theorem fst_layoutNK_eq (x : Observer.Expansion) :
    (Forest.tapes (layoutNK x)).1 = (Forest.tapes (layout x)).1 := by
  simp only [layoutNK, layout, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply, Prod.map]

theorem X_layoutNK_eq (x : Observer.Expansion) :
    Wire.Joint.X (layoutNK x) = Wire.Joint.X (layout x) := by
  unfold Wire.Joint.X
  rw [base_layoutNK_eq]

theorem sameTestNK_aligned (e : Fin Sound.RO.orderF ≃ F) (x : Observer.Expansion) :
    usable e (layoutNK x) ↔ usable e (aligned x) := by
  simp only [usable, layoutNK, aligned, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, shuffle, Equiv.coe_fn_mk]
  exact and_congr_right fun _ => and_congr
    (V2.ProverRefine3.rustToModelOrder.symm.surjective.forall
      (p := fun j => (PrivateDraws.baseWord (rolling 8246 (Forest.tapes x).2.1 j)).isSome = true)).symm
    (reorderNK.choose.surjective.forall
      (p := fun j => (PrivateDraws.pairRead e ((Forest.tapes x).2.2 j)).isSome = true)).symm

theorem sameTestNK (e : Fin Sound.RO.orderF ≃ F) (x : Observer.Expansion) :
    usable e (layoutNK x) ↔ usable e (layout x) :=
  (sameTestNK_aligned e x).trans (sameTest e x).symm

theorem permSeed_layoutNK_ok (e : Fin Sound.RO.orderF ≃ F) (p : Forest.Derivation.Public)
    (D : Digest) (H : MultiRho3.Hash) (s : Digest) (i : Fin 8) :
    (MultiRho3.permSeed layoutNK e p D H s).ok i =
      (MultiRho3.permSeed layout e p D H s).ok i := by
  simp only [MultiRho3.permSeed, sameTestNK]

theorem orderedValueNK (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (j : Fin 3072) (small : j.val < 2642) :
    drawAt H p s i (fieldSiteNK j) =
      some (Ydraw e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))) j) := by
  have okL := (sameTestNK e₀ _).mp ok
  have hit := allRows H p s i okL (fieldSiteNK j)
  rw [rowValue] at hit ⊢
  rw [Ydraw, fieldsNK _ j small]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hit
  rw [hv]; rfl

theorem spareNK (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (k : Fin 2362) :
    drawAt H p s i (logical (spareColNK k)) =
      some ((takeNK (Ydraw e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))).1 k) := by
  change _ = some (Ydraw e₀ _ ⟨k.val, by omega⟩)
  have h := orderedValueNK H p s i ok ⟨k.val, by omega⟩ (by dsimp; omega)
  simpa only [fieldSiteNK, dite_eq_left k.isLt, Fin.eta] using h

theorem selectedValueNK (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (k : Fin 280) :
    drawAt H p s i (logical (V2.ZK5.Concrete.maskCol k)) =
      some ((takeNK (Ydraw e₀ (layoutNK (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))).2 k) := by
  change _ = some (Ydraw e₀ _ ⟨2362 + k.val, by omega⟩)
  have h := orderedValueNK H p s i ok ⟨2362 + k.val, by omega⟩ (by dsimp; omega)
  simpa only [fieldSiteNK, dite_eq_right (show ¬ 2362 + k.val < 2362 by omega),
    dite_eq_left (show 2362 + k.val < 2642 by omega), Nat.add_sub_cancel_left, Fin.eta] using h

#print axioms reorderNK
#print axioms sameTestNK
#print axioms spareNK
#print axioms selectedValueNK

end V2.NKWallet.Join.FieldOrderNK
