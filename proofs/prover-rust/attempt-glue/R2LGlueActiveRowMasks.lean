import R2LGlueActiveRowsList
import R2LBridgeGuard3
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L.C

/-!
# Active Row Masks (`DynamicActiveMasksMatchPinned` & Discharging `masksFailed`)

Proves `pool_v1_pair_forest_copy_active_row_masks_v1 = ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS)`
from `pool_v1_pair_forest_copy_active_rows_v1_spec` (`R2LGlueActiveRowsList`) and the standard
Rust `Vec<u16>::into_iter` / `IntoIter<u16>::next` library row (`StdVecIntoIterU16`).
Discharges both `Stage1To4EarlyExit.masksFailed` (#2) and `PTOP.R2L.C.DynamicActiveMasksMatchPinned`.
-/

/-- Standard Rust library row for `alloc::vec::Vec<u16>::into_iter` and `IntoIter<u16>::next`. -/
def StdVecIntoIterU16 : Prop :=
  ∃ items : alloc.vec.into_iter.IntoIter U16 → List U16,
    (∀ v : alloc.vec.Vec U16,
      ∃ it, alloc.vec.IntoIteratorVec.into_iter v = ok it ∧ items it = v.val) ∧
    (∀ it : alloc.vec.into_iter.IntoIter U16,
      match items it with
      | [] => ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it')
      | x :: rest =>
        ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧ items it' = rest)

private def maskBitAt (masks : Array U16 64#usize) (r : Nat) : Bool :=
  Nat.testBit (masks.val[r / 16]!).val (r % 16)

private theorem array_64_len (_platform : I1.PlatformWord64) (a : Array U16 64#usize) :
    a.val.length = 64 := by
  have h64 : (64#usize).val = 64 := rfl
  rw [a.property, h64]

private theorem maskBitAt_repeat_zero (_platform : I1.PlatformWord64) (r : Nat) (hr : r < 1024) :
    maskBitAt (Array.repeat 64#usize 0#u16) r = false := by
  unfold maskBitAt
  have hdiv : r / 16 < 64 := by omega
  have h64 : (64#usize).val = 64 := rfl
  have hget : (Array.repeat 64#usize 0#u16).val[r / 16]! = 0#u16 := by
    change (List.replicate (64#usize).val 0#u16)[r / 16]! = 0#u16
    rw [h64, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp [hdiv]
  rw [hget]
  change Nat.testBit 0 (r % 16) = false
  simp

private theorem active_row_masks_loop_spec (platform : I1.PlatformWord64)
    (items : alloc.vec.into_iter.IntoIter U16 → List U16)
    (hnext : ∀ it : alloc.vec.into_iter.IntoIter U16,
      match items it with
      | [] => ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it')
      | x :: rest =>
        ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧ items it' = rest) :
    ∀ (l : List U16) (it : alloc.vec.into_iter.IntoIter U16) (masks : Array U16 64#usize),
      items it = l →
      (∀ row ∈ l, row.val < 1024) →
      ∃ masksF : Array U16 64#usize,
        pool_v1_pair_forest_copy_active_row_masks_v1_loop it masks = ok masksF ∧
        ∀ r < 1024, maskBitAt masksF r = (maskBitAt masks r || decide (∃ row ∈ l, row.val = r)) := by
  intro l
  induction l with
  | nil =>
    intro it masks hit _
    have hn := hnext it
    rw [hit] at hn
    obtain ⟨it', hit'⟩ := hn
    refine ⟨masks, ?_, ?_⟩
    · unfold pool_v1_pair_forest_copy_active_row_masks_v1_loop
      rw [loop]
      have hbody : pool_v1_pair_forest_copy_active_row_masks_v1_loop.body it masks =
          ok (ControlFlow.done masks) := by
        unfold pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
        rw [hit']; simp [bind_ok]
      simp [hbody, bind_ok]
    · intro r _
      simp
  | cons row rest ih =>
    intro it masks hit hlt
    have hn := hnext it
    rw [hit] at hn
    obtain ⟨it1, hit1, hitems1⟩ := hn
    have hrow_lt : row.val < 1024 := hlt row (by simp)
    let i := core.convert.num.FromU32U16.from row
    let i1 := i &&& 15#u32
    let i2 := Std.U16.wrapping_shl 1#u16 i1
    let i3 := core.convert.num.FromUsizeU16.from row
    let i4 := Std.Usize.wrapping_shr i3 4#u32
    have hi3_val : i3.val = row.val := by
      have h1 : i3.val = row.val % 2 ^ UScalarTy.Usize.numBits := by
        simp only [i3, core.convert.num.FromUsizeU16.from, UScalar.val, BitVec.toNat_setWidth]
      rw [h1]
      exact PlatformWord.mod_two_pow_usize_numBits_of_lt_2_32 (by omega)
    have hi4_val : i4.val = row.val / 16 := by
      have hshr := PlatformWord.usize_wrapping_shr_val i3 4#u32 (by decide)
      have h4 : (4#u32).val = 4 := rfl
      rw [h4, hi3_val] at hshr
      exact hshr
    have hi4_lt : i4.val < masks.val.length := by
      rw [array_64_len platform masks, hi4_val]; omega
    obtain ⟨i5, hi5, hi5_eq⟩ : ∃ i5, Array.index_usize masks i4 = ok i5 ∧
        i5 = masks.val[row.val / 16]! := by
      obtain ⟨v, hv, hveq⟩ := I2.spec_to_ok29 (Array.index_usize_spec masks i4 hi4_lt)
      refine ⟨v, hv, ?_⟩
      rw [hveq, List.getElem!_eq_getElem?_getD, ← hi4_val, List.getElem?_eq_getElem hi4_lt]
      rfl
    let i6 := i5 ||| i2
    obtain ⟨masks1, hupd, hupd_val⟩ : ∃ masks1, Array.update masks i4 i6 = ok masks1 ∧
        masks1.val = masks.val.set (row.val / 16) i6 := by
      obtain ⟨a, ha, ha_eq⟩ := I2.spec_to_ok29 (Array.update_spec masks i4 i6 hi4_lt)
      exact ⟨a, ha, by rw [ha_eq]; simp [Array.set, hi4_val]⟩
    obtain ⟨masksF, hloopF, hbitsF⟩ :=
      ih it1 masks1 hitems1 (fun r hr => hlt r (by simp [hr]))
    refine ⟨masksF, ?_, ?_⟩
    · unfold pool_v1_pair_forest_copy_active_row_masks_v1_loop
      rw [loop]
      have hbody : pool_v1_pair_forest_copy_active_row_masks_v1_loop.body it masks =
          ok (ControlFlow.cont (it1, masks1)) := by
        unfold pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
        rw [hit1]; simp only [bind_ok, lift]
        change (do let x ← Array.index_usize masks i4
                   let y := x ||| i2
                   let a ← Array.update masks i4 y
                   ok (ControlFlow.cont (it1, a))) = ok (ControlFlow.cont (it1, masks1))
        rw [hi5]; simp only [bind_ok]
        rw [hupd]; simp only [bind_ok]
      simp only [hbody, bind_ok]
      exact hloopF
    · intro r hr
      rw [hbitsF r hr]
      have hi1_val : i1.val = row.val % 16 := by
        have hf : i.val = row.val := by
          have h1 : i.val = row.val % 2 ^ 32 := by
            change (BitVec.setWidth 32 row.bv).toNat = row.val % 2 ^ 32
            exact BitVec.toNat_setWidth 32 row.bv
          rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        have h15 : (15#u32).val = 15 := rfl
        have hand : i1.val = i.val &&& (15#u32).val := by
          exact BitVec.toNat_and i.bv (15#u32).bv
        rw [hand, hf, h15]
        simpa using Nat.and_two_pow_sub_one_eq_mod row.val 4
      have hi2_val : i2.val = 1 <<< (row.val % 16) := by
        have hlt16 : row.val % 16 < 16 := Nat.mod_lt _ (by decide)
        have hsh : i2.val = ((1#u16).bv <<< (i1.val % 16)).toNat := rfl
        rw [hsh, BitVec.toNat_shiftLeft, hi1_val, Nat.mod_eq_of_lt hlt16]
        have h1v : (1#u16).bv.toNat = 1 := rfl
        rw [h1v]
        have hpow : 1 <<< (row.val % 16) < 2 ^ 16 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) hlt16
        exact Nat.mod_eq_of_lt hpow
      have hbit1 : maskBitAt masks1 r = (maskBitAt masks r || decide (row.val = r)) := by
        unfold maskBitAt
        have hr_div : r / 16 < masks.val.length := by rw [array_64_len platform masks]; omega
        have hrow_div : row.val / 16 < masks.val.length := by rw [array_64_len platform masks]; omega
        by_cases hw : r / 16 = row.val / 16
        · have hget1 : masks1.val[r / 16]! = i6 := by
            rw [hupd_val, hw, List.getElem!_eq_getElem?_getD,
              List.getElem?_set_self hrow_div]; rfl
          rw [hget1]
          have hi6_val : i6.val = (masks.val[r / 16]!).val ||| (1 <<< (row.val % 16)) := by
            have hor : i6.val = i5.val ||| i2.val := BitVec.toNat_or i5.bv i2.bv
            rw [hor, hi5_eq, ← hw, hi2_val]
          rw [hi6_val, Nat.testBit_or, Nat.testBit_shiftLeft]
          have ht1 : ∀ k, Nat.testBit 1 k = decide (k = 0) := fun k => by
            cases k with
            | zero => rfl
            | succ m => exact Nat.testBit_lt_two_pow (by
                calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega))
          rw [ht1]
          have hiff : row.val = r ↔ row.val % 16 = r % 16 := by omega
          by_cases hmb : row.val % 16 = r % 16
          · have hreq : row.val = r := hiff.mpr hmb
            simp [hreq, hmb]
          · have hrne : row.val ≠ r := fun h => hmb (hiff.mp h)
            by_cases hle : row.val % 16 ≤ r % 16
            · have hnz : r % 16 - row.val % 16 ≠ 0 := by omega
              simp [hrne, hle, hnz]
            · simp [hrne, hle]
        · have hget1 : masks1.val[r / 16]! = masks.val[r / 16]! := by
            rw [hupd_val, List.getElem!_eq_getElem?_getD,
              List.getElem?_set_ne (Ne.symm hw), ← List.getElem!_eq_getElem?_getD]
          have hrne : row.val ≠ r := fun h => hw (by rw [h])
          rw [hget1]
          simp [hrne]
      rw [hbit1]
      by_cases hr_row : row.val = r
      · simp [hr_row]
      · simp [hr_row]

private def setMaskBit (arr : List Nat) (r : Nat) : List Nat :=
  arr.set (r / 16) (arr[r / 16]! ||| (1 <<< (r % 16)))

private def expectedMaskWords : List Nat :=
  forestActiveNatSet.foldl setMaskBit (List.replicate 64 0)

private theorem copy_active_row_masks_val_eq :
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.map (fun x => x.val) = expectedMaskWords := by
  unfold aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  decide

private theorem foldl_setMaskBit_len (l : List Nat) (arr : List Nat) (hlen : arr.length = 64) :
    (l.foldl setMaskBit arr).length = 64 := by
  induction l generalizing arr with
  | nil => exact hlen
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (setMaskBit arr x) (by simp [setMaskBit, hlen])

private theorem foldl_setMaskBit_bit (l : List Nat) (hlt : ∀ x ∈ l, x < 1024)
    (arr : List Nat) (hlen : arr.length = 64) (w b : Nat) (hw : w < 64) (hb : b < 16) :
    Nat.testBit ((l.foldl setMaskBit arr)[w]!) b =
      (Nat.testBit (arr[w]!) b || decide (w * 16 + b ∈ l)) := by
  induction l generalizing arr with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx : x < 1024 := hlt x (by simp)
    have hlen1 : (setMaskBit arr x).length = 64 := by simp [setMaskBit, hlen]
    rw [ih (fun y hy => hlt y (by simp [hy])) (setMaskBit arr x) hlen1]
    have hstep : Nat.testBit ((setMaskBit arr x)[w]!) b =
        (Nat.testBit (arr[w]!) b || decide (w * 16 + b = x)) := by
      unfold setMaskBit
      by_cases hwx : w = x / 16
      · have hxd : x / 16 < arr.length := by omega
        have hget : (arr.set (x / 16) (arr[x / 16]! ||| (1 <<< (x % 16))))[w]! =
            arr[w]! ||| (1 <<< (x % 16)) := by
          rw [hwx, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hxd]; rfl
        rw [hget, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ht1 : ∀ k, Nat.testBit 1 k = decide (k = 0) := fun k => by
          cases k with
          | zero => rfl
          | succ m => exact Nat.testBit_lt_two_pow (by
              calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega))
        rw [ht1]
        have hiff : w * 16 + b = x ↔ x % 16 = b := by omega
        by_cases hmb : x % 16 = b
        · simp [hiff.mpr hmb, hmb]
        · have hne : w * 16 + b ≠ x := fun h => hmb (hiff.mp h)
          by_cases hle : x % 16 ≤ b
          · have hnz : b - x % 16 ≠ 0 := by omega
            simp [hne, hle, hnz]
          · simp [hne, hle]
      · have hget : (arr.set (x / 16) (arr[x / 16]! ||| (1 <<< (x % 16))))[w]! = arr[w]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hwx),
            ← List.getElem!_eq_getElem?_getD]
        have hne : w * 16 + b ≠ x := fun h => hwx (by omega)
        rw [hget]; simp [hne]
    rw [hstep]
    by_cases hwx : w * 16 + b = x
    · simp [hwx]
    · simp [hwx]

/-- Discharges both `Stage1To4EarlyExit.masksFailed` (#2) and `PTOP.R2L.C.DynamicActiveMasksMatchPinned`:
`pool_v1_pair_forest_copy_active_row_masks_v1 = ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS)`. -/
theorem dynamic_active_masks_match_pinned
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (intoIter : StdVecIntoIterU16) :
    DynamicActiveMasksMatchPinned := by
  unfold DynamicActiveMasksMatchPinned
  obtain ⟨rows2, hrows2, hrows2_mem, _⟩ :=
    pool_v1_pair_forest_copy_active_rows_v1_spec platform contents reserve72
      sortTotal sortPerm dedupTotal dedupMem
  obtain ⟨items, hinto, hnext⟩ := intoIter
  obtain ⟨it0, hit0, hit0_items⟩ := hinto rows2
  have hlt : ∀ row ∈ rows2.val, row.val < 1024 := by
    intro row hrow
    exact forestActiveNatSet_lt row.val ((hrows2_mem row).mp hrow)
  obtain ⟨masksF, hloopF, hbitsF⟩ :=
    active_row_masks_loop_spec platform items hnext rows2.val it0
      (Array.repeat 64#usize 0#u16) hit0_items hlt
  have hrun : pool_v1_pair_forest_copy_active_row_masks_v1 = ok (.Ok masksF) := by
    unfold pool_v1_pair_forest_copy_active_row_masks_v1
    rw [hrows2]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hit0]; simp only [bind_ok]
    rw [hloopF]; simp only [bind_ok]
  rw [hrun]
  congr 2
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [array_64_len platform masksF, array_64_len platform aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS]
  · intro w hw1 hw2
    have hw64 : w < 64 := by rw [array_64_len platform masksF] at hw1; exact hw1
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 16
    · have hr : w * 16 + b < 1024 := by omega
      have h1 := hbitsF (w * 16 + b) hr
      rw [maskBitAt_repeat_zero platform (w * 16 + b) hr, Bool.false_or] at h1
      have hmem_eq : decide (∃ row ∈ rows2.val, row.val = w * 16 + b) =
          decide (w * 16 + b ∈ forestActiveNatSet) := by
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨row, hrow, heq⟩
          rw [← heq]; exact (hrows2_mem row).mp hrow
        · intro hmem
          let row : U16 := ⟨BitVec.ofNat 16 (w * 16 + b)⟩
          have hrow_val : row.val = w * 16 + b := by
            change (BitVec.ofNat 16 (w * 16 + b)).toNat = w * 16 + b
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          exact ⟨row, (hrows2_mem row).mpr (by rw [hrow_val]; exact hmem), hrow_val⟩
      rw [hmem_eq] at h1
      unfold maskBitAt at h1
      have hdiv : (w * 16 + b) / 16 = w := by omega
      have hmod : (w * 16 + b) % 16 = b := by omega
      rw [hdiv, hmod] at h1
      have hg1 : masksF.val[w]! = masksF.val[w]'hw1 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hw1]; rfl
      rw [hg1] at h1
      rw [h1]
      have hvalC : (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[w]'hw2).val =
          expectedMaskWords[w]! := by
        have hmap := congrArg (fun l => l[w]?) copy_active_row_masks_val_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hw2, Option.map_some] at hmap
        have hlenE : expectedMaskWords.length = 64 :=
          foldl_setMaskBit_len forestActiveNatSet (List.replicate 64 0) (by simp)
        rw [List.getElem!_eq_getElem?_getD, ← hmap]; rfl
      rw [hvalC]
      unfold expectedMaskWords
      rw [foldl_setMaskBit_bit forestActiveNatSet forestActiveNatSet_lt
        (List.replicate 64 0) (by simp) w b hw64 hb]
      have hrep : (List.replicate 64 0)[w]! = 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; simp [hw64]
      rw [hrep]
      simp
    · have hlt1 : (masksF.val[w]'hw1).val < 2 ^ b :=
        Nat.lt_of_lt_of_le (masksF.val[w]'hw1).bv.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[w]'hw2).val < 2 ^ b :=
        Nat.lt_of_lt_of_le (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[w]'hw2).bv.isLt
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

#print axioms dynamic_active_masks_match_pinned

end PTOP.R2L.Glue
