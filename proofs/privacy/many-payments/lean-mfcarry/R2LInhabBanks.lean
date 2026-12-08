import R2LInhabLate
import I3ArraySlice

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_copy_builder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

private theorem usize_wrap_add_val (_platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val + y.val < 2 ^ 32) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val :=
  PlatformWord.usize_wrapping_add_val x y h

private theorem usize_wrap_mul_val (_platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val * y.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul x y).val = x.val * y.val :=
  PlatformWord.usize_wrapping_mul_val x y h

private theorem usize_wrap_sub_val (x y : Usize) (h : y.val ≤ x.val) :
    (Std.Usize.wrapping_sub x y).val = x.val - y.val := by
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat]; exact h),
    UScalar.bv_toNat, UScalar.bv_toNat]

private theorem usize_div_ok (x y : Usize) (hy : 0 < y.val) :
    ∃ q, x / y = ok q ∧ q.val = x.val / y.val :=
  UScalar.div_spec (x := x) (y := y) (by omega)

private theorem usize_rem_ok (x y : Usize) (hy : 0 < y.val) :
    ∃ r, x % y = ok r ∧ r.val = x.val % y.val :=
  I2.spec_to_ok29 (UScalar.rem_spec (x := x) (y := y) (by omega))

private theorem vec_index_ok {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]!) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = some (v.val[i.val]'hi) := List.getElem?_eq_getElem hi
  rw [e]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]!) := by
  unfold Slice.index_usize
  have e : s[i]? = some (s.val[i.val]'hi) := by
    rw [Slice.getElem?_Usize_eq]
    exact List.getElem?_eq_getElem hi
  rw [e]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem vec_push_ok {α : Type} (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec α) (x : α) (hlen : v.val.length < 100000) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have := PlatformWord.usize_max_ge
    omega
  obtain ⟨v', hv', hv'_val⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec v x hlt)
  exact ⟨v', hv', hv'_val⟩

private theorem array_update_get {α : Type} [Inhabited α] {n : Usize}
    (a b : Array α n) (i : Usize) (x : α) (hi : i.val < n.val)
    (hupd : Array.update a i x = ok b) (k : Nat) :
    b[k]! = if k = i.val then x else a[k]! := by
  have hl : a.val.length = n.val := a.property
  obtain ⟨out, hout, houtset⟩ := I2.spec_to_ok29 (Array.update_spec a i x (by simp [hl, hi]))
  rw [hupd] at hout
  have hbo : b = out := Result.ok_injective hout
  subst hbo; subst houtset
  simp only [Array.getElem!_Nat_eq, Array.set_val_eq]
  by_cases hki : k = i.val
  · subst hki
    simp only [↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_self (by omega : i.val < a.val.length), Option.getD_some]
  · simp only [hki, ↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm hki)]

private theorem trace_cells_eq (platform : I1.PlatformWord64) :
    aspis_r0_writer_copies.TRACE_CELLS = ok 16384#usize := by
  unfold aspis_r0_writer_copies.TRACE_CELLS
  have h16 : (16#usize).val = 16 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  have h16384 : (16384#usize).val = 16384 := rfl
  have hmax : (16#usize).val * (1024#usize).val ≤ UScalar.max UScalarTy.Usize := by
    have := PlatformWord.uscalar_usize_max_ge; rw [h16, h1024]; omega
  obtain ⟨q, hq, hqv⟩ := I2.spec_to_ok29 (UScalar.mul_spec (x := 16#usize) (y := 1024#usize) hmax)
  have hqe : q = 16384#usize := by
    apply UScalar.eq_of_val_eq
    rw [hqv, h16, h1024, h16384]
  rw [hq, hqe]

/-- `copy_cell` always succeeds for `c < 16`, `r < 1024` when `pt.blocks` has 57 blocks,
and agrees with `pt.blocks` on the Poseidon2 rows `r < 912`. -/
theorem copy_cell_ok (platform : I1.PlatformWord64)
    (pt : Parts) (hblk : pt.blocks.val.length = 57)
    (c r : Usize) (hc : c.val < 16) (hr : r.val < 1024) :
    ∃ v, copy_cell pt c r = ok v ∧
      (r.val < 912 → v = (pt.blocks.val[r.val / 16]!)[(r.val % 16) * 16 + c.val]!) := by
  have h16 : (16#usize).val = 16 := rfl
  have h256 : (256#usize).val = 256 := rfl
  have h912 : (912#usize).val = 912 := rfl
  have h1008 : (1008#usize).val = 1008 := rfl
  have h1536 : (1536#usize).val = 1536 := rfl
  unfold copy_cell C1_COLS PATH_ROW0 AUX_ROW0
  have hclt : c < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hc)
  simp only [hclt, ↓reduceIte]
  by_cases hr912 : r.val < 912
  · have hrlt : r < 912#usize := (UScalar.lt_equiv _ _).mpr (by rw [h912]; exact hr912)
    obtain ⟨q, hq, hqv⟩ := usize_div_ok r 16#usize (by decide)
    obtain ⟨rem, hrem, hremv⟩ := usize_rem_ok r 16#usize (by decide)
    rw [h16] at hqv hremv
    have hq57 : q.val < pt.blocks.val.length := by omega
    have hmul : (Std.Usize.wrapping_mul rem 16#usize).val = rem.val * 16 := by
      have := usize_wrap_mul_val platform rem 16#usize (by rw [h16]; omega)
      rw [h16] at this; exact this
    have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul rem 16#usize) c).val =
        rem.val * 16 + c.val := by
      have := usize_wrap_add_val platform (Std.Usize.wrapping_mul rem 16#usize) c (by rw [hmul]; omega)
      rw [hmul] at this; exact this
    have hidx_lt : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul rem 16#usize) c).val < (256#usize).val := by
      rw [h256, hadd]; omega
    refine ⟨(pt.blocks.val[r.val / 16]!)[(r.val % 16) * 16 + c.val]!, ?_, fun _ => rfl⟩
    simp only [hrlt, ↓reduceIte, hq, bind_ok, vec_index_ok pt.blocks q hq57,
      hrem, lift, I2.idx_ok29 _ _ hidx_lt]
    rw [hqv, hadd, hremv]
  · have hrnlt : ¬ r < 912#usize := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h912] at this; omega
    simp only [hrnlt, ↓reduceIte]
    by_cases hr1008 : r.val < 1008
    · have hrlt2 : r < 1008#usize := (UScalar.lt_equiv _ _).mpr (by rw [h1008]; exact hr1008)
      have hsub : (Std.Usize.wrapping_sub r 912#usize).val = r.val - 912 := by
        have := usize_wrap_sub_val r 912#usize (by rw [h912]; omega)
        rw [h912] at this; exact this
      have hmul : (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 912#usize) 16#usize).val =
          (r.val - 912) * 16 := by
        have := usize_wrap_mul_val platform (Std.Usize.wrapping_sub r 912#usize) 16#usize (by rw [h16, hsub]; omega)
        rw [h16, hsub] at this; exact this
      have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 912#usize) 16#usize) c).val =
          (r.val - 912) * 16 + c.val := by
        have := usize_wrap_add_val platform (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 912#usize) 16#usize) c (by rw [hmul]; omega)
        rw [hmul] at this; exact this
      have hidx_lt : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 912#usize) 16#usize) c).val < (1536#usize).val := by
        rw [h1536, hadd]; omega
      refine ⟨pt.path[(r.val - 912) * 16 + c.val]!, ?_, fun h => absurd h hr912⟩
      simp only [hrlt2, ↓reduceIte, lift, bind_ok, I2.idx_ok29 pt.path _ hidx_lt, hadd]
    · have hrnlt2 : ¬ r < 1008#usize := by
        intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h1008] at this; omega
      have hsub : (Std.Usize.wrapping_sub r 1008#usize).val = r.val - 1008 := by
        have := usize_wrap_sub_val r 1008#usize (by rw [h1008]; omega)
        rw [h1008] at this; exact this
      have hmul : (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 1008#usize) 16#usize).val =
          (r.val - 1008) * 16 := by
        have := usize_wrap_mul_val platform (Std.Usize.wrapping_sub r 1008#usize) 16#usize (by rw [h16, hsub]; omega)
        rw [h16, hsub] at this; exact this
      have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 1008#usize) 16#usize) c).val =
          (r.val - 1008) * 16 + c.val := by
        have := usize_wrap_add_val platform (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 1008#usize) 16#usize) c (by rw [hmul]; omega)
        rw [hmul] at this; exact this
      have hidx_lt : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_sub r 1008#usize) 16#usize) c).val < (256#usize).val := by
        rw [h256, hadd]; omega
      refine ⟨pt.aux[(r.val - 1008) * 16 + c.val]!, ?_, fun h => absurd h hr912⟩
      simp only [hrnlt2, ↓reduceIte, lift, bind_ok, I2.idx_ok29 pt.aux _ hidx_lt, hadd]

/-- `merged_banks_loop` succeeds and populates disjoint `stable`/`late` banks matching `pt.blocks`. -/
theorem merged_banks_loop_ok (platform : I1.PlatformWord64)
    (pt : Parts) (hblk : pt.blocks.val.length = 57) :
    ∃ stable late,
      merged_banks_loop { start := 0#usize, «end» := 16384#usize } pt
        (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) = ok (stable, late) ∧
      (∀ j : Nat, j < 16384 →
        (544 ≤ j % 1024 ∧ j % 1024 < 864 →
          stable[j]! = 0#u32 ∧
          late[j]! = (pt.blocks.val[(j % 1024) / 16]!)[((j % 1024) % 16) * 16 + j / 1024]!) ∧
        (¬(544 ≤ j % 1024 ∧ j % 1024 < 864) →
          late[j]! = 0#u32 ∧
          (j % 1024 < 912 →
            stable[j]! = (pt.blocks.val[(j % 1024) / 16]!)[((j % 1024) % 16) * 16 + j / 1024]!))) := by
  have h16 : (16#usize).val = 16 := rfl
  have h256 : (256#usize).val = 256 := rfl
  have h544 : (544#usize).val = 544 := rfl
  have h864 : (864#usize).val = 864 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  have h16384 : (16384#usize).val = 16384 := rfl
  unfold merged_banks_loop
  obtain ⟨⟨stable, late⟩, hres, hpost⟩ := I2.loop_ok_inv30
    (fun st : (core.ops.range.Range Usize) × Parts × (Array U32 16384#usize) × (Array U32 16384#usize) =>
      merged_banks_loop.body st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun st => 16384 - st.1.start.val)
    (fun st => st.1.«end» = 16384#usize ∧ st.1.start.val ≤ 16384 ∧ st.2.1 = pt ∧
      ∀ j : Nat, j < st.1.start.val →
        (544 ≤ j % 1024 ∧ j % 1024 < 864 →
          st.2.2.1[j]! = 0#u32 ∧
          st.2.2.2[j]! = (pt.blocks.val[(j % 1024) / 16]!)[((j % 1024) % 16) * 16 + j / 1024]!) ∧
        (¬(544 ≤ j % 1024 ∧ j % 1024 < 864) →
          st.2.2.2[j]! = 0#u32 ∧
          (j % 1024 < 912 →
            st.2.2.1[j]! = (pt.blocks.val[(j % 1024) / 16]!)[((j % 1024) % 16) * 16 + j / 1024]!)))
    (fun res =>
      ∀ j : Nat, j < 16384 →
        (544 ≤ j % 1024 ∧ j % 1024 < 864 →
          res.1[j]! = 0#u32 ∧
          res.2[j]! = (pt.blocks.val[(j % 1024) / 16]!)[((j % 1024) % 16) * 16 + j / 1024]!) ∧
        (¬(544 ≤ j % 1024 ∧ j % 1024 < 864) →
          res.2[j]! = 0#u32 ∧
          (j % 1024 < 912 →
            res.1[j]! = (pt.blocks.val[(j % 1024) / 16]!)[((j % 1024) % 16) * 16 + j / 1024]!)))
    ({ start := 0#usize, «end» := 16384#usize }, pt,
      Array.repeat 16384#usize 0#u32, Array.repeat 16384#usize 0#u32)
    ⟨rfl, by simp, rfl, fun j hj => by simp at hj⟩ (by
      rintro ⟨iter, pt', st, lt⟩ ⟨hend, hle, hpt, hinv⟩
      dsimp only at hend hle hpt hinv
      subst pt'
      unfold merged_banks_loop.body
      have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
        have := PlatformWord.uscalar_usize_max_ge; omega
      by_cases hlt_nat : iter.start.val < 16384
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h16384]; exact hlt_nat
        have hnext : ∃ iter1 : core.ops.range.Range Usize,
            core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 16384#usize ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        obtain ⟨krem, hkrem, hkremv⟩ := usize_rem_ok iter.start 1024#usize (by decide)
        obtain ⟨kdiv, hkdiv, hkdivv⟩ := usize_div_ok iter.start 1024#usize (by decide)
        rw [h1024] at hkremv hkdivv
        have hlate_eq : late_row iter.start =
            ok (decide (544 ≤ iter.start.val % 1024 ∧ iter.start.val % 1024 < 864)) := by
          unfold late_row
          rw [hkrem, bind_ok]
          by_cases hlo : 544#usize ≤ krem
          · have hlo' : 544 ≤ iter.start.val % 1024 := by
              have := (UScalar.le_equiv _ _).mp hlo; rw [h544, hkremv] at this; exact this
            simp only [hlo, ↓reduceIte]
            by_cases hhi : krem < 864#usize
            · have hhi' : iter.start.val % 1024 < 864 := by
                have := (UScalar.lt_equiv _ _).mp hhi; rw [h864, hkremv] at this; exact this
              simp [hhi, hlo', hhi']
            · have hhi' : ¬ iter.start.val % 1024 < 864 := by
                intro hc; exact hhi ((UScalar.lt_equiv _ _).mpr (by rw [h864, hkremv]; exact hc))
              simp [hhi, hhi']
          · have hlo' : ¬ 544 ≤ iter.start.val % 1024 := by
              intro hc; exact hlo ((UScalar.le_equiv _ _).mpr (by rw [h544, hkremv]; exact hc))
            simp [hlo, hlo']
        by_cases hlate : 544 ≤ iter.start.val % 1024 ∧ iter.start.val % 1024 < 864
        · have hlate_t : late_row iter.start = ok true := by rw [hlate_eq, decide_eq_true hlate]
          obtain ⟨st1, hst1⟩ := I2.upd_ex29 st iter.start 0#u32 (by rw [h16384]; exact hlt_nat)
          obtain ⟨bidx, hbidx, hbidxv⟩ := usize_div_ok krem 16#usize (by decide)
          obtain ⟨rrem, hrrem, hrremv⟩ := usize_rem_ok krem 16#usize (by decide)
          rw [h16] at hbidxv hrremv
          have hbidx57 : bidx.val < pt.blocks.val.length := by omega
          have hmul : (Std.Usize.wrapping_mul rrem 16#usize).val = rrem.val * 16 := by
            have := usize_wrap_mul_val platform rrem 16#usize (by rw [h16]; omega)
            rw [h16] at this; exact this
          have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul rrem 16#usize) kdiv).val =
              rrem.val * 16 + kdiv.val := by
            have := usize_wrap_add_val platform (Std.Usize.wrapping_mul rrem 16#usize) kdiv (by rw [hmul]; omega)
            rw [hmul] at this; exact this
          have hidx_lt : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul rrem 16#usize) kdiv).val < (256#usize).val := by
            rw [h256, hadd]; omega
          let lval : U32 := (pt.blocks.val[bidx.val]!)[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul rrem 16#usize) kdiv).val]!
          obtain ⟨lt1, hlt1⟩ := I2.upd_ex29 lt iter.start lval (by rw [h16384]; exact hlt_nat)
          refine ⟨.cont (iter1, pt, st1, lt1), ?_, ⟨hend1, by rw [hstart1]; omega, rfl, ?_⟩,
            by dsimp only; omega⟩
          · have hlt1' := hlt1
            simp only [lval, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem hbidx57, Option.getD_some, hadd] at hlt1'
            have hmod_sz : (rrem.val * 16 + kdiv.val) % Usize.size = rrem.val * 16 + kdiv.val :=
              Nat.mod_eq_of_lt (by
                have hsz := PlatformWord.usize_size_ge
                omega)
            simp [hnext_eq, hlate_t, hst1, hkrem, hbidx,
              alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
              List.getElem?_eq_getElem hbidx57, hrrem, lift, hkdiv,
              I2.idx_ok29 _ _ hidx_lt, hmod_sz, hlt1']
          · intro j hj
            have hst_j := array_update_get st st1 iter.start 0#u32 (by rw [h16384]; exact hlt_nat) hst1 j
            have hlt_j := array_update_get lt lt1 iter.start lval (by rw [h16384]; exact hlt_nat) hlt1 j
            by_cases hjeq : j = iter.start.val
            · subst hjeq
              rw [hst_j, hlt_j]; simp only [↓reduceIte]
              refine ⟨fun _ => ⟨trivial, ?_⟩, fun h => absurd hlate h⟩
              simp only [lval, hbidxv, hkremv, hadd, hrremv, hkdivv]
            · rw [hst_j, hlt_j]; simp only [hjeq, ↓reduceIte]
              exact hinv j (by rw [hstart1] at hj; omega)
        · have hlate_f : late_row iter.start = ok false := by rw [hlate_eq, decide_eq_false hlate]
          obtain ⟨cval, hcval, hcval_eq⟩ :=
            copy_cell_ok platform pt hblk kdiv krem (by omega) (by omega)
          obtain ⟨st1, hst1⟩ := I2.upd_ex29 st iter.start cval (by rw [h16384]; exact hlt_nat)
          obtain ⟨lt1, hlt1⟩ := I2.upd_ex29 lt iter.start 0#u32 (by rw [h16384]; exact hlt_nat)
          refine ⟨.cont (iter1, pt, st1, lt1), ?_, ⟨hend1, by rw [hstart1]; omega, rfl, ?_⟩,
            by dsimp only; omega⟩
          · rw [hnext_eq, bind_ok]
            simp [hlate_f, hkdiv, hkrem, hcval, hst1, hlt1]
          · intro j hj
            have hst_j := array_update_get st st1 iter.start cval (by rw [h16384]; exact hlt_nat) hst1 j
            have hlt_j := array_update_get lt lt1 iter.start 0#u32 (by rw [h16384]; exact hlt_nat) hlt1 j
            by_cases hjeq : j = iter.start.val
            · subst hjeq
              rw [hst_j, hlt_j]; simp only [↓reduceIte]
              refine ⟨fun h => absurd h hlate, fun _ => ⟨trivial, fun h912 => ?_⟩⟩
              have := hcval_eq (by omega)
              rw [hkremv, hkdivv] at this
              exact this
            · rw [hst_j, hlt_j]; simp only [hjeq, ↓reduceIte]
              exact hinv j (by rw [hstart1] at hj; omega)
      · have heq : iter.start.val = 16384 := by omega
        have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h16384]; omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, hnlt]
        refine ⟨.done (st, lt), ?_, fun j hj => hinv j (by omega)⟩
        rw [hnext, bind_ok]; simp)
  exact ⟨stable, late, hres, hpost⟩

/-- `merge_check` returns `ok true` whenever `stable` and `late` have disjoint supports. -/
theorem merge_check_ok (platform : I1.PlatformWord64)
    (stable late : Array U32 16384#usize)
    (hdisj : ∀ j : Nat, j < 16384 →
      (544 ≤ j % 1024 ∧ j % 1024 < 864 → stable[j]! = 0#u32) ∧
      (¬(544 ≤ j % 1024 ∧ j % 1024 < 864) → late[j]! = 0#u32)) :
    aspis_r0_writer_copies.merge_check stable late = ok true := by
  have h544 : (544#usize).val = 544 := rfl
  have h864 : (864#usize).val = 864 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  have h16384 : (16384#usize).val = 16384 := rfl
  unfold aspis_r0_writer_copies.merge_check aspis_r0_writer_copies.merge_check_loop
  obtain ⟨res, hres, htrue⟩ := I2.loop_ok_inv30
    (fun st : Bool × Usize =>
      aspis_r0_writer_copies.merge_check_loop.body stable late st.1 st.2)
    (fun st => 16384 - st.2.val)
    (fun st => st.1 = true ∧ st.2.val ≤ 16384)
    (fun r => r = true)
    (true, 0#usize) ⟨rfl, by simp⟩ (by
      rintro ⟨ok1, i⟩ ⟨hok, hle⟩
      dsimp only at hok hle
      subst hok
      unfold aspis_r0_writer_copies.merge_check_loop.body
      rw [trace_cells_eq platform, bind_ok]
      by_cases hlt_nat : i.val < 16384
      · have hlt : i < 16384#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16384]; exact hlt_nat)
        obtain ⟨row, hrow, hrowv⟩ := usize_rem_ok i 1024#usize (by decide)
        rw [h1024] at hrowv
        have hadd : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_wrap_add_val platform i 1#usize (by have : (1#usize).val = 1 := rfl; omega)
        refine ⟨.cont (true, Std.Usize.wrapping_add i 1#usize), ?_,
          ⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
        simp only [hlt, ↓reduceIte, hrow, bind_ok]
        by_cases hge544 : row ≥ 544#usize
        · simp only [hge544, ↓reduceIte]
          have hge544' : 544 ≤ i.val % 1024 := by
            have := (UScalar.le_equiv _ _).mp hge544; rw [h544, hrowv] at this; exact this
          by_cases hlt864 : row < 864#usize
          · have hlt864' : i.val % 1024 < 864 := by
              have := (UScalar.lt_equiv _ _).mp hlt864; rw [h864, hrowv] at this; exact this
            have h0 : stable[i.val]! = 0#u32 := (hdisj i.val hlt_nat).1 ⟨hge544', hlt864'⟩
            simp only [hlt864, ↓reduceIte, I2.idx_ok29 stable i (by rw [h16384]; exact hlt_nat),
              bind_ok, h0, bne_self_eq_false, Bool.false_eq_true, lift]
          · have hge864' : ¬(544 ≤ i.val % 1024 ∧ i.val % 1024 < 864) := by
              intro ⟨_, h⟩; exact hlt864 ((UScalar.lt_equiv _ _).mpr (by rw [h864, hrowv]; exact h))
            have h0 : late[i.val]! = 0#u32 := (hdisj i.val hlt_nat).2 hge864'
            simp only [hlt864, ↓reduceIte, I2.idx_ok29 late i (by rw [h16384]; exact hlt_nat),
              bind_ok, h0, bne_self_eq_false, Bool.false_eq_true, lift]
        · have hlt544' : ¬(544 ≤ i.val % 1024 ∧ i.val % 1024 < 864) := by
            intro ⟨h, _⟩; exact hge544 ((UScalar.le_equiv _ _).mpr (by rw [h544, hrowv]; exact h))
          have h0 : late[i.val]! = 0#u32 := (hdisj i.val hlt_nat).2 hlt544'
          simp only [hge544, ↓reduceIte, I2.idx_ok29 late i (by rw [h16384]; exact hlt_nat),
            bind_ok, h0, bne_self_eq_false, Bool.false_eq_true, lift]
      · have hnlt : ¬ i < 16384#usize := by
          intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h16384] at this; omega
        refine ⟨.done true, ?_, rfl⟩
        simp only [hnlt, ↓reduceIte])
  rw [hres, htrue]

/-- `merge_copy` always succeeds on any `stable`, `late` arrays. -/
theorem merge_copy_ok (platform : I1.PlatformWord64)
    (stable late : Array U32 16384#usize) :
    ∃ merged, aspis_r0_writer_copies.merge_copy stable late = ok merged := by
  have h16384 : (16384#usize).val = 16384 := rfl
  unfold aspis_r0_writer_copies.merge_copy aspis_r0_writer_copies.merge_copy_loop
  obtain ⟨merged, hmerged, _⟩ := I2.loop_ok_inv30
    (fun st : (Array U32 16384#usize) × Usize =>
      aspis_r0_writer_copies.merge_copy_loop.body stable late st.1 st.2)
    (fun st => 16384 - st.2.val)
    (fun st => st.2.val ≤ 16384)
    (fun _ => True)
    (Array.repeat 16384#usize 0#u32, 0#usize) (by simp) (by
      rintro ⟨out, i⟩ hle
      dsimp only at hle
      unfold aspis_r0_writer_copies.merge_copy_loop.body
      rw [trace_cells_eq platform, bind_ok]
      by_cases hlt_nat : i.val < 16384
      · have hlt : i < 16384#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16384]; exact hlt_nat)
        obtain ⟨row, hrow, _⟩ := usize_rem_ok i 1024#usize (by decide)
        have hadd : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
          usize_wrap_add_val platform i 1#usize (by have : (1#usize).val = 1 := rfl; omega)
        by_cases hge544 : row ≥ 544#usize
        · by_cases hlt864 : row < 864#usize
          · obtain ⟨out1, hout1⟩ := I2.upd_ex29 out i (late[i.val]!) (by rw [h16384]; exact hlt_nat)
            refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_,
              by dsimp only; omega, by dsimp only; omega⟩
            simp only [hlt, ↓reduceIte, hrow, bind_ok, hge544, hlt864,
              I2.idx_ok29 late i (by rw [h16384]; exact hlt_nat), hout1, lift]
          · obtain ⟨out1, hout1⟩ := I2.upd_ex29 out i (stable[i.val]!) (by rw [h16384]; exact hlt_nat)
            refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_,
              by dsimp only; omega, by dsimp only; omega⟩
            simp only [hlt, ↓reduceIte, hrow, bind_ok, hge544, hlt864,
              I2.idx_ok29 stable i (by rw [h16384]; exact hlt_nat), hout1, lift]
        · obtain ⟨out1, hout1⟩ := I2.upd_ex29 out i (stable[i.val]!) (by rw [h16384]; exact hlt_nat)
          refine ⟨.cont (out1, Std.Usize.wrapping_add i 1#usize), ?_,
            by dsimp only; omega, by dsimp only; omega⟩
          simp only [hlt, ↓reduceIte, hrow, bind_ok, hge544,
            I2.idx_ok29 stable i (by rw [h16384]; exact hlt_nat), hout1, lift]
      · have hnlt : ¬ i < 16384#usize := by
          intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h16384] at this; omega
        refine ⟨.done out, ?_, trivial⟩
        simp only [hnlt, ↓reduceIte])
  exact ⟨merged, hmerged⟩

/-- `columns` always succeeds and maps `cols[c][r] = flat[c * 1024 + r]`. -/
theorem columns_ok (platform : I1.PlatformWord64) (flat : Array U32 16384#usize) :
    ∃ cols, columns flat = ok cols ∧
      ∀ c : Nat, c < 16 → (cols[c]!).val.length = 1024 ∧
        ∀ r : Nat, r < 1024 → (cols[c]!).val[r]! = flat[c * 1024 + r]! := by
  have h16 : (16#usize).val = 16 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  have h16384 : (16384#usize).val = 16384 := rfl
  unfold columns
  have hspec := core.array.from_fn.spec_getElem! 16#usize
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
    (inv := fun _ st => st = flat)
    (post := fun c v => v.val.length = 1024 ∧ ∀ r : Nat, r < 1024 → v.val[r]! = flat[c * 1024 + r]!)
    flat rfl (by
      intro i st hi hst
      subst st
      rw [h16] at hi
      dsimp only [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
        columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut]
      have hlo : (Std.Usize.wrapping_mul i 1024#usize).val = i.val * 1024 := by
        have := usize_wrap_mul_val platform i 1024#usize (by rw [h1024]; omega)
        rw [h1024] at this; exact this
      have hadd1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        have h1 : (1#usize).val = 1 := rfl
        have := usize_wrap_add_val platform i 1#usize (by rw [h1]; omega)
        rw [h1] at this; exact this
      have hhi : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add i 1#usize) 1024#usize).val =
          (i.val + 1) * 1024 := by
        have := usize_wrap_mul_val platform (Std.Usize.wrapping_add i 1#usize) 1024#usize (by rw [h1024, hadd1]; omega)
        rw [h1024, hadd1] at this; exact this
      have hflat_len : flat.length = 16384 := by rw [Array.length, flat.property, h16384]
      obtain ⟨sl, hsl, hsl_val⟩ := I3.array_slice_total flat
        (Std.Usize.wrapping_mul i 1024#usize)
        (Std.Usize.wrapping_mul (Std.Usize.wrapping_add i 1#usize) 1024#usize)
        (by omega) (by omega)
      have hsl_len : sl.val.length = 1024 := by
        rw [hsl_val]
        unfold List.slice
        simp only [List.length_take, List.length_drop, flat.property, h16384, hlo, hhi]
        omega
      have hsl_len_u : (Slice.len sl).val = 1024 := by
        simpa [Slice.len, Slice.length] using hsl_len
      have hloop : ∃ col,
          columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop
            sl (alloc.vec.Vec.with_capacity aspis_core.field.M31 (Slice.len sl)) 0#usize = ok col ∧
          col.val.length = 1024 ∧
          ∀ r : Nat, r < 1024 → col.val[r]! = flat[i.val * 1024 + r]! := by
        unfold columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop
        exact I2.loop_ok_inv30
          (fun st : (alloc.vec.Vec aspis_core.field.M31) × Usize =>
            columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body
              sl st.1 st.2)
          (fun st => 1024 - st.2.val)
          (fun st => st.2.val ≤ 1024 ∧ st.1.val.length = st.2.val ∧
            ∀ r : Nat, r < st.2.val → st.1.val[r]! = flat[i.val * 1024 + r]!)
          (fun col => col.val.length = 1024 ∧
            ∀ r : Nat, r < 1024 → col.val[r]! = flat[i.val * 1024 + r]!)
          (alloc.vec.Vec.with_capacity aspis_core.field.M31 (Slice.len sl), 0#usize)
          ⟨by simp, by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new], fun r hr => by simp at hr⟩ (by
            rintro ⟨col, r⟩ ⟨hle, hlen, hcol⟩
            dsimp only at hle hlen hcol
            unfold columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body
            by_cases hlt_nat : r.val < 1024
            · have hlt : r < Slice.len sl := (UScalar.lt_equiv _ _).mpr (by rw [hsl_len_u]; exact hlt_nat)
              obtain ⟨col1, hpush, hpush_val⟩ := vec_push_ok platform col (sl.val[r.val]!) (by omega)
              have hr1 : (Std.Usize.wrapping_add r 1#usize).val = r.val + 1 :=
                usize_wrap_add_val platform r 1#usize (by have : (1#usize).val = 1 := rfl; omega)
              refine ⟨.cont (col1, Std.Usize.wrapping_add r 1#usize), ?_,
                ⟨by dsimp only; omega, by dsimp only; rw [hpush_val, List.length_append]; simp [hlen, hr1], ?_⟩,
                by dsimp only; omega⟩
              · simp only [hlt, ↓reduceIte, slice_index_ok sl r (by omega), bind_ok, hpush, lift]
              · intro k hk
                dsimp only at hk
                rw [hpush_val]
                by_cases hkr : k < r.val
                · simp only [List.getElem!_eq_getElem?_getD,
                    List.getElem?_append_left (by omega : k < col.val.length)]
                  rw [← List.getElem!_eq_getElem?_getD]
                  exact hcol k hkr
                · have hkeq : k = r.val := by omega
                  subst hkeq
                  simp only [List.getElem!_eq_getElem?_getD,
                    List.getElem?_append_right (by omega : col.val.length ≤ r.val),
                    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  rw [hsl_val]
                  unfold List.slice
                  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hlo,
                    ← List.getElem!_eq_getElem?_getD, ← Array.getElem!_Nat_eq]
            · have heq : r.val = 1024 := by omega
              have hnlt : ¬ r < Slice.len sl := by
                intro h; have := (UScalar.lt_equiv _ _).mp h; rw [hsl_len_u] at this; omega
              refine ⟨.done col, ?_, ⟨by omega, fun k hk => hcol k (by omega)⟩⟩
              simp only [hnlt, ↓reduceIte])
      obtain ⟨col, hcol_eq, hcol_len, hcol_get⟩ := hloop
      simp only [lift, bind_ok, hsl, hcol_eq, WP.spec_ok]
      exact ⟨⟨hcol_len, hcol_get⟩, rfl⟩)
  obtain ⟨cols, hcols, hcols_get⟩ := I2.spec_to_ok29 hspec
  exact ⟨cols, hcols, fun c hc => hcols_get c (by rw [h16]; exact hc)⟩

/-- Step 15: `CopyRecords.banks` returns `ok (some banks)` whenever `parts self.w self.p = ok pt`
with `pt.blocks.val.length = 57`, and its `stable`/`late` columns match `pt.blocks`. -/
theorem copy_records_banks_ok (platform : I1.PlatformWord64)
    (self : CopyRecords) (pt : Parts)
    (hparts : parts self.w self.p = ok pt) (hblk : pt.blocks.val.length = 57) :
    ∃ banks, CopyRecords.banks self = ok (some banks) ∧
      (∀ c : Nat, c < 16 → (banks.stable[c]!).val.length = 1024 ∧ (banks.late[c]!).val.length = 1024) ∧
      (∀ block : Nat, block < 57 → ∀ r : Nat, r < 16 → ∀ c : Nat, c < 16 →
        (if 34 ≤ block ∧ block < 54 then (banks.late[c]!).val[block * 16 + r]!
         else (banks.stable[c]!).val[block * 16 + r]!) =
        (pt.blocks.val[block]!)[r * 16 + c]!) := by
  obtain ⟨stable, late, hloop, hcells⟩ := merged_banks_loop_ok platform pt hblk
  have hchk : aspis_r0_writer_copies.merge_check stable late = ok true :=
    merge_check_ok platform stable late (fun j hj => ⟨fun h => ((hcells j hj).1 h).1, fun h => ((hcells j hj).2 h).1⟩)
  obtain ⟨merged, hmerged⟩ := merge_copy_ok platform stable late
  obtain ⟨cst, hcst, hcst_get⟩ := columns_ok platform stable
  obtain ⟨clt, hclt, hclt_get⟩ := columns_ok platform late
  obtain ⟨cmg, hcmg, _⟩ := columns_ok platform merged
  refine ⟨{ stable := cst, late := clt, merged := cmg }, ?_,
    fun c hc => ⟨(hcst_get c hc).1, (hclt_get c hc).1⟩, ?_⟩
  · unfold CopyRecords.banks merged_banks
    rw [hparts, bind_ok, trace_cells_eq platform, bind_ok, hloop, bind_ok]
    simp [hchk, hmerged, hcst, hclt, hcmg]
  · intro block hblock r hr c hc
    have hidx : c * 1024 + (block * 16 + r) < 16384 := by omega
    have hmod : (c * 1024 + (block * 16 + r)) % 1024 = block * 16 + r := by omega
    have hdiv : (c * 1024 + (block * 16 + r)) / 1024 = c := by omega
    have hbdiv : (block * 16 + r) / 16 = block := by omega
    have hbrem : (block * 16 + r) % 16 = r := by omega
    by_cases hlate : 34 ≤ block ∧ block < 54
    · simp only [hlate, ↓reduceIte]
      rw [(hclt_get c hc).2 (block * 16 + r) (by omega)]
      have := ((hcells _ hidx).1 (by omega)).2
      rw [hmod, hdiv, hbdiv, hbrem] at this
      exact this
    · simp only [hlate, ↓reduceIte]
      rw [(hcst_get c hc).2 (block * 16 + r) (by omega)]
      have := ((hcells _ hidx).2 (by omega)).2 (by omega)
      rw [hmod, hdiv, hbdiv, hbrem] at this
      exact this

/-- Variant of `copy_records_banks_ok` that also records `banks.merged` column lengths (1024). -/
theorem copy_records_banks_ok_full (platform : I1.PlatformWord64)
    (self : CopyRecords) (pt : Parts)
    (hparts : parts self.w self.p = ok pt) (hblk : pt.blocks.val.length = 57) :
    ∃ banks, CopyRecords.banks self = ok (some banks) ∧
      (∀ c : Nat, c < 16 → (banks.stable[c]!).val.length = 1024 ∧ (banks.late[c]!).val.length = 1024) ∧
      (∀ c : Nat, c < 16 → (banks.merged[c]!).val.length = 1024) ∧
      (∀ block : Nat, block < 57 → ∀ r : Nat, r < 16 → ∀ c : Nat, c < 16 →
        (if 34 ≤ block ∧ block < 54 then (banks.late[c]!).val[block * 16 + r]!
         else (banks.stable[c]!).val[block * 16 + r]!) =
        (pt.blocks.val[block]!)[r * 16 + c]!) := by
  obtain ⟨stable, late, hloop, hcells⟩ := merged_banks_loop_ok platform pt hblk
  have hchk : aspis_r0_writer_copies.merge_check stable late = ok true :=
    merge_check_ok platform stable late (fun j hj => ⟨fun h => ((hcells j hj).1 h).1, fun h => ((hcells j hj).2 h).1⟩)
  obtain ⟨merged, hmerged⟩ := merge_copy_ok platform stable late
  obtain ⟨cst, hcst, hcst_get⟩ := columns_ok platform stable
  obtain ⟨clt, hclt, hclt_get⟩ := columns_ok platform late
  obtain ⟨cmg, hcmg, hcmg_get⟩ := columns_ok platform merged
  refine ⟨{ stable := cst, late := clt, merged := cmg }, ?_,
    fun c hc => ⟨(hcst_get c hc).1, (hclt_get c hc).1⟩,
    fun c hc => (hcmg_get c hc).1, ?_⟩
  · unfold CopyRecords.banks merged_banks
    rw [hparts, bind_ok, trace_cells_eq platform, bind_ok, hloop, bind_ok]
    simp [hchk, hmerged, hcst, hclt, hcmg]
  · intro block hblock r hr c hc
    have hidx : c * 1024 + (block * 16 + r) < 16384 := by omega
    have hmod : (c * 1024 + (block * 16 + r)) % 1024 = block * 16 + r := by omega
    have hdiv : (c * 1024 + (block * 16 + r)) / 1024 = c := by omega
    have hbdiv : (block * 16 + r) / 16 = block := by omega
    have hbrem : (block * 16 + r) % 16 = r := by omega
    by_cases hlate : 34 ≤ block ∧ block < 54
    · simp only [hlate, ↓reduceIte]
      rw [(hclt_get c hc).2 (block * 16 + r) (by omega)]
      have := ((hcells _ hidx).1 (by omega)).2
      rw [hmod, hdiv, hbdiv, hbrem] at this
      exact this
    · simp only [hlate, ↓reduceIte]
      rw [(hcst_get c hc).2 (block * 16 + r) (by omega)]
      have := ((hcells _ hidx).2 (by omega)).2 (by omega)
      rw [hmod, hdiv, hbdiv, hbrem] at this
      exact this

#print axioms copy_cell_ok
#print axioms merged_banks_loop_ok
#print axioms merge_check_ok
#print axioms merge_copy_ok
#print axioms columns_ok
#print axioms copy_records_banks_ok
end PTOP.R2L.Inhab
