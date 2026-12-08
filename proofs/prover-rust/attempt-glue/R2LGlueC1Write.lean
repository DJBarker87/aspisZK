import R2LGlueC1Coeffs
import R2LGlueModelColsB
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited host_semantic.Column :=
  ⟨.Base (Array.repeat 1024#usize aspis_core.field.M31.ZERO)⟩

/-! ## 1. `build_with_material.closure` (`from_fn 26#usize`), `first_columns`, `write_c1_columns` -/

private theorem clone_vec_m31_id (v : alloc.vec.Vec aspis_core.field.M31) :
    alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v = ok v := by
  unfold alloc.vec.CloneVec.clone
  have hsp : Slice.clone aspis_core.field.M31.Insts.CoreCloneClone.clone v.slice
      ⦃ s' => v.slice = s' ⦄ := Slice.clone_spec (fun _ _ => rfl)
  obtain ⟨s', hs', heq⟩ := I2.spec_to_ok29 hsp
  simp [hs', ← heq]

theorem build_with_material_c1_eq {H T1 : Type}
    (dg : aspis_core.digest.Digest32 H) (cm : host_semantic.Commitments T1)
    (_platform : I1.PlatformWord64)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg cm)
      (noised, mask_only) = ok c1) :
    (∀ l, l < 16 → c1.val[l]! = noised.c1.val[l]!) ∧
    (∀ l, 16 ≤ l → l < 26 → c1.val[l]! = mask_only.val[l - 16]!) := by
  have h16v : (16#usize).val = 16 := rfl
  have h10v : (10#usize).val = 10 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have hnc_len : noised.c1.val.length = 16 := by simp [h16v]
  have hmo_len : mask_only.val.length = 10 := by simp [h10v]
  have hspec := core.array.from_fn.spec_getElem! 26#usize
    (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg cm)
    (inv := fun _ st => st = (noised, mask_only))
    (post := fun j v => v = if j < 16 then noised.c1.val[j]! else mask_only.val[j - 16]!)
    (noised, mask_only) rfl (by
      intro i st hi hst
      subst hst
      have hi' : i.val < 26 := by omega
      simp only [host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut]
      by_cases hlt : i.val < 16
      · have hlt' : i < 16#usize := by change i.val < (16#usize).val; omega
        have hidx : Array.index_usize noised.c1 i = ok noised.c1.val[i.val]! := by
          obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec noised.c1 i (by change i.val < noised.c1.val.length; omega))
          rw [hx, hxv, getElem!_pos noised.c1.val i.val (by omega)]
        simp [hlt', hlt, hidx, clone_vec_m31_id, bind_ok, WP.spec_ok]
      · have hnot : ¬ (i < 16#usize) := by change ¬ (i.val < (16#usize).val); omega
        have hsub : (Usize.wrapping_sub i 16#usize).val = i.val - 16 := by
          have := PlatformWord.usize_wrapping_sub_val i 16#usize (by omega)
          rwa [h16v] at this
        have hidx : Array.index_usize mask_only (Usize.wrapping_sub i 16#usize) = ok mask_only.val[i.val - 16]! := by
          obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec mask_only (Usize.wrapping_sub i 16#usize)
            (by change (Usize.wrapping_sub i 16#usize).val < mask_only.val.length; omega))
          rw [hx, hxv]; congr 1
          rw [← getElem!_pos mask_only.val _ (by omega), hsub]
        simp [hnot, hlt, lift, hidx, clone_vec_m31_id, bind_ok, WP.spec_ok])
  obtain ⟨c1', hc1', hget⟩ := I2.spec_to_ok29 hspec
  have heq : c1' = c1 := Result.ok_injective (hc1'.symm.trans h)
  subst heq
  refine ⟨fun l hl => ?_, fun l hl1 hl2 => ?_⟩
  · have := hget l (by omega)
    simpa [Array.getElem!_Nat_eq, hl] using this
  · have := hget l (by omega)
    have hnot : ¬ (l < 16) := by omega
    simpa [Array.getElem!_Nat_eq, hnot] using this

/-- New Rust stdlib contract for `core::array::TryFromSharedArraySlice::try_from`:
converting a slice of length `n` into an `Array T n` preserves its underlying list.
Passed as an explicit hypothesis, never adopted as an axiom. -/
def StdTryFromSliceArrayRow : Prop :=
  ∀ {T : Type} (n : Usize) (s : Slice T) (a : Array T n),
    core.array.TryFromSharedArraySlice.try_from n s = ok (.Ok a) → a.val = s.val

private theorem as_rows_val (htry_arr : StdTryFromSliceArrayRow)
    (v : alloc.vec.Vec aspis_core.field.M31) (a : Array aspis_core.field.M31 1024#usize)
    (h : host_semantic.as_rows v = ok a) : a.val = v.val := by
  unfold host_semantic.as_rows at h
  obtain ⟨r, htry, hunw⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err _ => simp [core.result.Result.unwrap] at hunw
  | Ok a' =>
    simp only [core.result.Result.unwrap, Result.ok.injEq] at hunw
    subst hunw
    exact (htry_arr 1024#usize (alloc.vec.Vec.deref v) a' htry).trans
      (by simp only [alloc.vec.Vec.deref, Slice.from_val])

theorem first_columns_eq (_platform : I1.PlatformWord64)
    (htry_arr : StdTryFromSliceArrayRow)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (first : Array host_semantic.Column 27#usize)
    (hf : host_semantic.first_columns c1 d_arr = ok first) :
    (∀ l, l < 26 → ∃ a : Array aspis_core.field.M31 1024#usize,
      first.val[l]! = .Base a ∧ a.val = (c1.val[l]!).val) ∧
    first.val[26]! = .Extension d_arr := by
  have h26v : (26#usize).val = 26 := rfl
  have hlen : c1.val.length = 26 := by simp [h26v]
  have hget_ok : ∀ (k : Usize) (hk : k.val < 26)
      (f : Array aspis_core.field.M31 1024#usize → Result (Array host_semantic.Column 27#usize)),
      (do let v ← Array.index_usize c1 k; let a ← host_semantic.as_rows v; f a) = ok first →
      ∃ a : Array aspis_core.field.M31 1024#usize, a.val = (c1.val[k.val]!).val ∧ f a = ok first := by
    intro k hk f hdo
    obtain ⟨x, hx, hxv⟩ := I2.spec_to_ok29 (Array.index_usize_spec c1 k (by change k.val < c1.val.length; omega))
    have hidx : Array.index_usize c1 k = ok c1.val[k.val]! := by
      rw [hx, hxv, getElem!_pos c1.val k.val (by omega)]
    rw [hidx, bind_ok] at hdo
    obtain ⟨a, har, hf'⟩ := I1.bind_returns _ _ _ hdo
    exact ⟨a, as_rows_val htry_arr c1.val[k.val]! a har, hf'⟩
  unfold host_semantic.first_columns at hf
  obtain ⟨a0, ha0, hf⟩ := hget_ok 0#usize (by show 0 < 26; decide) _ hf
  obtain ⟨a1, ha1, hf⟩ := hget_ok 1#usize (by show 1 < 26; decide) _ hf
  obtain ⟨a2, ha2, hf⟩ := hget_ok 2#usize (by show 2 < 26; decide) _ hf
  obtain ⟨a3, ha3, hf⟩ := hget_ok 3#usize (by show 3 < 26; decide) _ hf
  obtain ⟨a4, ha4, hf⟩ := hget_ok 4#usize (by show 4 < 26; decide) _ hf
  obtain ⟨a5, ha5, hf⟩ := hget_ok 5#usize (by show 5 < 26; decide) _ hf
  obtain ⟨a6, ha6, hf⟩ := hget_ok 6#usize (by show 6 < 26; decide) _ hf
  obtain ⟨a7, ha7, hf⟩ := hget_ok 7#usize (by show 7 < 26; decide) _ hf
  obtain ⟨a8, ha8, hf⟩ := hget_ok 8#usize (by show 8 < 26; decide) _ hf
  obtain ⟨a9, ha9, hf⟩ := hget_ok 9#usize (by show 9 < 26; decide) _ hf
  obtain ⟨a10, ha10, hf⟩ := hget_ok 10#usize (by show 10 < 26; decide) _ hf
  obtain ⟨a11, ha11, hf⟩ := hget_ok 11#usize (by show 11 < 26; decide) _ hf
  obtain ⟨a12, ha12, hf⟩ := hget_ok 12#usize (by show 12 < 26; decide) _ hf
  obtain ⟨a13, ha13, hf⟩ := hget_ok 13#usize (by show 13 < 26; decide) _ hf
  obtain ⟨a14, ha14, hf⟩ := hget_ok 14#usize (by show 14 < 26; decide) _ hf
  obtain ⟨a15, ha15, hf⟩ := hget_ok 15#usize (by show 15 < 26; decide) _ hf
  obtain ⟨a16, ha16, hf⟩ := hget_ok 16#usize (by show 16 < 26; decide) _ hf
  obtain ⟨a17, ha17, hf⟩ := hget_ok 17#usize (by show 17 < 26; decide) _ hf
  obtain ⟨a18, ha18, hf⟩ := hget_ok 18#usize (by show 18 < 26; decide) _ hf
  obtain ⟨a19, ha19, hf⟩ := hget_ok 19#usize (by show 19 < 26; decide) _ hf
  obtain ⟨a20, ha20, hf⟩ := hget_ok 20#usize (by show 20 < 26; decide) _ hf
  obtain ⟨a21, ha21, hf⟩ := hget_ok 21#usize (by show 21 < 26; decide) _ hf
  obtain ⟨a22, ha22, hf⟩ := hget_ok 22#usize (by show 22 < 26; decide) _ hf
  obtain ⟨a23, ha23, hf⟩ := hget_ok 23#usize (by show 23 < 26; decide) _ hf
  obtain ⟨a24, ha24, hf⟩ := hget_ok 24#usize (by show 24 < 26; decide) _ hf
  obtain ⟨a25, ha25, hf⟩ := hget_ok 25#usize (by show 25 < 26; decide) _ hf
  have hfeq := Result.ok_injective hf
  subst hfeq
  simp only [UScalar.val] at ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 ha16 ha17 ha18 ha19 ha20 ha21 ha22 ha23 ha24 ha25
  refine ⟨fun l hl => ?_, rfl⟩
  · match l, hl with
    | 0, _ => exact ⟨a0, rfl, ha0⟩
    | 1, _ => exact ⟨a1, rfl, ha1⟩
    | 2, _ => exact ⟨a2, rfl, ha2⟩
    | 3, _ => exact ⟨a3, rfl, ha3⟩
    | 4, _ => exact ⟨a4, rfl, ha4⟩
    | 5, _ => exact ⟨a5, rfl, ha5⟩
    | 6, _ => exact ⟨a6, rfl, ha6⟩
    | 7, _ => exact ⟨a7, rfl, ha7⟩
    | 8, _ => exact ⟨a8, rfl, ha8⟩
    | 9, _ => exact ⟨a9, rfl, ha9⟩
    | 10, _ => exact ⟨a10, rfl, ha10⟩
    | 11, _ => exact ⟨a11, rfl, ha11⟩
    | 12, _ => exact ⟨a12, rfl, ha12⟩
    | 13, _ => exact ⟨a13, rfl, ha13⟩
    | 14, _ => exact ⟨a14, rfl, ha14⟩
    | 15, _ => exact ⟨a15, rfl, ha15⟩
    | 16, _ => exact ⟨a16, rfl, ha16⟩
    | 17, _ => exact ⟨a17, rfl, ha17⟩
    | 18, _ => exact ⟨a18, rfl, ha18⟩
    | 19, _ => exact ⟨a19, rfl, ha19⟩
    | 20, _ => exact ⟨a20, rfl, ha20⟩
    | 21, _ => exact ⟨a21, rfl, ha21⟩
    | 22, _ => exact ⟨a22, rfl, ha22⟩
    | 23, _ => exact ⟨a23, rfl, ha23⟩
    | 24, _ => exact ⟨a24, rfl, ha24⟩
    | 25, _ => exact ⟨a25, rfl, ha25⟩
    | _ + 26, hl => omega

end PTOP.R2L.Glue
