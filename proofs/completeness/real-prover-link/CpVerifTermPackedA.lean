import CpVerifTermField
import CpLinkVerifyPrepare
import AspisSemanticPacked
import AspisSemanticValueAccumulate
import AspisSemanticFeePartial
import AspisSemBEmptyRoot
import AspisSemBCarry
import AspisM31InverseRefine

/-!
# Semantic Packed Terminal Bridge — Part A (`ProverAspis` ↔ `AspisX1`)

Shared helpers (`add_preweighted`, `sum_high`, `bounded_append_carry`, `empty_root`, `from_fn`)
plus refinement of `ProverAspis`'s `add_schedule_lanes`, `add_path_lanes`, and `add_value_lanes`
against the exact `AspisRefine.Semantic.semanticPackedValue` terms.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase
open CpLink.VerifyBridge

namespace CpVerif

namespace PackedBridge

/-! ## 1. Generic & Shared Helper Bridges -/

theorem trQM31_one_l :
    trQM31 ProverAspis.aspis_core.field.QM31.ONE = AspisX1.aspis_core.field.QM31.ONE := by
  unfold trQM31 trCM31 ProverAspis.aspis_core.field.QM31.ONE AspisX1.aspis_core.field.QM31.ONE
  rfl

theorem usize_size_gt (n : Nat) (hn : n < 2^32) : n < UScalar.size UScalarTy.Usize := by
  rw [UScalar.size_def]
  change n < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem usize_wrapping_add_val (a b : Usize) (h : a.val + b.val < 2^32) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (usize_size_gt _ h)

theorem usize_wrapping_mul_val (a b : Usize) (h : a.val * b.val < 2^32) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (usize_size_gt _ h)

theorem canon_qm31_zero : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ZERO :=
  (canonQM31_iff _).mpr (by rw [trQM31_zero_l]; exact AspisRefine.qm31_zero_canon)

theorem canon_qm31_one : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ONE :=
  (canonQM31_iff _).mpr (by rw [trQM31_one_l]; exact AspisRefine.qm31_one_canon)

theorem abs_qm31_zero : PVQM31.absQM31 ProverAspis.aspis_core.field.QM31.ZERO = 0 := by
  rw [← absQM31_tr, trQM31_zero_l, AspisRefine.absQM31_zero]

theorem abs_qm31_one : PVQM31.absQM31 ProverAspis.aspis_core.field.QM31.ONE = 1 := by
  rw [← absQM31_tr, trQM31_one_l, AspisRefine.absQM31_one]

theorem mapRes_fail {α β : Type} (f : α → β) (e : Error) :
    mapRes f (fail e) = fail e := by
  simp only [mapRes, bind_fail]

def mapCF2 {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂) :
    ControlFlow α₁ β₁ → ControlFlow α₂ β₂
  | .cont a => .cont (f a)
  | .done b => .done (g b)

theorem loop_map_st_ok {α₁ α₂ β₁ β₂ : Type} (mapSt : α₁ → α₂) (g : β₁ → β₂)
    (f₁ : α₁ → Result (ControlFlow α₁ β₁)) (f₂ : α₂ → Result (ControlFlow α₂ β₂))
    (hstep : ∀ a cf, f₁ a = ok cf → f₂ (mapSt a) = ok (mapCF2 mapSt g cf)) :
    ∀ a b, loop f₁ a = ok b → loop f₂ (mapSt a) = ok (g b) := by
  apply loop.fixpoint_induct (body := f₁)
    (motive := fun F => ∀ a b, F a = ok b → loop f₂ (mapSt a) = ok (g b))
  · exact itree_admissible_ok (fun a b => loop f₂ (mapSt a) = ok (g b))
  · intro F ih a b h
    obtain ⟨cf, hcf, hcont⟩ := res_bind_eq_ok h
    rw [loop]
    rw [hstep a cf hcf, bind_ok]
    cases cf with
    | cont a' =>
      simp only [mapCF2] at hcont ⊢
      exact ih a' b hcont
    | done b' =>
      simp only [mapCF2] at hcont ⊢
      cases Result.ok_injective hcont
      rfl

theorem loop_map_st_ok_rev {α₁ α₂ β₁ β₂ : Type} (mapSt : α₁ → α₂) (g : β₁ → β₂)
    (f₁ : α₁ → Result (ControlFlow α₁ β₁)) (f₂ : α₂ → Result (ControlFlow α₂ β₂))
    (hstep : ∀ a cf₂, f₂ (mapSt a) = ok cf₂ → ∃ cf₁, f₁ a = ok cf₁ ∧ mapCF2 mapSt g cf₁ = cf₂) :
    ∀ a b₂, loop f₂ (mapSt a) = ok b₂ → ∃ b₁, loop f₁ a = ok b₁ ∧ g b₁ = b₂ := by
  have hgen : ∀ a₂ b₂, loop f₂ a₂ = ok b₂ → ∀ a₁, mapSt a₁ = a₂ → ∃ b₁, loop f₁ a₁ = ok b₁ ∧ g b₁ = b₂ := by
    apply loop.fixpoint_induct (body := f₂)
      (motive := fun F => ∀ a₂ b₂, F a₂ = ok b₂ → ∀ a₁, mapSt a₁ = a₂ → ∃ b₁, loop f₁ a₁ = ok b₁ ∧ g b₁ = b₂)
    · exact itree_admissible_ok (fun a₂ b₂ => ∀ a₁, mapSt a₁ = a₂ → ∃ b₁, loop f₁ a₁ = ok b₁ ∧ g b₁ = b₂)
    · intro F ih a₂ b₂ h a₁ ha
      subst ha
      obtain ⟨cf₂, hcf₂, hcont⟩ := res_bind_eq_ok h
      obtain ⟨cf₁, hcf₁, hcf_eq⟩ := hstep a₁ cf₂ hcf₂
      cases cf₁ with
      | cont a₁' =>
        simp only [mapCF2] at hcf_eq
        subst hcf_eq
        obtain ⟨b₁, hb₁, hgb⟩ := ih (mapSt a₁') b₂ hcont a₁' rfl
        exact ⟨b₁, by rw [loop, hcf₁, bind_ok]; exact hb₁, hgb⟩
      | done b₁ =>
        simp only [mapCF2] at hcf_eq
        subst hcf_eq
        have heq := Result.ok_injective hcont
        exact ⟨b₁, by rw [loop, hcf₁, bind_ok], heq⟩
  intro a b₂ h
  exact hgen (mapSt a) b₂ h a rfl

theorem ofFnM_eval {T F : Type _} {n : Nat}
    (fm : Fin n → StateT F Result T) (f : F) (v : Fin n → T)
    (hfm : ∀ i : Fin n, (fm i).run f = ok (v i, f)) :
    (Vector.ofFnM fm).run f = ok (Vector.ofFn v, f) := by
  induction n with
  | zero =>
    simp [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq]
  | succ k ih =>
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq]
    rw [ih (fun i => fm i.castSucc) (fun i => v i.castSucc) (fun i => hfm i.castSucc)]
    simp only [bind_ok]
    rw [hfm (Fin.last k)]
    simp only [bind_ok, StateT.run_pure, pure_tc_eq]
    congr 1; congr 1
    apply Vector.ext; intro j hj
    by_cases hjk : j < k
    · simp [Vector.getElem_push_lt hjk]
    · have hjeq : j = k := by omega
      subst hjeq
      simp [Vector.getElem_push_eq, Fin.last]

theorem pa_from_fn_eval {T F : Type _} (N : Usize)
    (inst : core.ops.function.FnMut F Usize T) (f : F)
    (v : Fin N.val → T)
    (hcall : ∀ i : Fin N.val,
      inst.call_mut f (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) = ok (v i, f)) :
    ∃ a : Array T N,
      core.array.from_fn N inst f = ok a ∧
      ∀ j : Fin N.val, a.val[j.val]'(by rw [a.property]; exact j.isLt) = v j := by
  unfold core.array.from_fn
  simp only [bind_tc_eq]
  rw [ofFnM_eval (fun i g => inst.call_mut g (UScalar.ofNatCore i.val (by scalar_tac))) f v hcall]
  simp only [bind_ok]
  refine ⟨Array.from (Vector.ofFn v).toList (by simp), rfl, fun j => ?_⟩
  simp [Array.from_val]

theorem ofFnM_map {T1 T2 F1 F2 : Type _}
    (trT : T1 → T2) (trF : F1 → F2) {n : Nat}
    (fm1 : Fin n → StateT F1 Result T1) (fm2 : Fin n → StateT F2 Result T2)
    (hfm : ∀ i g, (fm2 i).run (trF g) = mapRes (fun p => (trT p.1, trF p.2)) ((fm1 i).run g)) :
    ∀ g, (Vector.ofFnM fm2).run (trF g) =
      mapRes (fun p => (p.1.map trT, trF p.2)) ((Vector.ofFnM fm1).run g) := by
  induction n with
  | zero =>
    intro g
    simp [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq, mapRes_ok]
  | succ k ih =>
    intro g
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq]
    rw [ih (fun i => fm1 i.castSucc) (fun i => fm2 i.castSucc) (fun i => hfm i.castSucc) g]
    rw [mapRes_bind_left, mapRes_bind]
    congr 1; funext ⟨vs, g1⟩
    rw [hfm (Fin.last k) g1, mapRes_bind_left, mapRes_bind]
    congr 1; funext ⟨v, g2⟩
    simp only [StateT.run_pure, pure_tc_eq, mapRes_ok]
    congr 1; congr 1
    apply Vector.ext; intro j hj
    by_cases hjk : j < k
    · simp [Vector.getElem_push_lt hjk]
    · have hjeq : j = k := by omega
      subst hjeq
      simp [Vector.getElem_push_eq]

theorem from_fn_map {T1 T2 F1 F2 : Type _} (N : Usize)
    (trT : T1 → T2) (trF : F1 → F2)
    (inst1 : core.ops.function.FnMut F1 Usize T1)
    (inst2 : core.ops.function.FnMut F2 Usize T2)
    (hcall : ∀ i g,
      inst2.call_mut (trF g) i = mapRes (fun p => (trT p.1, trF p.2)) (inst1.call_mut g i))
    (f : F1) :
    core.array.from_fn N inst2 (trF f) = mapRes (mapArray trT) (core.array.from_fn N inst1 f) := by
  unfold core.array.from_fn
  simp only [bind_tc_eq]
  rw [ofFnM_map trT trF
    (fun i g => inst1.call_mut g (UScalar.ofNatCore i.val (by scalar_tac)))
    (fun i g => inst2.call_mut g (UScalar.ofNatCore i.val (by scalar_tac)))
    (fun i g => hcall _ g) f]
  rw [mapRes_bind_left, mapRes_bind]
  congr 1; funext ⟨vs, g'⟩
  simp only [mapRes_ok]
  congr 1
  apply array_ext_v
  intro j
  simp [Array.from_val, mapArray_val, Vector.toList_map]

theorem array_index_usize_map {α β : Type _} {n : Usize} (f : α → β)
    (a : Array α n) (i : Usize) :
    Array.index_usize (mapArray f a) i = mapRes f (Array.index_usize a i) := by
  by_cases hlt : i.val < n.val
  · simp [array_index_usize_eq _ i hlt, mapArray_val, mapRes_ok]
  · have h1 : Array.index_usize a i = fail .arrayOutOfBounds := by
      have hnone : a.val[i.val]? = none := List.getElem?_eq_none (by rw [a.property]; omega)
      simp [Array.index_usize, Array.getElem?_Usize_eq, hnone]
    have h2 : Array.index_usize (mapArray f a) i = fail .arrayOutOfBounds := by
      have hnone : (mapArray f a).val[i.val]? = none := List.getElem?_eq_none (by rw [(mapArray f a).property]; omega)
      simp [Array.index_usize, Array.getElem?_Usize_eq, hnone]
    rw [h1, h2, mapRes_fail]

theorem array_update_map {α β : Type _} {n : Usize} (f : α → β)
    (a : Array α n) (i : Usize) (v : α) :
    Array.update (mapArray f a) i (f v) = mapRes (mapArray f) (Array.update a i v) := by
  by_cases hlt : i.val < n.val
  · obtain ⟨a1, ha1, ea1⟩ := array_update_eq a i v hlt
    obtain ⟨a2, ha2, ea2⟩ := array_update_eq (mapArray f a) i (f v) hlt
    rw [ha1, ha2, mapRes_ok]
    congr 1
    apply array_ext_v; intro j
    rw [ea2 j]
    simp only [mapArray_val, List.getElem_map, ea1 j]
    split_ifs <;> rfl
  · have h1 : Array.update a i v = fail .arrayOutOfBounds := by
      have hge : a.val.length ≤ i.val := by rw [a.property]; omega
      simp [Array.update, List.getElem?_eq_none hge]
    have h2 : Array.update (mapArray f a) i (f v) = fail .arrayOutOfBounds := by
      have hge : (mapArray f a).val.length ≤ i.val := by rw [(mapArray f a).property]; omega
      simp [Array.update, List.getElem?_eq_none hge]
    rw [h1, h2, mapRes_fail]

private def paPackPrefix (values : Slice ProverAspis.aspis_core.field.QM31) :
    Result (Array ProverAspis.aspis_core.field.QM31 4#usize) := do
  let i := Slice.len values
  massert (i <= 4#usize)
  let padded := Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO
  let i1 := Slice.len values
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice ProverAspis.aspis_core.field.QM31))
      padded { «end» := i1 }
  let s1 ← core.slice.Slice.copy_from_slice
    ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy s values
  ok (index_mut_back s1)

private theorem pa_pack_prefix_exact (values : Slice ProverAspis.aspis_core.field.QM31)
    (h : values.val.length ≤ 4) :
    paPackPrefix values = ok (Array.make 4#usize
      (values.val ++ List.replicate (4 - values.val.length) ProverAspis.aspis_core.field.QM31.ZERO)
      (by simp; omega)) := by
  simp [paPackPrefix, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.from_slice, Array.to_slice,
    Array.repeat, Slice.len, Slice.length, h]
  apply (Array.eq_iff _ _).mpr
  simp [Array.make, List.setSlice!, Nat.min_eq_left h, List.drop_replicate]
  change List.drop values.val.length (List.replicate 4 ProverAspis.aspis_core.field.QM31.ZERO) = _
  exact List.drop_replicate

theorem pa_qm31_pack_base4_eq_x1_arr4
    (a : Array ProverAspis.aspis_core.field.QM31 4#usize) :
    AspisX1.aspis_core.field.qm31_pack_base4 (Array.to_slice (mapArray trQM31 a)) =
      mapRes trQM31 (ProverAspis.aspis_core.field.qm31_pack_base4 (Array.to_slice a)) := by
  have ha_len : (Array.to_slice a).val.length ≤ 4 := by
    simp [Array.to_slice, Slice.from_val, a.property]
  have hma_len : (Array.to_slice (mapArray trQM31 a)).val.length ≤ 4 := by
    simp [Array.to_slice, Slice.from_val, (mapArray trQM31 a).property]
  have hx1_f := AspisRefine.pack_source_factor (Array.to_slice (mapArray trQM31 a))
  have hx1_p := AspisRefine.pack_prefix_exact (Array.to_slice (mapArray trQM31 a)) hma_len
  have hpa_p := pa_pack_prefix_exact (Array.to_slice a) ha_len
  have hpa_eq : Array.make 4#usize
      ((Array.to_slice a).val ++ List.replicate (4 - (Array.to_slice a).val.length)
        ProverAspis.aspis_core.field.QM31.ZERO) (by simp [ha_len]) = a := by
    apply (Array.eq_iff _ _).mpr
    simp [Array.make, Array.to_slice, Slice.from_val, a.property]
  have hx1_eq : Array.make 4#usize
      ((Array.to_slice (mapArray trQM31 a)).val ++
        List.replicate (4 - (Array.to_slice (mapArray trQM31 a)).val.length)
          AspisX1.aspis_core.field.QM31.ZERO) (by simp [hma_len]) = mapArray trQM31 a := by
    apply (Array.eq_iff _ _).mpr
    simp [Array.make, Array.to_slice, Slice.from_val, (mapArray trQM31 a).property]
  rw [hx1_eq] at hx1_p
  rw [hpa_eq] at hpa_p
  rw [hx1_f, hx1_p, bind_ok]
  have hpa_f : ProverAspis.aspis_core.field.qm31_pack_base4 (Array.to_slice a) = (do
      let padded ← paPackPrefix (Array.to_slice a)
      let v0 ← Array.index_usize padded 0#usize
      let v1 ← Array.index_usize padded 1#usize
      let v2 ← Array.index_usize padded 2#usize
      let v3 ← Array.index_usize padded 3#usize
      let p ← lift (core.convert.num.FromU64U32.from ProverAspis.aspis_core.field.P)
      let i2 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c0.a
      let i3 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c0.b
      let i4 ← lift (Std.U64.wrapping_sub p i3)
      let i5 ← lift (Std.U64.wrapping_add i2 i4)
      let i6 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c1.a
      let i7 ← lift (Std.U64.wrapping_mul 2#u64 i6)
      let i8 ← lift (Std.U64.wrapping_add i5 i7)
      let i9 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c1.b
      let i10 ← lift (Std.U64.wrapping_sub p i9)
      let i11 ← lift (Std.U64.wrapping_add i8 i10)
      let i12 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c1.a
      let i13 ← lift (Std.U64.wrapping_sub p i12)
      let i14 ← lift (Std.U64.wrapping_add i11 i13)
      let i15 ← lift (Std.U64.wrapping_mul 2#u64 p)
      let i16 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c1.b
      let i17 ← lift (Std.U64.wrapping_mul 2#u64 i16)
      let i18 ← lift (Std.U64.wrapping_sub i15 i17)
      let c0_a ← lift (Std.U64.wrapping_add i14 i18)
      let i19 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c0.b
      let i20 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c0.a
      let i21 ← lift (Std.U64.wrapping_add i19 i20)
      let i22 ← lift (Std.U64.wrapping_add i21 i6)
      let i23 ← lift (Std.U64.wrapping_mul 2#u64 i9)
      let i24 ← lift (Std.U64.wrapping_add i22 i23)
      let i25 ← lift (Std.U64.wrapping_mul 2#u64 i12)
      let i26 ← lift (Std.U64.wrapping_add i24 i25)
      let i27 ← lift (Std.U64.wrapping_sub p i16)
      let c0_b ← lift (Std.U64.wrapping_add i26 i27)
      let i28 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c1.a
      let i29 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c1.b
      let i30 ← lift (Std.U64.wrapping_sub p i29)
      let i31 ← lift (Std.U64.wrapping_add i28 i30)
      let i32 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c0.a
      let i33 ← lift (Std.U64.wrapping_add i31 i32)
      let i34 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c0.b
      let i35 ← lift (Std.U64.wrapping_sub p i34)
      let c1_a ← lift (Std.U64.wrapping_add i33 i35)
      let i36 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c1.b
      let i37 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c1.a
      let i38 ← lift (Std.U64.wrapping_add i36 i37)
      let i39 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c0.b
      let i40 ← lift (Std.U64.wrapping_add i38 i39)
      let i41 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c0.a
      let c1_b ← lift (Std.U64.wrapping_add i40 i41)
      let m ← ProverAspis.aspis_core.field.M31.reduce_u64 c0_a
      let m1 ← ProverAspis.aspis_core.field.M31.reduce_u64 c0_b
      let c ← ProverAspis.aspis_core.field.CM31.new m m1
      let m2 ← ProverAspis.aspis_core.field.M31.reduce_u64 c1_a
      let m3 ← ProverAspis.aspis_core.field.M31.reduce_u64 c1_b
      let c1 ← ProverAspis.aspis_core.field.CM31.new m2 m3
      ok { c0 := c, c1 }) := by
    let k (padded : Array ProverAspis.aspis_core.field.QM31 4#usize) :
        Result ProverAspis.aspis_core.field.QM31 := do
      let v0 ← Array.index_usize padded 0#usize
      let v1 ← Array.index_usize padded 1#usize
      let v2 ← Array.index_usize padded 2#usize
      let v3 ← Array.index_usize padded 3#usize
      let p ← lift (core.convert.num.FromU64U32.from ProverAspis.aspis_core.field.P)
      let i2 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c0.a
      let i3 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c0.b
      let i4 ← lift (Std.U64.wrapping_sub p i3)
      let i5 ← lift (Std.U64.wrapping_add i2 i4)
      let i6 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c1.a
      let i7 ← lift (Std.U64.wrapping_mul 2#u64 i6)
      let i8 ← lift (Std.U64.wrapping_add i5 i7)
      let i9 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c1.b
      let i10 ← lift (Std.U64.wrapping_sub p i9)
      let i11 ← lift (Std.U64.wrapping_add i8 i10)
      let i12 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c1.a
      let i13 ← lift (Std.U64.wrapping_sub p i12)
      let i14 ← lift (Std.U64.wrapping_add i11 i13)
      let i15 ← lift (Std.U64.wrapping_mul 2#u64 p)
      let i16 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c1.b
      let i17 ← lift (Std.U64.wrapping_mul 2#u64 i16)
      let i18 ← lift (Std.U64.wrapping_sub i15 i17)
      let c0_a ← lift (Std.U64.wrapping_add i14 i18)
      let i19 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c0.b
      let i20 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c0.a
      let i21 ← lift (Std.U64.wrapping_add i19 i20)
      let i22 ← lift (Std.U64.wrapping_add i21 i6)
      let i23 ← lift (Std.U64.wrapping_mul 2#u64 i9)
      let i24 ← lift (Std.U64.wrapping_add i22 i23)
      let i25 ← lift (Std.U64.wrapping_mul 2#u64 i12)
      let i26 ← lift (Std.U64.wrapping_add i24 i25)
      let i27 ← lift (Std.U64.wrapping_sub p i16)
      let c0_b ← lift (Std.U64.wrapping_add i26 i27)
      let i28 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c1.a
      let i29 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c1.b
      let i30 ← lift (Std.U64.wrapping_sub p i29)
      let i31 ← lift (Std.U64.wrapping_add i28 i30)
      let i32 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c0.a
      let i33 ← lift (Std.U64.wrapping_add i31 i32)
      let i34 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c0.b
      let i35 ← lift (Std.U64.wrapping_sub p i34)
      let c1_a ← lift (Std.U64.wrapping_add i33 i35)
      let i36 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c1.b
      let i37 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c1.a
      let i38 ← lift (Std.U64.wrapping_add i36 i37)
      let i39 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c0.b
      let i40 ← lift (Std.U64.wrapping_add i38 i39)
      let i41 ← ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c0.a
      let c1_b ← lift (Std.U64.wrapping_add i40 i41)
      let m ← ProverAspis.aspis_core.field.M31.reduce_u64 c0_a
      let m1 ← ProverAspis.aspis_core.field.M31.reduce_u64 c0_b
      let c ← ProverAspis.aspis_core.field.CM31.new m m1
      let m2 ← ProverAspis.aspis_core.field.M31.reduce_u64 c1_a
      let m3 ← ProverAspis.aspis_core.field.M31.reduce_u64 c1_b
      let c1 ← ProverAspis.aspis_core.field.CM31.new m2 m3
      ok { c0 := c, c1 }
    change (do
      massert (Slice.len (Array.to_slice a) <= 4#usize)
      let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice ProverAspis.aspis_core.field.QM31))
        (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO) { «end» := Slice.len (Array.to_slice a) }
      let s1 ← core.slice.Slice.copy_from_slice ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy s (Array.to_slice a)
      k (back s1)) = (do let padded ← paPackPrefix (Array.to_slice a); k padded)
    simp only [paPackPrefix, Std.bind_assoc]
    congr 1; funext u; congr 1; funext pair; rcases pair with ⟨s, back⟩
    change Std.bind (core.slice.Slice.copy_from_slice ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy s (Array.to_slice a))
      (fun s1 => k (back s1)) = Std.bind
        (Std.bind (core.slice.Slice.copy_from_slice ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy s (Array.to_slice a))
          (fun s1 => ok (back s1))) k
    rw [Std.bind_assoc]; simp only [bind_ok]
  rw [hpa_f, hpa_p, bind_ok]
  have hi0 := array_index_usize_eq a 0#usize (by scalar_tac)
  have hi1 := array_index_usize_eq a 1#usize (by scalar_tac)
  have hi2 := array_index_usize_eq a 2#usize (by scalar_tac)
  have hi3 := array_index_usize_eq a 3#usize (by scalar_tac)
  have hmi0 := array_index_usize_eq (mapArray trQM31 a) 0#usize (by scalar_tac)
  have hmi1 := array_index_usize_eq (mapArray trQM31 a) 1#usize (by scalar_tac)
  have hmi2 := array_index_usize_eq (mapArray trQM31 a) 2#usize (by scalar_tac)
  have hmi3 := array_index_usize_eq (mapArray trQM31 a) 3#usize (by scalar_tac)
  simp only [hi0, hi1, hi2, hi3, hmi0, hmi1, hmi2, hmi3, mapArray_val, List.getElem_map, bind_ok]
  unfold AspisRefine.pack4Kernel
    ProverAspis.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call
    AspisX1.aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call
    ProverAspis.aspis_core.field.M31.reduce_u64 AspisX1.aspis_core.field.M31.reduce_u64
    ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
  simp only [pa_P_eq_x1, trQM31, trCM31, lift, bind_tc_eq, bind_ok, mapRes_bind, mapRes_ok]

private theorem pa_add_preweighted_step_eq {N : Usize}
    (start : Usize) (values : Array ProverAspis.aspis_core.field.QM31 N)
    (it : core.ops.range.RangeInclusive Usize)
    (pk : Array ProverAspis.aspis_core.field.QM31 24#usize) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
      start (mapArray trQM31 values) it (mapArray trQM31 pk) =
    mapRes (mapCF2 (fun p => (p.1, mapArray trQM31 p.2)) (mapArray trQM31))
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
        start values it pk) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
  simp only [mapRes_bind, lift, bind_tc_eq]
  congr 1; funext ⟨o, it1⟩
  cases o with
  | none => simp [mapRes_ok, mapCF2]
  | some grp =>
    let c2 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure N :=
      (grp, start, mapArray trQM31 values)
    let c1 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure N :=
      (grp, start, values)
    have hfn : core.array.from_fn 4#usize
        (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        c2 =
      mapRes (mapArray trQM31) (core.array.from_fn 4#usize
        (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        c1) := by
      have := from_fn_map 4#usize trQM31
        (fun g : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure N =>
          ((g.1, g.2.1, mapArray trQM31 g.2.2) : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure N))
        (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (fun i ⟨g0, g1, g2⟩ => by
          simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
            AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
            lift, bind_tc_eq, bind_ok]
          split_ifs
          · rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]
            congr 1; funext q; simp [mapRes_ok]
          · simp [mapRes_ok, trQM31_zero_l]
          · simp [mapRes_ok, trQM31_zero_l])
        c1
      exact this
    show Aeneas.Std.bind (core.array.from_fn 4#usize
        (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) c2)
      (fun lanes => Aeneas.Std.bind ((mapArray trQM31 pk).index_usize grp)
        (fun q => Aeneas.Std.bind (ok lanes.to_slice)
          (fun s => Aeneas.Std.bind (AspisX1.aspis_core.field.qm31_pack_base4 s)
            (fun q1 => Aeneas.Std.bind (q.add q1)
              (fun q2 => Aeneas.Std.bind ((mapArray trQM31 pk).update grp q2)
                (fun a => ok (ControlFlow.cont (it1, a)))))))) =
      mapRes _ (Aeneas.Std.bind (core.array.from_fn 4#usize
          (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) c1)
        (fun lanes => Aeneas.Std.bind (pk.index_usize grp)
          (fun q => Aeneas.Std.bind (ok lanes.to_slice)
            (fun s => Aeneas.Std.bind (ProverAspis.aspis_core.field.qm31_pack_base4 s)
              (fun q1 => Aeneas.Std.bind (q.add q1)
                (fun q2 => Aeneas.Std.bind (pk.update grp q2)
                  (fun a => ok (ControlFlow.cont (it1, a)))))))))
    rw [hfn, mapRes_bind_left, mapRes_bind]
    congr 1; funext lanes
    rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]
    congr 1; funext q
    simp only [bind_ok]
    rw [pa_qm31_pack_base4_eq_x1_arr4 lanes, mapRes_bind_left, mapRes_bind]
    congr 1; funext q1
    rw [pa_qm31_add_eq_x1, mapRes_bind_left, mapRes_bind]
    congr 1; funext q2
    rw [array_update_map, mapRes_bind_left, mapRes_bind]
    congr 1; funext a1
    simp [mapRes_ok, mapCF2]

theorem pa_add_preweighted_refines {N : Usize}
    (values : Array ProverAspis.aspis_core.field.QM31 N)
    (packed : Array ProverAspis.aspis_core.field.QM31 24#usize)
    (start : Usize)
    (hbound : start.val + N.val ≤ 96) (hpos : 0 < N.val)
    (hvals : ∀ j : Fin N.val, PVQM31.CanonQM31 (values.val[j.val]'(by rw [values.property]; exact j.isLt)))
    (hpack : ∀ j : Fin 24, PVQM31.CanonQM31 (packed.val[j.val]'(by rw [packed.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted
        packed start values = ok out ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
      (∀ j : Fin 24,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          PVQM31.absQM31 (packed.val[j.val]'(by rw [packed.property]; exact j.isLt)) +
          AspisRefine.Semantic.packedWindow
            (List.ofFn (fun i : Fin N.val =>
              PVQM31.absQM31 (values.val[i.val]'(by rw [values.property]; exact i.isLt))))
            start.val j.val) := by
  obtain ⟨out_x1, hx1, cx1, ex1⟩ :=
    AspisRefine.Semantic.add_preweighted_refines (mapArray trQM31 values) (mapArray trQM31 packed)
      start hbound hpos
      (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hvals j))
      (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hpack j))
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted at hx1
  obtain ⟨first, hfirst, hx1⟩ := res_bind_eq_ok hx1
  obtain ⟨i1, hi1, hx1⟩ := res_bind_eq_ok hx1
  obtain ⟨i2, hi2, hx1⟩ := res_bind_eq_ok hx1
  obtain ⟨last, hlast, hx1⟩ := res_bind_eq_ok hx1
  obtain ⟨iter, hiter, hx1⟩ := res_bind_eq_ok hx1
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop at hx1
  obtain ⟨out_pa, hloop_pa, hout_eq⟩ := loop_map_st_ok_rev
    (fun p : core.ops.range.RangeInclusive Usize × Array ProverAspis.aspis_core.field.QM31 24#usize =>
      (p.1, mapArray trQM31 p.2))
    (mapArray trQM31)
    (fun p => ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body start values p.1 p.2)
    (fun p => AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body start (mapArray trQM31 values) p.1 p.2)
    (fun ⟨it, pk⟩ cf2 h2 => by
      rw [pa_add_preweighted_step_eq] at h2
      cases h1 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body start values it pk with
      | vis e k => rw [h1] at h2; simp [mapRes] at h2
      | div => rw [h1] at h2; simp [mapRes] at h2
      | ret cf1 => rw [h1, mapRes_ok] at h2; exact ⟨cf1, rfl, ok_inj_l h2⟩)
    (iter, packed) out_x1 hx1
  subst hout_eq
  refine ⟨out_pa, ?_, ?_, ?_⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop
    simp only [hfirst, hi1, hi2, hlast, hiter, hloop_pa, bind_ok]
  · intro j
    have := cx1 j
    simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
    exact (canonQM31_iff _).mp this
  · intro j
    have hj := ex1 j
    rw [AspisRefine.Semantic.preweighted_group_window] at hj
    simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr] at hj
    exact hj

private theorem pa_sum_high_inner_step_eq
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (it : core.ops.range.Range Usize) (acc : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body
      (trSelectors s) it (trQM31 acc) =
    mapRes (mapCF2 (fun p => (p.1, trQM31 p.2)) (fun r => (trSelectors r.1, trQM31 r.2)))
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body
        s it acc) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body
  simp only [mapRes_bind, bind_tc_eq]
  congr 1; funext ⟨o, it1⟩
  cases o with
  | none => simp [mapRes_ok, mapCF2]
  | some blk =>
    show Aeneas.Std.bind ((mapArray trQM31 s.high).index_usize blk)
        (fun q => Aeneas.Std.bind ((trQM31 acc).add q) (fun sum1 => ok (ControlFlow.cont (it1, sum1)))) =
      mapRes _ (Aeneas.Std.bind (s.high.index_usize blk)
        (fun q => Aeneas.Std.bind (acc.add q) (fun sum1 => ok (ControlFlow.cont (it1, sum1)))))
    rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]
    congr 1; funext q
    rw [pa_qm31_add_eq_x1, mapRes_bind_left, mapRes_bind]
    congr 1; funext sum1
    simp [mapRes_ok, mapCF2]

private theorem pa_sum_high_range_refines
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (acc : ProverAspis.aspis_core.field.QM31) (a b : Usize) (hb : b.val ≤ 64)
    (hacc : PVQM31.CanonQM31 acc) (hs : CanonSelectors s) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0
        { start := a, «end» := b } s acc = ok (s, out) ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out = PVQM31.absQM31 acc +
        AspisRefine.Semantic.highSum (trSelectors s) a.val (b.val - a.val) := by
  obtain ⟨out_x1, hx1, cx1, ex1⟩ :=
    AspisRefine.Semantic.sum_high_range_refines (trSelectors s) (trQM31 acc) a b hb
      (canonQM31_tr _ hacc)
      (fun j => by simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hs.1 j))
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0 at hx1
  obtain ⟨p, hpa, hp_eq⟩ := loop_map_st_ok_rev
    (fun st : core.ops.range.Range Usize × ProverAspis.aspis_core.field.QM31 => (st.1, trQM31 st.2))
    (fun r : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors × ProverAspis.aspis_core.field.QM31 =>
      (trSelectors r.1, trQM31 r.2))
    (fun (iter1, sum1) => ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body s iter1 sum1)
    (fun (iter1, sum1) => AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body (trSelectors s) iter1 sum1)
    (fun ⟨it, sum⟩ cf2 h2 => by
      change AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body (trSelectors s) it (trQM31 sum) = ok cf2 at h2
      rw [pa_sum_high_inner_step_eq] at h2
      cases h1 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body s it sum with
      | vis e k => rw [h1] at h2; simp [mapRes] at h2
      | div => rw [h1] at h2; simp [mapRes] at h2
      | ret cf1 => rw [h1, mapRes_ok] at h2; exact ⟨cf1, h1, ok_inj_l h2⟩)
    ({ start := a, «end» := b }, acc) (trSelectors s, out_x1) hx1
  have hs_eq : p.1 = s := by
    have htr : trSelectors p.1 = trSelectors s := congrArg Prod.fst hp_eq
    cases p1 : p.1 with | mk h1 l1 =>
    cases s with | mk h2 l2 =>
    rw [p1] at htr; simp only [trSelectors] at htr
    have hh := congrArg AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.high htr
    have hl := congrArg AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.low htr
    congr 1
    · apply array_ext_v; intro j
      have := congrArg (fun arr => arr.val[j.val]'(by rw [arr.property]; exact j.isLt)) hh
      simp only [mapArray_val, List.getElem_map] at this
      simpa [untrQM31_trQM31] using congrArg untrQM31 this
    · apply array_ext_v; intro j
      have := congrArg (fun arr => arr.val[j.val]'(by rw [arr.property]; exact j.isLt)) hl
      simp only [mapArray_val, List.getElem_map] at this
      simpa [untrQM31_trQM31] using congrArg untrQM31 this
  have ho_eq : trQM31 p.2 = out_x1 := congrArg Prod.snd hp_eq
  refine ⟨p.2, ?_, (canonQM31_iff _).mpr (by rw [ho_eq]; exact cx1), ?_⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0
    have hp_eta : p = (s, p.2) := Prod.ext hs_eq rfl
    rw [← hp_eta]
    exact hpa
  · rw [← absQM31_tr, ho_eq, ex1, absQM31_tr]

theorem pa_sum_high_one_refines
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (a b : Usize) (hb : b.val ≤ 64) (hs : CanonSelectors s) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high s
        (Array.to_slice (Array.make 1#usize [({ start := a, «end» := b } : core.ops.range.Range Usize)])) = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out = AspisRefine.Semantic.highSum (trSelectors s) a.val (b.val - a.val) := by
  obtain ⟨out, ho, co, eo⟩ := pa_sum_high_range_refines s ProverAspis.aspis_core.field.QM31.ZERO a b hb canon_qm31_zero hs
  let ranges := Array.to_slice (Array.make 1#usize [({ start := a, «end» := b } : core.ops.range.Range Usize)])
  have hdone : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
      ⟨ranges, 1⟩ s out = ok out := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
    rw [loop.eq_1]
    simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body,
      core.slice.iter.IteratorSliceIter.next, ranges, Array.to_slice, Slice.from_val,
      Array.make, Array.from_val, Slice.len, Slice.length]
  refine ⟨out, ?_, co, by simpa only [abs_qm31_zero, zero_add] using eo⟩
  simp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  change ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
    ⟨ranges, 0⟩ s ProverAspis.aspis_core.field.QM31.ZERO = _
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
  rw [loop.eq_1]
  have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body
      ⟨ranges, 0⟩ s ProverAspis.aspis_core.field.QM31.ZERO = ok (.cont (⟨ranges, 1⟩, s, out)) := by
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body,
      core.slice.iter.IteratorSliceIter.next, ranges, Array.to_slice, Slice.from_val,
      Array.make, Array.from_val, Slice.len, Slice.length, ho]
  simp only [uncurry, hbody, bind_ok]
  exact hdone

theorem pa_sum_high_pair_refines
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (a b c d : Usize) (hb : b.val ≤ 64) (hd : d.val ≤ 64) (hs : CanonSelectors s) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high s
        (Array.to_slice (Array.make 2#usize
          [({ start := a, «end» := b } : core.ops.range.Range Usize),
           { start := c, «end» := d }])) = ok out ∧
      PVQM31.CanonQM31 out ∧
      PVQM31.absQM31 out =
        AspisRefine.Semantic.highSum (trSelectors s) a.val (b.val - a.val) +
        AspisRefine.Semantic.highSum (trSelectors s) c.val (d.val - c.val) := by
  obtain ⟨v, hv, cv, ev⟩ := pa_sum_high_range_refines s ProverAspis.aspis_core.field.QM31.ZERO a b hb canon_qm31_zero hs
  obtain ⟨out, ho, co, eo⟩ := pa_sum_high_range_refines s v c d hd cv hs
  let ranges := Array.to_slice (Array.make 2#usize
    [({ start := a, «end» := b } : core.ops.range.Range Usize), { start := c, «end» := d }])
  have hdone : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
      ⟨ranges, 2⟩ s out = ok out := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
    rw [loop.eq_1]
    simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body,
      core.slice.iter.IteratorSliceIter.next, ranges, Array.to_slice, Slice.from_val,
      Array.make, Array.from_val, Slice.len]
  have htail : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
      ⟨ranges, 1⟩ s v = ok out := by
    have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body
        ⟨ranges, 1⟩ s v = ok (.cont (⟨ranges, 2⟩, s, out)) := by
      simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body,
        core.slice.iter.IteratorSliceIter.next, ranges, Array.to_slice, Slice.from_val,
        Array.make, Array.from_val, Slice.len, ho]
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
    rw [loop.eq_1]
    simp only [uncurry, hbody, bind_ok]
    exact hdone
  refine ⟨out, ?_, co, by rw [eo, ev, abs_qm31_zero, zero_add]⟩
  simp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  change ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
    ⟨ranges, 0⟩ s ProverAspis.aspis_core.field.QM31.ZERO = _
  have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body
      ⟨ranges, 0⟩ s ProverAspis.aspis_core.field.QM31.ZERO = ok (.cont (⟨ranges, 1⟩, s, v)) := by
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body,
      core.slice.iter.IteratorSliceIter.next, ranges, Array.to_slice, Slice.from_val,
      Array.make, Array.from_val, Slice.len, hv]
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
  rw [loop.eq_1]
  simp only [uncurry, hbody, bind_ok]
  exact htail

theorem pa_bounded_append_carry_eq_x1 (index : U64) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index =
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
  rfl

theorem pa_bounded_append_carry_refines (index : U64) :
    ∃ out : Usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index = ok out ∧
      out.val ≤ 20 ∧ out.val = R0P.digestCarry index.val := by
  rw [pa_bounded_append_carry_eq_x1]
  exact AspisRefine.Semantic.SemBFact_bounded_append_carry index

private theorem pa_empty_roots_const_eq_x1 :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 =
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
  rfl

theorem pa_empty_root_refines (level : Usize) (hl : level.val < 21) :
    ∃ out : Array U32 8#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level = ok out ∧
      (∀ j : Fin 8, PVQM31.CanonM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
      (∀ j : Fin 8, (out.val[j.val]'(by rw [out.property]; scalar_tac)).val =
        R0P.emptyRootsNat ⟨level.val, hl⟩ j) := by
  let a := AspisRefine.Semantic.arrayAt
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
    ⟨level.val, by scalar_tac⟩
  have hidx : Array.index_usize
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
      level = ok a := by
    rw [pa_empty_roots_const_eq_x1]
    exact array_index_usize_eq _ level (by scalar_tac)
  have hmap : core.array.from_fn 8#usize
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      a = ok a := by
    have hv : ∀ (n : Nat) (fm : Fin n → StateT (Array U32 8#usize) Result U32)
        (g : Fin n → U32),
        (∀ i : Fin n, (fm i).run a = ok (g i, a)) →
        (Vector.ofFnM fm).run a = ok (Vector.ofFn g, a) := by
      intro n fm g hstep
      induction n with
      | zero => simp [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq]
      | succ k ih =>
        have hvs := ih (fun i => fm i.castSucc) (fun i => g i.castSucc) (fun i => hstep i.castSucc)
        simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq, hvs, bind_ok, hstep (Fin.last k),
          StateT.run_pure, pure_tc_eq]
        congr 2
        apply Vector.ext
        intro i hi
        by_cases h : i < k
        · simp [Vector.getElem_push_lt h]
        · have hik : i = k := by omega
          subst hik
          simp [Vector.getElem_push_eq, Fin.last]
    have hstep : ∀ (i : Fin (8#usize : Usize).val),
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
          a (UScalar.ofNatCore i.val (by scalar_tac)) =
          ok (a.val[i.val]'(by rw [a.property]; exact i.isLt), a) := by
      intro i
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
      have hbi : (UScalar.ofNatCore i.val (by scalar_tac) : Usize).val = i.val :=
        UScalar.ofNatCore_val_eq _
      have ha_idx : Array.index_usize a (UScalar.ofNatCore i.val (by scalar_tac)) =
          ok (a.val[i.val]'(by rw [a.property]; exact i.isLt)) := by
        simpa only [hbi] using array_index_usize_eq a (UScalar.ofNatCore i.val (by scalar_tac)) (by rw [hbi]; exact i.isLt)
      rw [ha_idx, bind_ok]
    unfold core.array.from_fn
    have hrun := hv (8#usize : Usize).val
      (fun i s => ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
        s (UScalar.ofNatCore i.val (by scalar_tac)))
      (fun i => a.val[i.val]'(by rw [a.property]; exact i.isLt))
      hstep
    simp only [hrun, bind_tc_eq, bind_ok]
    apply congrArg ok
    apply Aeneas.Std.Array.ext
    simp only [Array.from_val, Vector.toList_ofFn]
    apply List.ext_getElem
    · rw [List.length_ofFn, a.property]
    · intro i hi _
      have hi8 : i < 8 := by simpa using hi
      interval_cases i <;> rfl
  refine ⟨a, ?_, ?_, ?_⟩
  · simp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root,
      hidx, bind_ok, hmap]
  · intro j
    exact (AspisRefine.Semantic.semB_empty_table ⟨level.val, hl⟩ j).1
  · intro j
    exact (AspisRefine.Semantic.semB_empty_table ⟨level.val, hl⟩ j).2

/-! ## 2. Schedule Lanes (`add_schedule_lanes`, `absorption_lanes_literal`) -/

private theorem pa_absorption_lanes_literal_refines
    (low fixed chunkTwo chunkEight nodes : ProverAspis.aspis_core.field.QM31)
    (openings : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hlow : PVQM31.CanonQM31 low) (hfix : PVQM31.CanonQM31 fixed)
    (h2 : PVQM31.CanonQM31 chunkTwo) (h8 : PVQM31.CanonQM31 chunkEight)
    (hn : PVQM31.CanonQM31 nodes)
    (ho : ∀ j : Fin 16, PVQM31.CanonQM31 (openings.val[j.val]'(by rw [openings.property]; scalar_tac))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal
        low fixed chunkTwo chunkEight nodes openings = ok out ∧
      (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
      (∀ j : Fin 16,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac)) =
          R0P.scheduleAbsorptionLiteral (PVQM31.absQM31 low) (PVQM31.absQM31 fixed)
            (PVQM31.absQM31 chunkTwo) (PVQM31.absQM31 chunkEight) (PVQM31.absQM31 nodes)
            (fun k => PVQM31.absQM31 (openings.val[k.val]'(by rw [openings.property]; scalar_tac))) j) := by
  obtain ⟨fc2, hfc2, cfc2, efc2⟩ := pa_qm31_add_refines fixed chunkTwo hfix h2
  obtain ⟨fc28, hfc28, cfc28, efc28⟩ := pa_qm31_add_refines fc2 chunkEight cfc2 h8
  obtain ⟨fall, hfall, cfall, efall⟩ := pa_qm31_add_refines fc28 nodes cfc28 hn
  have hcell : ∀ i : Fin 16, ∃ v : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (fixed, chunkTwo, chunkEight, nodes, low, openings) (UScalar.ofNatCore i.val (by scalar_tac)) =
        ok (v, (fixed, chunkTwo, chunkEight, nodes, low, openings)) ∧
      PVQM31.CanonQM31 v ∧
      PVQM31.absQM31 v = R0P.scheduleAbsorptionLiteral (PVQM31.absQM31 low) (PVQM31.absQM31 fixed)
        (PVQM31.absQM31 chunkTwo) (PVQM31.absQM31 chunkEight) (PVQM31.absQM31 nodes)
        (fun k => PVQM31.absQM31 (openings.val[k.val]'(by rw [openings.property]; scalar_tac))) i := by
    intro i
    let blks := if i.val < 2 then fixed else if i.val < 8 then fc2 else fall
    have cblks : PVQM31.CanonQM31 blks := by
      dsimp only [blks]; split_ifs <;> assumption
    have eblks : PVQM31.absQM31 blks =
        if i.val < 2 then PVQM31.absQM31 fixed
        else if i.val < 8 then PVQM31.absQM31 fixed + PVQM31.absQM31 chunkTwo
        else ((PVQM31.absQM31 fixed + PVQM31.absQM31 chunkTwo) + PVQM31.absQM31 chunkEight) + PVQM31.absQM31 nodes := by
      dsimp only [blks]; split_ifs <;> simp [efc2, efc28, efall]
    obtain ⟨lb, hlb, clb, elb⟩ := pa_qm31_mul_refines low blks hlow cblks
    obtain ⟨v, hv, cv, ev⟩ := pa_qm31_mul_refines lb
      (openings.val[i.val]'(by rw [openings.property]; scalar_tac)) clb (ho i)
    refine ⟨v, ?_, cv, ?_⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hidx : Array.index_usize openings (UScalar.ofNatCore i.val (by scalar_tac)) =
          ok (openings.val[i.val]'(by rw [openings.property]; scalar_tac)) :=
        array_index_usize_eq openings (UScalar.ofNatCore i.val (by scalar_tac)) (by scalar_tac)
      have hrate : ProverAspis.aspis_statement.poseidon2.RATE = 8#usize := by
        simp [ProverAspis.aspis_statement.poseidon2.RATE]
      have hlt2 : ((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 2#usize) ↔ i.val < 2 := by
        constructor <;> intro h <;> scalar_tac
      have hlt8 : ((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 8#usize) ↔ i.val < 8 := by
        constructor <;> intro h <;> scalar_tac
      dsimp only [blks] at hlb
      by_cases h1' : i.val < 2
      · simp only [h1', ↓reduceIte] at hlb
        simp [hrate, hlt2.mpr h1', hlb, hidx, hv]
      · by_cases h2' : i.val < 8
        · have hf1 : ¬((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 2#usize) := fun h => h1' (hlt2.mp h)
          simp only [h1', h2', ↓reduceIte] at hlb
          simp [hrate, hf1, hlt8.mpr h2', hfc2, hlb, hidx, hv]
        · have hf1 : ¬((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 2#usize) := fun h => h1' (hlt2.mp h)
          have hf2 : ¬((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 8#usize) := fun h => h2' (hlt8.mp h)
          simp only [h1', h2', ↓reduceIte] at hlb
          simp [hrate, hf1, hf2, hfc2, hfc28, hfall, hlb, hidx, hv]
    · rw [ev, elb, eblks]
      rfl
  choose vf hvf cvf evf using hcell
  obtain ⟨out, hout, eout⟩ := pa_from_fn_eval 16#usize
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (fixed, chunkTwo, chunkEight, nodes, low, openings) vf hvf
  refine ⟨out, hout, fun j => by rw [eout j]; exact cvf j, fun j => by rw [eout j]; exact evf j⟩

theorem pa_add_schedule_lanes_refines
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (packed : Array ProverAspis.aspis_core.field.QM31 24#usize)
    (ho : CanonOpenings o) (hs : CanonSelectors s)
    (hpack : ∀ j : Fin 24, PVQM31.CanonQM31 (packed.val[j.val]'(by rw [packed.property]; scalar_tac))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes
        packed p o s = ok out ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
      (∀ j : Fin 24,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac)) =
          (PVQM31.absQM31 (packed.val[j.val]'(by rw [packed.property]; scalar_tac)) +
            AspisRefine.Semantic.packedWindow
              (List.ofFn (AspisRefine.Semantic.scheduleInitialValues
                (trCompiledVariant p.variant) (trOpenings o) (trSelectors s))) 0 j.val) +
            AspisRefine.Semantic.packedWindow
              (List.ofFn (AspisRefine.Semantic.scheduleAbsorptionValues
                (trCompiledVariant p.variant) (trOpenings o) (trSelectors s))) 16 j.val) := by
  obtain ⟨nodes, hnodes, cnodes, enodes⟩ :=
    pa_sum_high_pair_refines s 4#usize 25#usize 33#usize 57#usize (by scalar_tac) (by scalar_tac) hs
  let sh (k : Fin 64) := s.high.val[k.val]'(by rw [s.high.property]; scalar_tac)
  let sl (k : Fin 16) := s.low.val[k.val]'(by rw [s.low.property]; scalar_tac)
  obtain ⟨q2, hq2, cq2, eq2⟩ := pa_qm31_add_refines (sh 0) (sh 1) (hs.1 0) (hs.1 1)
  obtain ⟨q4, hq4, cq4, eq4⟩ := pa_qm31_add_refines q2 (sh 25) cq2 (hs.1 25)
  obtain ⟨fc, hfc, cfc, efc⟩ := pa_qm31_add_refines q4 (sh 30) cq4 (hs.1 30)
  have hvar : ∃ tf fx p8 p2,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors
        p.variant (sh 27) (sh 28) (sh 29) = ok (tf, fx, p8, p2) ∧
      PVQM31.CanonQM31 tf ∧ PVQM31.CanonQM31 fx ∧ PVQM31.CanonQM31 p8 ∧ PVQM31.CanonQM31 p2 ∧
      (PVQM31.absQM31 tf, PVQM31.absQM31 fx, PVQM31.absQM31 p8, PVQM31.absQM31 p2) =
        R0P.scheduleVariantSelectors (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant))
          (PVQM31.absQM31 (sh 27)) (PVQM31.absQM31 (sh 28)) (PVQM31.absQM31 (sh 29)) := by
    cases p.variant with
    | PrivateTransfer =>
      obtain ⟨q, hq, cq, eq⟩ := pa_qm31_add_refines (sh 27) (sh 28) (hs.1 27) (hs.1 28)
      refine ⟨sh 27, ProverAspis.aspis_core.field.QM31.ZERO, q, sh 29, ?_, hs.1 27, canon_qm31_zero, cq, hs.1 29, ?_⟩
      · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors, hq]
      · simp [trCompiledVariant, AspisRefine.Semantic.absVariant, R0P.scheduleVariantSelectors, abs_qm31_zero, eq]
    | Withdrawal =>
      obtain ⟨q, hq, cq, eq⟩ := pa_qm31_add_refines (sh 27) (sh 28) (hs.1 27) (hs.1 28)
      obtain ⟨q1, hq1, cq1, eq1⟩ := pa_qm31_add_refines q (sh 29) cq (hs.1 29)
      refine ⟨ProverAspis.aspis_core.field.QM31.ZERO, q1,
        ProverAspis.aspis_core.field.QM31.ZERO, ProverAspis.aspis_core.field.QM31.ZERO, ?_,
        canon_qm31_zero, cq1, canon_qm31_zero, canon_qm31_zero, ?_⟩
      · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors, hq, hq1]
      · simp [trCompiledVariant, AspisRefine.Semantic.absVariant, R0P.scheduleVariantSelectors, abs_qm31_zero, eq, eq1]
  obtain ⟨tf, fx, p8, p2, hivar, ctf, cfx, cp8, cp2, evar⟩ := hvar
  obtain ⟨q10, hq10, cq10, eq10⟩ := pa_qm31_add_refines fc tf cfc ctf
  obtain ⟨q11, hq11, cq11, eq11⟩ := pa_qm31_add_refines q10 fx cq10 cfx
  obtain ⟨fis, hfis, cfis, efis⟩ := pa_qm31_mul_refines (sl 0) q11 (hs.2 0) cq11
  obtain ⟨ris, hris, cris, eris⟩ := pa_qm31_mul_refines (sl 0) nodes (hs.2 0) cnodes
  obtain ⟨pfull, hpfull, hprep_full⟩ := I3.prepare_qm31 fis cfis
  obtain ⟨q12, hq12, cq12, eq12⟩ := pa_qm31_add_refines fis ris cfis cris
  obtain ⟨pfor, hpfor, hprep_for⟩ := I3.prepare_qm31 q12 cq12
  have hinit_cell : ∀ i : Fin 16, ∃ v : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (pfor, o, pfull) (UScalar.ofNatCore i.val (by scalar_tac)) = ok (v, (pfor, o, pfull)) ∧
      PVQM31.CanonQM31 v ∧
      PVQM31.absQM31 v =
        (if i.val < 8 then PVQM31.absQM31 fis + PVQM31.absQM31 ris else PVQM31.absQM31 fis) *
          PVQM31.absQM31 (o.z.val[i.val]'(by rw [o.z.property]; scalar_tac)) := by
    intro i
    have hidx : Array.index_usize o.z (UScalar.ofNatCore i.val (by scalar_tac)) =
        ok (o.z.val[i.val]'(by rw [o.z.property]; scalar_tac)) :=
      array_index_usize_eq o.z (UScalar.ofNatCore i.val (by scalar_tac)) (by scalar_tac)
    have hrate : ProverAspis.aspis_statement.poseidon2.RATE = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.RATE]
    have hlt8 : ((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 8#usize) ↔ i.val < 8 := by
      constructor <;> intro h <;> scalar_tac
    by_cases h8' : i.val < 8
    · obtain ⟨v, hv, cv, ev⟩ := I3.prepared_qm31_mul pfor (PVQM31.absQM31 q12) hprep_for
        (o.z.val[i.val]'(by rw [o.z.property]; scalar_tac)) (ho.1 i)
      refine ⟨v, ?_, cv, ?_⟩
      · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        simp [hrate, hlt8.mpr h8', hidx, hv]
      · rw [if_pos h8', ev, eq12]
    · obtain ⟨v, hv, cv, ev⟩ := I3.prepared_qm31_mul pfull (PVQM31.absQM31 fis) hprep_full
        (o.z.val[i.val]'(by rw [o.z.property]; scalar_tac)) (ho.1 i)
      refine ⟨v, ?_, cv, ?_⟩
      · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        have hf : ¬((UScalar.ofNatCore i.val (by scalar_tac) : Usize) < 8#usize) := fun h => h8' (hlt8.mp h)
        simp [hrate, hf, hidx, hv]
      · rw [if_neg h8', ev]
  choose vinit hvinit cvinit evinit using hinit_cell
  obtain ⟨init0, hinit0, einit0⟩ := pa_from_fn_eval 16#usize
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (pfor, o, pfull) vinit hvinit
  obtain ⟨q13, hq13, cq13, eq13⟩ := pa_qm31_add_refines (sh 1) (sh 30) (hs.1 1) (hs.1 30)
  obtain ⟨nf, hnf, cnf, enf⟩ := pa_qm31_add_refines q13 tf cq13 ctf
  have c_dom_ok : PVQM31.CanonM31 ProverAspis.aspis_statement.spend.DOMAIN_OWNER_KEY := by
    simp [ProverAspis.aspis_statement.spend.DOMAIN_OWNER_KEY, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have c_dom_note : PVQM31.CanonM31 ProverAspis.aspis_statement.spend.DOMAIN_NOTE := by
    simp [ProverAspis.aspis_statement.spend.DOMAIN_NOTE, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have c_dom_nul : PVQM31.CanonM31 ProverAspis.aspis_statement.spend.DOMAIN_NULLIFIER := by
    simp [ProverAspis.aspis_statement.spend.DOMAIN_NULLIFIER, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have c8 : PVQM31.CanonM31 8#u32 := by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have c18 : PVQM31.CanonM31 18#u32 := by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have c16 : PVQM31.CanonM31 16#u32 := by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  obtain ⟨q14, hq14, cq14, eq14⟩ := pa_qm31_mul_m31_refines (sh 0) _ (hs.1 0) c_dom_ok
  obtain ⟨q15, hq15, cq15, eq15⟩ := pa_qm31_mul_m31_refines nf _ cnf c_dom_note
  obtain ⟨q16, hq16, cq16, eq16⟩ := pa_qm31_add_refines q14 q15 cq14 cq15
  obtain ⟨q17, hq17, cq17, eq17⟩ := pa_qm31_mul_m31_refines (sh 25) _ (hs.1 25) c_dom_nul
  obtain ⟨dom, hdom, cdom, edom⟩ := pa_qm31_add_refines q16 q17 cq16 cq17
  obtain ⟨q18, hq18, cq18, eq18⟩ := pa_qm31_mul_m31_refines (sh 0) 8#u32 (hs.1 0) c8
  obtain ⟨q19, hq19, cq19, eq19⟩ := pa_qm31_mul_m31_refines nf 18#u32 cnf c18
  obtain ⟨q20, hq20, cq20, eq20⟩ := pa_qm31_add_refines q18 q19 cq18 cq19
  obtain ⟨q21, hq21, cq21, eq21⟩ := pa_qm31_mul_m31_refines (sh 25) 16#u32 (hs.1 25) c16
  obtain ⟨len, hlen, clen, elen⟩ := pa_qm31_add_refines q20 q21 cq20 cq21
  have hrate : ProverAspis.aspis_statement.poseidon2.RATE = 8#usize := by
    simp [ProverAspis.aspis_statement.poseidon2.RATE]
  obtain ⟨q23, hq23, cq23, eq23⟩ := pa_qm31_mul_refines (sl 0) dom (hs.2 0) cdom
  obtain ⟨q24, hq24, cq24, eq24⟩ := pa_qm31_sub_refines
    (init0.val[8]'(by rw [init0.property]; scalar_tac)) q23
    (by rw [einit0 ⟨8, by scalar_tac⟩]; exact cvinit ⟨8, by scalar_tac⟩) cq23
  obtain ⟨init1, hinit1, einit1⟩ := array_update_eq init0 8#usize q24 (by scalar_tac)
  obtain ⟨q26, hq26, cq26, eq26⟩ := pa_qm31_mul_refines (sl 0) len (hs.2 0) clen
  have cinit1_9 : PVQM31.CanonQM31 (init1.val[9]'(by rw [init1.property]; scalar_tac)) := by
    have h9 := einit1 ⟨9, by scalar_tac⟩
    simp only [show (9 : Nat) ≠ (8#usize).val from by scalar_tac, ↓reduceIte] at h9
    rw [h9, einit0 ⟨9, by scalar_tac⟩]; exact cvinit ⟨9, by scalar_tac⟩
  obtain ⟨q27, hq27, cq27, eq27⟩ := pa_qm31_sub_refines
    (init1.val[9]'(by rw [init1.property]; scalar_tac)) q26 cinit1_9 cq26
  obtain ⟨init2, hinit2, einit2⟩ := array_update_eq init1 9#usize q27 (by scalar_tac)
  obtain ⟨q30, hq30, cq30, eq30⟩ := pa_qm31_add_refines q2 (sh 2) cq2 (hs.1 2)
  obtain ⟨q31, hq31, cq31, eq31⟩ := pa_qm31_add_refines q30 (sh 25) cq30 (hs.1 25)
  obtain ⟨q33, hq33, cq33, eq33⟩ := pa_qm31_add_refines q31 (sh 26) cq31 (hs.1 26)
  obtain ⟨q34, hq34, cq34, eq34⟩ := pa_qm31_add_refines q33 (sh 30) cq33 (hs.1 30)
  obtain ⟨c8_0, hc8_0, cc8_0, ec8_0⟩ := pa_qm31_add_refines q34 (sh 31) cq34 (hs.1 31)
  obtain ⟨c2_0, hc2_0, cc2_0, ec2_0⟩ := pa_qm31_add_refines (sh 3) (sh 32) (hs.1 3) (hs.1 32)
  obtain ⟨c8_1, hc8_1, cc8_1, ec8_1⟩ := pa_qm31_add_refines c8_0 p8 cc8_0 cp8
  obtain ⟨c2_1, hc2_1, cc2_1, ec2_1⟩ := pa_qm31_add_refines c2_0 p2 cc2_0 cp2
  obtain ⟨abs_arr, habs, cabs, eabs⟩ := pa_absorption_lanes_literal_refines
    (sl 12) fx c2_1 c8_1 nodes o.z (hs.2 12) cfx cc2_1 cc8_1 cnodes ho.1
  have cinit2 : ∀ j : Fin 16, PVQM31.CanonQM31 (init2.val[j.val]'(by rw [init2.property]; scalar_tac)) := by
    intro j
    rw [einit2 j]
    split_ifs with h9
    · exact cq27
    · rw [einit1 j]
      split_ifs with h8'
      · exact cq24
      · rw [einit0 j]; exact cvinit j
  obtain ⟨pk1, hpk1, cpk1, epk1⟩ :=
    pa_add_preweighted_refines init2 packed 0#usize (by scalar_tac) (by scalar_tac) cinit2 hpack
  obtain ⟨out, hout, cout, eout⟩ :=
    pa_add_preweighted_refines abs_arr pk1 16#usize (by scalar_tac) (by scalar_tac) cabs cpk1
  have hsia : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption
      p o s = ok (init2, abs_arr) := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption
    have hidx0 : Array.index_usize s.high 0#usize = ok (sh 0) := array_index_usize_eq s.high 0#usize (by scalar_tac)
    have hidx1 : Array.index_usize s.high 1#usize = ok (sh 1) := array_index_usize_eq s.high 1#usize (by scalar_tac)
    have hidx2 : Array.index_usize s.high 2#usize = ok (sh 2) := array_index_usize_eq s.high 2#usize (by scalar_tac)
    have hidx3 : Array.index_usize s.high 3#usize = ok (sh 3) := array_index_usize_eq s.high 3#usize (by scalar_tac)
    have hidx25 : Array.index_usize s.high 25#usize = ok (sh 25) := array_index_usize_eq s.high 25#usize (by scalar_tac)
    have hidx26 : Array.index_usize s.high 26#usize = ok (sh 26) := array_index_usize_eq s.high 26#usize (by scalar_tac)
    have hidx27 : Array.index_usize s.high 27#usize = ok (sh 27) := array_index_usize_eq s.high 27#usize (by scalar_tac)
    have hidx28 : Array.index_usize s.high 28#usize = ok (sh 28) := array_index_usize_eq s.high 28#usize (by scalar_tac)
    have hidx29 : Array.index_usize s.high 29#usize = ok (sh 29) := array_index_usize_eq s.high 29#usize (by scalar_tac)
    have hidx30 : Array.index_usize s.high 30#usize = ok (sh 30) := array_index_usize_eq s.high 30#usize (by scalar_tac)
    have hidx31 : Array.index_usize s.high 31#usize = ok (sh 31) := array_index_usize_eq s.high 31#usize (by scalar_tac)
    have hidx32 : Array.index_usize s.high 32#usize = ok (sh 32) := array_index_usize_eq s.high 32#usize (by scalar_tac)
    have hl0 : Array.index_usize s.low 0#usize = ok (sl 0) := array_index_usize_eq s.low 0#usize (by scalar_tac)
    have hl12 : Array.index_usize s.low 12#usize = ok (sl 12) := array_index_usize_eq s.low 12#usize (by scalar_tac)
    have hi0_8 : Array.index_usize init0 8#usize = ok (init0.val[8]'(by rw [init0.property]; scalar_tac)) :=
      array_index_usize_eq init0 8#usize (by scalar_tac)
    have hi1_9 : Array.index_usize init1 9#usize = ok (init1.val[9]'(by rw [init1.property]; scalar_tac)) :=
      array_index_usize_eq init1 9#usize (by scalar_tac)
    have h81 : Std.Usize.wrapping_add 8#usize 1#usize = 9#usize :=
      UScalar.eq_of_val_eq (by rw [usize_wrapping_add_val _ _ (by scalar_tac)]; scalar_tac)
    simp [lift, bind_tc_eq, hnodes, hidx0, hidx1, hidx2, hidx3, hidx25, hidx26, hidx27, hidx28,
      hidx29, hidx30, hidx31, hidx32, hl0, hl12, hrate, h81, hi0_8, hi1_9,
      hq2, hq4, hfc, hivar, hq10, hq11, hfis, hris, hpfull, hq12, hpfor, hinit0,
      hq13, hnf, hq14, hq15, hq16, hq17, hdom, hq18, hq19, hq20, hq21, hlen,
      hq23, hq24, hinit1, hq26, hq27, hinit2, hq30, hq31, hq33, hq34,
      hc8_0, hc2_0, hc8_1, hc2_1, habs, bind_ok]
  refine ⟨out, ?_, cout, ?_⟩
  · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes,
      hsia, hpk1, hout, bind_ok]
  · intro j
    rw [eout j, epk1 j]
    simp only [show (0#usize).val = 0 from rfl, show (16#usize).val = 16 from rfl]
    have hsh_eq : ∀ k : Fin 64,
        AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).high k) = PVQM31.absQM31 (sh k) := by
      intro k; simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]; rfl
    have hsl_eq : ∀ k : Fin 16,
        AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).low k) = PVQM31.absQM31 (sl k) := by
      intro k; simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]; rfl
    have hoz_eq : ∀ k : Fin 16,
        AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).z k) =
        PVQM31.absQM31 (o.z.val[k.val]'(by rw [o.z.property]; scalar_tac)) := by
      intro k; simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]
    have evar' : R0P.scheduleVariantSelectors (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant))
          (PVQM31.absQM31 (sh ⟨27, by omega⟩)) (PVQM31.absQM31 (sh ⟨28, by omega⟩)) (PVQM31.absQM31 (sh ⟨29, by omega⟩)) =
        (PVQM31.absQM31 tf, PVQM31.absQM31 fx, PVQM31.absQM31 p8, PVQM31.absQM31 p2) :=
      evar.symm
    have hinit_eq : ∀ i : Fin 16, PVQM31.absQM31 (init2.val[i.val]'(by rw [init2.property]; scalar_tac)) =
        AspisRefine.Semantic.scheduleInitialValues (trCompiledVariant p.variant) (trOpenings o) (trSelectors s) i := by
      intro i
      unfold AspisRefine.Semantic.scheduleInitialValues
      dsimp only
      simp only [hsh_eq, hsl_eq, hoz_eq, evar']
      have hdom_cast : PVQM31.absQM31 dom =
          (PVQM31.absQM31 (sh 0) * 1095958529 +
            ((PVQM31.absQM31 (sh 1) + PVQM31.absQM31 (sh 30)) + PVQM31.absQM31 tf) * 1095958531) +
            PVQM31.absQM31 (sh 25) * 1095958530 := by
        rw [edom, eq16, eq14, eq15, eq17, enf, eq13,
          semanticBase_eq_natCast, semanticBase_eq_natCast, semanticBase_eq_natCast]
        simp [ProverAspis.aspis_statement.spend.DOMAIN_OWNER_KEY,
          ProverAspis.aspis_statement.spend.DOMAIN_NOTE,
          ProverAspis.aspis_statement.spend.DOMAIN_NULLIFIER]
      have hlen_cast : PVQM31.absQM31 len =
          (PVQM31.absQM31 (sh 0) * 8 +
            ((PVQM31.absQM31 (sh 1) + PVQM31.absQM31 (sh 30)) + PVQM31.absQM31 tf) * 18) +
            PVQM31.absQM31 (sh 25) * 16 := by
        rw [elen, eq20, eq18, eq19, eq21, enf, eq13,
          semanticBase_eq_natCast, semanticBase_eq_natCast, semanticBase_eq_natCast]
        simp
      rw [einit2 i]
      by_cases hi9 : i.val = 9
      · simp only [show (9#usize).val = 9 from rfl, hi9, ↓reduceIte, eq27, eq26, hlen_cast]
        have h9ne8 : ¬(9 = (8#usize).val) := by scalar_tac
        have e1 := einit1 ⟨9, by scalar_tac⟩
        simp only [h9ne8, ↓reduceIte] at e1
        have e0 := einit0 ⟨9, by scalar_tac⟩
        rw [e1, e0, evinit ⟨9, by scalar_tac⟩, efis, eq11, eq10, efc, eq4, eq2]
        have hi9_fin : i = ⟨9, by scalar_tac⟩ := Fin.ext hi9
        subst hi9_fin
        dsimp only [sh, sl]
        simp only [show ¬(9 < 8) from by omega, ↓reduceIte, Fin.val_zero, Fin.val_one,
          show (25 : Fin 64).val = 25 from rfl, show (30 : Fin 64).val = 30 from rfl]
      · simp only [show (9#usize).val = 9 from rfl, hi9, ↓reduceIte]
        rw [einit1 i]
        by_cases hi8 : i.val = 8
        · simp only [show (8#usize).val = 8 from rfl, hi8, ↓reduceIte, eq24, eq23, hdom_cast]
          have e0 := einit0 ⟨8, by scalar_tac⟩
          rw [e0, evinit ⟨8, by scalar_tac⟩, efis, eq11, eq10, efc, eq4, eq2]
          have hi8_fin : i = ⟨8, by scalar_tac⟩ := Fin.ext hi8
          subst hi8_fin
          dsimp only [sh, sl]
          simp only [show ¬(8 < 8) from by omega, ↓reduceIte, Fin.val_zero, Fin.val_one,
            show (25 : Fin 64).val = 25 from rfl, show (30 : Fin 64).val = 30 from rfl]
        · simp only [show (8#usize).val = 8 from rfl, hi8, ↓reduceIte]
          rw [einit0 i, evinit i, efis, eris, eq11, eq10, efc, eq4, eq2, enodes]
          dsimp only [sh, sl]
          simp only [show (25#usize).val = 25 from rfl, show (57#usize).val = 57 from rfl,
            show (4#usize).val = 4 from rfl, show (33#usize).val = 33 from rfl,
            show 25 - 4 = 21 from rfl, show 57 - 33 = 24 from rfl,
            Fin.val_mk, Fin.val_zero, Fin.val_one,
            show (25 : Fin 64).val = 25 from rfl, show (30 : Fin 64).val = 30 from rfl]
    have habs_eq : ∀ i : Fin 16, PVQM31.absQM31 (abs_arr.val[i.val]'(by rw [abs_arr.property]; scalar_tac)) =
        AspisRefine.Semantic.scheduleAbsorptionValues (trCompiledVariant p.variant) (trOpenings o) (trSelectors s) i := by
      intro i
      unfold AspisRefine.Semantic.scheduleAbsorptionValues
      dsimp only
      simp only [hsh_eq, hsl_eq, hoz_eq, evar']
      rw [eabs i, ec2_1, ec2_0, ec8_1, ec8_0, eq34, eq33, eq31, eq30, eq2, enodes]
      simp [show (25#usize).val - (4#usize).val = 21 from rfl,
        show (57#usize).val - (33#usize).val = 24 from rfl]
      rfl
    congr 1
    · congr 1
      congr 1
      apply List.ext_getElem (by simp)
      intro n h1 h2; simp only [List.getElem_ofFn]; exact hinit_eq ⟨n, by simpa using h2⟩
    · congr 1
      apply List.ext_getElem (by simp)
      intro n h1 h2; simp only [List.getElem_ofFn]; exact habs_eq ⟨n, by simpa using h2⟩

/-! ## 3. Path Lanes (`add_path_lanes`, `path_lanes_literal`) -/

private theorem pa_path_lanes_literal_loop_refines
    (pathSel bit : ProverAspis.aspis_core.field.QM31)
    (oz osucc : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hps : PVQM31.CanonQM31 pathSel) (hbit : PVQM31.CanonQM31 bit)
    (hoz : ∀ j : Fin 16, PVQM31.CanonQM31 (oz.val[j.val]'(by rw [oz.property]; scalar_tac)))
    (hos : ∀ j : Fin 16, PVQM31.CanonQM31 (osucc.val[j.val]'(by rw [osucc.property]; scalar_tac))) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 8)
      (acc : Array ProverAspis.aspis_core.field.QM31 17#usize),
      (∀ j : Fin 17, PVQM31.CanonQM31 (acc.val[j.val]'(by rw [acc.property]; scalar_tac))) →
      (∀ j : Fin 8, j.val < s.val →
        PVQM31.absQM31 (acc.val[1 + j.val]'(by rw [acc.property]; scalar_tac)) =
          PVQM31.absQM31 pathSel * (1 - PVQM31.absQM31 bit) *
            (PVQM31.absQM31 (osucc.val[j.val]'(by rw [osucc.property]; scalar_tac)) -
             PVQM31.absQM31 (oz.val[1 + j.val]'(by rw [oz.property]; scalar_tac)))) →
      (∀ j : Fin 8, j.val < s.val →
        PVQM31.absQM31 (acc.val[9 + j.val]'(by rw [acc.property]; scalar_tac)) =
          PVQM31.absQM31 pathSel * PVQM31.absQM31 bit *
            (PVQM31.absQM31 (osucc.val[8 + j.val]'(by rw [osucc.property]; scalar_tac)) -
             PVQM31.absQM31 (oz.val[1 + j.val]'(by rw [oz.property]; scalar_tac)))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 17#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
          { start := s, «end» := 8#usize } pathSel oz osucc bit acc = ok out ∧
        (∀ j : Fin 17, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
        out.val[0]'(by rw [out.property]; scalar_tac) = acc.val[0]'(by rw [acc.property]; scalar_tac) ∧
        (∀ j : Fin 8,
          PVQM31.absQM31 (out.val[1 + j.val]'(by rw [out.property]; scalar_tac)) =
            PVQM31.absQM31 pathSel * (1 - PVQM31.absQM31 bit) *
              (PVQM31.absQM31 (osucc.val[j.val]'(by rw [osucc.property]; scalar_tac)) -
               PVQM31.absQM31 (oz.val[1 + j.val]'(by rw [oz.property]; scalar_tac)))) ∧
        (∀ j : Fin 8,
          PVQM31.absQM31 (out.val[9 + j.val]'(by rw [out.property]; scalar_tac)) =
            PVQM31.absQM31 pathSel * PVQM31.absQM31 bit *
              (PVQM31.absQM31 (osucc.val[8 + j.val]'(by rw [osucc.property]; scalar_tac)) -
               PVQM31.absQM31 (oz.val[1 + j.val]'(by rw [oz.property]; scalar_tac)))) := by
  intro k
  induction k with
  | zero =>
    intro s hk acc cacc hlo hhi
    refine ⟨acc, ?_, cacc, rfl, fun j => hlo j (by omega), fun j => hhi j (by omega)⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
    rw [loop.eq_1]
    have hnext := AspisRefine.usize_range_next_ge s 8#usize (by scalar_tac)
    simp [uncurry,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body,
      hnext]
  | succ k ih =>
    intro s hk acc cacc hlo hhi
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 8#usize (by scalar_tac)
    have hs1_val : (Std.Usize.wrapping_add 1#usize s).val = 1 + s.val :=
      usize_wrapping_add_val 1#usize s (by scalar_tac)
    have hs8_val : (Std.Usize.wrapping_add 8#usize s).val = 8 + s.val :=
      usize_wrapping_add_val 8#usize s (by scalar_tac)
    have hs9_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_add 1#usize 8#usize) s).val = 9 + s.val := by
      have h18 : (Std.Usize.wrapping_add 1#usize 8#usize).val = 9 :=
        usize_wrapping_add_val 1#usize 8#usize (by scalar_tac)
      rw [usize_wrapping_add_val _ _ (by rw [h18]; scalar_tac), h18]
    let cur := oz.val[1 + s.val]'(by rw [oz.property]; scalar_tac)
    let su0 := osucc.val[s.val]'(by rw [osucc.property]; scalar_tac)
    let su8 := osucc.val[8 + s.val]'(by rw [osucc.property]; scalar_tac)
    obtain ⟨q, hq, cq, eq⟩ := pa_qm31_sub_refines ProverAspis.aspis_core.field.QM31.ONE bit canon_qm31_one hbit
    obtain ⟨q1, hq1, cq1, eq1⟩ := pa_qm31_mul_refines pathSel q hps cq
    obtain ⟨q3, hq3, cq3, eq3⟩ := pa_qm31_sub_refines su0 cur (hos ⟨s.val, by omega⟩) (hoz ⟨1 + s.val, by omega⟩)
    obtain ⟨q4, hq4, cq4, eq4⟩ := pa_qm31_mul_refines q1 q3 cq1 cq3
    obtain ⟨p1, hp1, ep1⟩ := array_update_eq acc (Std.Usize.wrapping_add 1#usize s) q4 (by rw [hs1_val]; scalar_tac)
    obtain ⟨q5, hq5, cq5, eq5⟩ := pa_qm31_mul_refines pathSel bit hps hbit
    obtain ⟨q7, hq7, cq7, eq7⟩ := pa_qm31_sub_refines su8 cur (hos ⟨8 + s.val, by omega⟩) (hoz ⟨1 + s.val, by omega⟩)
    obtain ⟨q8, hq8, cq8, eq8⟩ := pa_qm31_mul_refines q5 q7 cq5 cq7
    obtain ⟨p2, hp2, ep2⟩ := array_update_eq p1
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add 1#usize 8#usize) s) q8 (by rw [hs9_val]; scalar_tac)
    have cp2 : ∀ j : Fin 17, PVQM31.CanonQM31 (p2.val[j.val]'(by rw [p2.property]; scalar_tac)) := by
      intro j; rw [ep2 j]; split_ifs
      · exact cq8
      · rw [ep1 j]; split_ifs
        · exact cq4
        · exact cacc j
    have hp2_0 : p2.val[0]'(by rw [p2.property]; scalar_tac) = acc.val[0]'(by rw [acc.property]; scalar_tac) := by
      have e2 := ep2 ⟨0, by scalar_tac⟩
      have e1 := ep1 ⟨0, by scalar_tac⟩
      simp only [hs9_val, hs1_val, show ¬(0 = 9 + s.val) from by omega,
        show ¬(0 = 1 + s.val) from by omega, ↓reduceIte] at e2 e1
      rw [e2, e1]
    have hlo' : ∀ j : Fin 8, j.val < t.val →
        PVQM31.absQM31 (p2.val[1 + j.val]'(by rw [p2.property]; scalar_tac)) =
          PVQM31.absQM31 pathSel * (1 - PVQM31.absQM31 bit) *
            (PVQM31.absQM31 (osucc.val[j.val]'(by rw [osucc.property]; scalar_tac)) -
             PVQM31.absQM31 (oz.val[1 + j.val]'(by rw [oz.property]; scalar_tac))) := by
      intro j hj
      have e2 := ep2 ⟨1 + j.val, by scalar_tac⟩
      have e1 := ep1 ⟨1 + j.val, by scalar_tac⟩
      simp only [hs9_val, hs1_val, show ¬(1 + j.val = 9 + s.val) from by omega, ↓reduceIte] at e2 e1
      rw [e2, e1]
      by_cases hjs : j.val = s.val
      · simp only [show 1 + j.val = 1 + s.val from by omega, ↓reduceIte]
        rw [eq4, eq1, eq, eq3, abs_qm31_one]
        simp only [su0, cur, hjs]
      · simp only [show ¬(1 + j.val = 1 + s.val) from by omega, ↓reduceIte]
        exact hlo j (by omega)
    have hhi' : ∀ j : Fin 8, j.val < t.val →
        PVQM31.absQM31 (p2.val[9 + j.val]'(by rw [p2.property]; scalar_tac)) =
          PVQM31.absQM31 pathSel * PVQM31.absQM31 bit *
            (PVQM31.absQM31 (osucc.val[8 + j.val]'(by rw [osucc.property]; scalar_tac)) -
             PVQM31.absQM31 (oz.val[1 + j.val]'(by rw [oz.property]; scalar_tac))) := by
      intro j hj
      have e2 := ep2 ⟨9 + j.val, by scalar_tac⟩
      simp only [hs9_val] at e2
      rw [e2]
      by_cases hjs : j.val = s.val
      · simp only [show 9 + j.val = 9 + s.val from by omega, ↓reduceIte]
        rw [eq8, eq5, eq7]
        simp only [su8, cur, hjs]
      · simp only [show ¬(9 + j.val = 9 + s.val) from by omega, ↓reduceIte]
        have e1 := ep1 ⟨9 + j.val, by scalar_tac⟩
        simp only [hs1_val, show ¬(9 + j.val = 1 + s.val) from by omega, ↓reduceIte] at e1
        rw [e1]
        exact hhi j (by omega)
    obtain ⟨out, hout, cout, eout0, eoutlo, eouthi⟩ :=
      ih t (by omega) p2 cp2 hlo' hhi'
    refine ⟨out, ?_, cout, by rw [eout0, hp2_0], eoutlo, eouthi⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
    rw [loop.eq_1]
    have hrate : ProverAspis.aspis_statement.poseidon2.RATE = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.RATE]
    have hdig : ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS]
    have hidx_z := array_index_usize_eq oz (Std.Usize.wrapping_add 1#usize s) (by rw [hs1_val]; scalar_tac)
    have hidx_s0 := array_index_usize_eq osucc s (by scalar_tac)
    have hidx_s8 := array_index_usize_eq osucc (Std.Usize.wrapping_add 8#usize s) (by rw [hs8_val]; scalar_tac)
    have hidx_z' : Array.index_usize oz (Std.Usize.wrapping_add 1#usize s) = ok cur := by
      rw [hidx_z]; congr 1; simp only [cur, hs1_val]
    have hidx_s0' : Array.index_usize osucc s = ok su0 := hidx_s0
    have hidx_s8' : Array.index_usize osucc (Std.Usize.wrapping_add 8#usize s) = ok su8 := by
      rw [hidx_s8]; congr 1; simp only [su8, hs8_val]
    have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body
        pathSel oz osucc bit { start := s, «end» := 8#usize } acc =
        ok (.cont ({ start := t, «end» := 8#usize }, p2)) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body
      rw [hnext]
      simp [hrate, hdig, lift, hidx_z', hq, hq1, hidx_s0', hq3, hq4, hp1, hq5, hidx_s8', hq7, hq8, hp2]
    simp only [hbody, bind_ok]
    exact hout

theorem pa_add_path_lanes_refines
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (packed : Array ProverAspis.aspis_core.field.QM31 24#usize)
    (ho : CanonOpenings o) (hs : CanonSelectors s)
    (hpack : ∀ j : Fin 24, PVQM31.CanonQM31 (packed.val[j.val]'(by rw [packed.property]; scalar_tac))) :
    let path := AspisRefine.Semantic.highSum (trSelectors s) 57 6 *
      (((AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).low ⟨1, by scalar_tac⟩) +
         AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).low ⟨5, by scalar_tac⟩)) +
        AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).low ⟨9, by scalar_tac⟩)) +
       AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).low ⟨13, by scalar_tac⟩))
    ∃ out : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes
        packed o s = ok out ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
      (∀ j : Fin 24,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac)) =
          PVQM31.absQM31 (packed.val[j.val]'(by rw [packed.property]; scalar_tac)) +
          AspisRefine.Semantic.packedWindow
            (R0P.pathLanes path (AspisRefine.Semantic.semanticOpenings (trOpenings o))) 32 j.val) := by
  dsimp only
  obtain ⟨qh, hqh, cqh, eqh⟩ := pa_sum_high_one_refines s 57#usize 63#usize (by scalar_tac) hs
  let sl (k : Fin 16) := s.low.val[k.val]'(by rw [s.low.property]; scalar_tac)
  obtain ⟨q3, hq3, cq3, eq3⟩ := pa_qm31_add_refines (sl 1) (sl 5) (hs.2 1) (hs.2 5)
  obtain ⟨q5, hq5, cq5, eq5⟩ := pa_qm31_add_refines q3 (sl 9) cq3 (hs.2 9)
  obtain ⟨q7, hq7, cq7, eq7⟩ := pa_qm31_add_refines q5 (sl 13) cq5 (hs.2 13)
  obtain ⟨psel, hpsel, cpsel, epsel⟩ := pa_qm31_mul_refines qh q7 cqh cq7
  let bit := o.z.val[0]'(by rw [o.z.property]; scalar_tac)
  obtain ⟨q, hq, cq, eq⟩ := pa_qm31_sub_refines bit ProverAspis.aspis_core.field.QM31.ONE (ho.1 0) canon_qm31_one
  obtain ⟨q1, hq1, cq1, eq1⟩ := pa_qm31_mul_refines bit q (ho.1 0) cq
  obtain ⟨q2, hq2, cq2, eq2⟩ := pa_qm31_mul_refines psel q1 cpsel cq1
  obtain ⟨a0, ha0, ea0⟩ := array_update_eq (Array.repeat 17#usize ProverAspis.aspis_core.field.QM31.ZERO)
    0#usize q2 (by scalar_tac)
  have ca0 : ∀ j : Fin 17, PVQM31.CanonQM31 (a0.val[j.val]'(by rw [a0.property]; scalar_tac)) := by
    intro j; rw [ea0 j]; split_ifs
    · exact cq2
    · simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact canon_qm31_zero
  obtain ⟨parr, hparr, cparr, eparr0, eparrlo, eparrhi⟩ :=
    pa_path_lanes_literal_loop_refines psel bit o.z o.succ_z cpsel (ho.1 0) ho.1 ho.2.1
      8 0#usize rfl a0 ca0 (fun _ h => by exfalso; scalar_tac) (fun _ h => by exfalso; scalar_tac)
  have hpll : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal
      psel o = ok parr := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal
    have hdig : ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS]
    have hb0 : Array.index_usize o.z 0#usize = ok bit := array_index_usize_eq o.z 0#usize (by scalar_tac)
    simp only [hb0, hq, hq1, hq2, ha0, hdig, hparr, bind_ok]
  obtain ⟨out, hout, cout, eout⟩ :=
    pa_add_preweighted_refines parr packed 32#usize (by scalar_tac) (by scalar_tac) cparr hpack
  refine ⟨out, ?_, cout, ?_⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes
    have hl1 : Array.index_usize s.low 1#usize = ok (sl 1) := array_index_usize_eq s.low 1#usize (by scalar_tac)
    have hl5 : Array.index_usize s.low 5#usize = ok (sl 5) := array_index_usize_eq s.low 5#usize (by scalar_tac)
    have hl9 : Array.index_usize s.low 9#usize = ok (sl 9) := array_index_usize_eq s.low 9#usize (by scalar_tac)
    have hl13 : Array.index_usize s.low 13#usize = ok (sl 13) := array_index_usize_eq s.low 13#usize (by scalar_tac)
    simp only [lift, bind_tc_eq, hqh, hl1, hl5, hq3, hl9, hq5, hl13, hq7, hpsel, hpll, hout, bind_ok]
  · intro j
    rw [eout j]
    simp only [show (32#usize).val = 32 from rfl]
    congr 1; congr 1
    have hlist : (List.ofFn fun i : Fin (17#usize).val => PVQM31.absQM31 (parr.val[i.val]'(by rw [parr.property]; exact i.isLt))) =
        R0P.pathLanes (PVQM31.absQM31 psel) (AspisRefine.Semantic.semanticOpenings (trOpenings o)) := by
      apply List.ext_getElem
      · simp [R0P.pathLanes]
      · intro i hi1 hi2
        have hi : i < 17 := by simpa using hi1
        rw [List.getElem_ofFn]
        unfold R0P.pathLanes
        have hbit_eq : (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 0 = PVQM31.absQM31 bit := by
          simp [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt,
            mapArray_val, absQM31_tr, bit]
        have hz_eq : ∀ k : Fin 16, (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z k =
            PVQM31.absQM31 (o.z.val[k.val]'(by rw [o.z.property]; scalar_tac)) := by
          intro k; simp [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt,
            mapArray_val, absQM31_tr]
        have hs_eq : ∀ k : Fin 16, (AspisRefine.Semantic.semanticOpenings (trOpenings o)).succ k =
            PVQM31.absQM31 (o.succ_z.val[k.val]'(by rw [o.succ_z.property]; scalar_tac)) := by
          intro k; simp [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt,
            mapArray_val, absQM31_tr]
        by_cases h0 : i = 0
        · subst h0
          have ea00 := ea0 ⟨0, by scalar_tac⟩
          simp only [show (0#usize).val = 0 from rfl, ↓reduceIte] at ea00
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_zero]
          rw [eparr0, ea00, eq2, eq1, eq, abs_qm31_one, hbit_eq]
        · by_cases h1 : i < 9
          · have hlt : i - 1 < 8 := by omega
            rw [List.getElem_append_left (by simp; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_singleton, List.getElem_ofFn]
            have hlo_i := eparrlo ⟨i - 1, hlt⟩
            have hidx_eq : 1 + (i - 1) = i := by omega
            have hparr_eq : parr.val[1 + (i - 1)]'(by rw [parr.property]; scalar_tac) = parr.val[i]'(by rw [parr.property]; scalar_tac) := by
              congr 1
            rw [← hparr_eq, hlo_i, hbit_eq]
            simp only [hs_eq, hz_eq]
            congr 2; congr 1; congr 1; simp only [Fin.val_castLE, Fin.val_addNat, Fin.val_castAdd]; omega
          · have hlt : i - 9 < 8 := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton, List.length_ofFn, List.getElem_ofFn]
            have hhi_i := eparrhi ⟨i - 9, hlt⟩
            have hidx_eq : 9 + (i - 9) = i := by omega
            have hparr_eq : parr.val[9 + (i - 9)]'(by rw [parr.property]; scalar_tac) = parr.val[i]'(by rw [parr.property]; scalar_tac) := by
              congr 1
            rw [← hparr_eq, hhi_i, hbit_eq]
            simp only [hs_eq, hz_eq]
            congr 2; congr 1; congr 1; simp only [Fin.val_castLE, Fin.val_addNat, Fin.val_castAdd]; omega
    rw [hlist]
    congr 1
    rw [epsel, eqh, eq7, eq5, eq3]
    simp only [show (63#usize).val - (57#usize).val = 6 from rfl,
      trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]
    rfl

end PackedBridge
end CpVerif
