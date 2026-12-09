import PlatformWord
import CpAlignStage24Weights

/-!
# Stage 24 (`query` Vector): `Accumulator.new`, `BatchedWeights`, `accumulate_weights`

Refines the query-weight accumulation pipeline of `ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors`:
`Accumulator.new .S2`, `BatchedWeights.new`, `accumulate_weights`, and `BatchedWeights.finish`.
Split from `CpAlignStage24Weights` for fast incremental compilation (~10s).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open AspisV8R15.ExactTowerBase AspisWideTower AspisAcceptance AspisFuture.StageD
open AspisRefine AspisRefine.Relation
open PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.S8
open CpLink CpLink.VerifyBridge CpVerif CpVerif.Reverse

/-! ## Local Aeneas Helpers -/

private theorem pa_m31_one_eq_x1 :
    ProverAspis.aspis_core.field.M31.ONE = AspisX1.aspis_core.field.M31.ONE := by
  unfold ProverAspis.aspis_core.field.M31.ONE AspisX1.aspis_core.field.M31.ONE; rfl

private theorem array_update_ok_q {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (hi : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := by
  unfold Array.update; simp [hi]; apply array_eq_of_val_eq_l; simp

private theorem slice_update_ok_q {α : Type} (s : Slice α) (i : Usize) (x : α)
    (hi : i.val < s.val.length) :
    Slice.update s i x = ok (s.set i x) := by
  unfold Slice.update; simp [hi]; apply Slice.ext; simp

private theorem vec_index_usize_ok_q {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]'hi) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  dsimp only
  obtain ⟨x, hx, hxv⟩ := wp_to_ok_l (@Slice.index_usize_spec T v.slice i hi)
  rw [hx]; exact congrArg ok hxv

private theorem vec_index_mut_usize_ok_q {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]'hi, back) ∧
      ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice
  dsimp only
  have hi' : i.val < v.slice.val.length := hi
  obtain ⟨⟨x, back⟩, hmut, hx, hback⟩ := wp_to_ok_l (@Slice.index_mut_usize_spec T v.slice i hi')
  subst hx
  refine ⟨fun y => { slice := back y }, ?_, ?_⟩
  · unfold core.slice.index.Usize.index_mut
    rw [hmut]; simp [pure]; rfl
  · intro y; rw [hback]; exact Slice.set_val_eq v.slice i y

private theorem slice_index_usize_ok_q {T : Type} (s : Slice T) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  obtain ⟨x, hx, hxv⟩ := wp_to_ok_l (@Slice.index_usize_spec T s i hi)
  rw [hx]; exact congrArg ok hxv

private theorem pa_variant_s2_ne_s1 :
    ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      ProverAspis.transport.Variant.S2 ProverAspis.transport.Variant.S1 = ok false := by
  unfold ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
  simp only [ProverAspis.transport.Variant.read_discriminant]
  congr 1; rw [decide_eq_false_iff_not]; intro h
  have hv := congrArg IScalar.val h; norm_num at hv

/-! ## 5. `Accumulator.new`, `BatchedWeights`, & `accumulate_weights` (`query` Vector) -/

private theorem pa_heap_filled_ok {T : Type} (cInst : core.marker.Copy T)
    (hcl : ∀ v : T, cInst.cloneInst.clone v = ok v)
    (hResPA : PATryReserveExactContents) (hSmallPA : SmallTryReserveOkPA)
    (n : Usize) (hn : n.val ≤ 416) (value : T) :
    ∃ out : alloc.vec.Vec T,
      ProverAspis.aspis_core.r0.heap.filled cInst n value = ok (.Ok out) ∧
      out.val = List.replicate n.val value := by
  unfold ProverAspis.aspis_core.r0.heap.filled
  obtain ⟨v', hv'⟩ := hSmallPA (alloc.vec.Vec.new T) n hn
  have heq := hResPA (alloc.vec.Vec.new T) n (.Ok ()) v' hv'
  subst heq
  rw [hv', bind_ok]
  simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.resize, alloc.vec.Vec.new, hcl value, List.resize]

private theorem pa_m31_reduce_u64_refines (x : U64) :
    ∃ m : ProverAspis.aspis_core.field.M31,
      ProverAspis.aspis_core.field.M31.reduce_u64 x = ok m ∧
      PVQM31.CanonM31 m ∧
      (m.val : ZMod AspisV8R15.ExactTowerBase.P) = (x.val : ZMod AspisV8R15.ExactTowerBase.P) := by
  have hx : x.val < 2 ^ 64 := by
    have := x.hBounds; simp [UScalar.max_def] at this; omega
  have hfold_mod : ∀ n : Nat,
      ((n % 2 ^ 31 + n / 2 ^ 31 : Nat) : ZMod AspisV8R15.ExactTowerBase.P) =
      (n : ZMod AspisV8R15.ExactTowerBase.P) := by
    intro n
    have hdiv : n = n % 2 ^ 31 + 2 ^ 31 * (n / 2 ^ 31) := by omega
    conv_rhs => rw [hdiv]
    push_cast; rw [one_mul]
  unfold ProverAspis.aspis_core.field.M31.reduce_u64 ProverAspis.aspis_core.field.reduce_u64
  simp only [Aeneas.Std.lift, bind_ok]
  have hp_cast : (UScalar.cast .U64 ProverAspis.aspis_core.field.P).val = 2147483647 := by
    unfold ProverAspis.aspis_core.field.P; decide
  have hand_p : ∀ y : U64, (y &&& UScalar.cast .U64 ProverAspis.aspis_core.field.P).val = y.val % 2 ^ 31 := by
    intro y
    simp only [UScalar.val, BitVec.toNat_and]
    change y.val &&& (UScalar.cast .U64 ProverAspis.aspis_core.field.P).val = y.val % 2 ^ 31
    rw [hp_cast, show (2147483647 : Nat) = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hx1_val :
      (U64.wrapping_add (x &&& UScalar.cast .U64 ProverAspis.aspis_core.field.P) (U64.wrapping_shr x 31#u32)).val =
      x.val % 2 ^ 31 + x.val / 2 ^ 31 := by
    have hshr : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := by
      simpa using u64_wrapping_shr_val x 31#u32 (by decide)
    rw [U64.wrapping_add_val_eq, hand_p x, hshr, Nat.mod_eq_of_lt (by simp [UScalar.size_def]; omega)]
  set x1 := U64.wrapping_add (x &&& UScalar.cast .U64 ProverAspis.aspis_core.field.P) (U64.wrapping_shr x 31#u32)
  have hx1_lt : x1.val < 5 * 2 ^ 31 := by rw [hx1_val]; omega
  have hx2_val :
      (U64.wrapping_add (x1 &&& UScalar.cast .U64 ProverAspis.aspis_core.field.P) (U64.wrapping_shr x1 31#u32)).val =
      x1.val % 2 ^ 31 + x1.val / 2 ^ 31 := by
    have hshr : (U64.wrapping_shr x1 31#u32).val = x1.val / 2 ^ 31 := by
      simpa using u64_wrapping_shr_val x1 31#u32 (by decide)
    rw [U64.wrapping_add_val_eq, hand_p x1, hshr, Nat.mod_eq_of_lt (by simp [UScalar.size_def]; omega)]
  set x2 := U64.wrapping_add (x1 &&& UScalar.cast .U64 ProverAspis.aspis_core.field.P) (U64.wrapping_shr x1 31#u32)
  have hx2_le : x2.val ≤ 2 ^ 31 + 4 := by rw [hx2_val]; omega
  set x3 := UScalar.cast .U32 x2
  have hx3_val : x3.val = x2.val := by
    simp only [x3, UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    change x2.val % 2 ^ 32 = x2.val
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hge : x3 ≥ ProverAspis.aspis_core.field.P
  · rw [ite_eq_left hge, bind_ok]
    have hx3_ge : 2147483647 ≤ x3.val := by simpa [ProverAspis.aspis_core.field.P, UScalar.le_equiv] using hge
    have hsub_val : (U32.wrapping_sub x3 ProverAspis.aspis_core.field.P).val = x3.val - 2147483647 := by
      rw [U32.wrapping_sub_val_eq]
      have hsz : UScalar.size .U32 = 2 ^ 32 := by simp [UScalar.size_def]
      have hp32 : (ProverAspis.aspis_core.field.P : U32).val = 2147483647 := by
        unfold ProverAspis.aspis_core.field.P; decide
      rw [hsz, hp32]; omega
    refine ⟨U32.wrapping_sub x3 ProverAspis.aspis_core.field.P, rfl, ?_, ?_⟩
    · change (U32.wrapping_sub x3 ProverAspis.aspis_core.field.P).val < 2147483647
      rw [hsub_val]; omega
    · rw [hsub_val, ← hfold_mod x.val, ← hx1_val, ← hfold_mod x1.val, ← hx2_val, ← hx3_val]
      have hadd : x3.val = (x3.val - 2147483647) + 2147483647 := by omega
      conv_rhs => rw [hadd]
      push_cast; rw [add_zero]
  · rw [ite_eq_right hge, bind_ok]
    have hx3_lt : x3.val < 2147483647 := by
      have : ¬ (2147483647 ≤ x3.val) := by simpa [ProverAspis.aspis_core.field.P, UScalar.le_equiv] using hge
      omega
    refine ⟨x3, rfl, hx3_lt, ?_⟩
    rw [hx3_val, hx2_val, hfold_mod x1.val, hx1_val, hfold_mod x.val]

/-- Algebraic model of a single query's 64-element line basis computed by `accumulate_weights_loop0_loop0`. -/
private def queryBasisVal (node0 : M31Exact) (j : Nat) : M31Exact :=
  ∏ b : Fin 6, if j.testBit b.val then AspisCircleTensorBinding.doubledFactor node0 b.val else 1

private theorem pa_accum_basis_inner_refines
    (node : ProverAspis.aspis_core.field.M31) (hnode : PVQM31.CanonM31 node)
    (n : Usize) (hn : n.val ≤ 32)
    (basis : Array ProverAspis.aspis_core.field.M31 256#usize)
    (hbasis : ∀ j (hj : j < n.val), PVQM31.CanonM31 (basis.val[j]'(by simp; omega))) :
    ∃ out : Array ProverAspis.aspis_core.field.M31 256#usize,
      ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0
        { start := 0#usize, «end» := n } node basis n = ok out ∧
      (∀ j (hj : j < n.val), out.val[j]'(by simp; omega) = basis.val[j]'(by simp; omega)) ∧
      (∀ j (hj : j < n.val), PVQM31.CanonM31 (out.val[n.val + j]'(by simp; omega)) ∧
        AspisRefine.absM31 (out.val[n.val + j]'(by simp; omega)) =
          AspisRefine.absM31 (basis.val[j]'(by simp; omega)) * AspisRefine.absM31 node) := by
  have aux : ∀ (rem : Nat) (k : Usize) (cur : Array ProverAspis.aspis_core.field.M31 256#usize)
      (hsum : k.val + rem = n.val),
      (∀ j (hj : j < n.val), cur.val[j]'(by simp; omega) = basis.val[j]'(by simp; omega)) →
      (∀ j (hj : j < k.val), PVQM31.CanonM31 (cur.val[n.val + j]'(by simp; omega)) ∧
        AspisRefine.absM31 (cur.val[n.val + j]'(by simp; omega)) =
          AspisRefine.absM31 (basis.val[j]'(by simp; omega)) * AspisRefine.absM31 node) →
      ∃ out : Array ProverAspis.aspis_core.field.M31 256#usize,
        ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0
          { start := k, «end» := n } node cur n = ok out ∧
        (∀ j (hj : j < n.val), out.val[j]'(by simp; omega) = basis.val[j]'(by simp; omega)) ∧
        (∀ j (hj : j < n.val), PVQM31.CanonM31 (out.val[n.val + j]'(by simp; omega)) ∧
          AspisRefine.absM31 (out.val[n.val + j]'(by simp; omega)) =
            AspisRefine.absM31 (basis.val[j]'(by simp; omega)) * AspisRefine.absM31 node) := by
    intro rem
    induction rem with
    | zero =>
      intro k cur hsum hlo hhi
      have hkn : k.val = n.val := by omega
      refine ⟨cur, ?_, hlo, by intro j hj; exact hhi j (by omega)⟩
      unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0.body; dsimp only
      have hnext := range_next_none k n (by omega)
      rw [hnext, bind_ok]; exact bind_ok _ _
    | succ r ih =>
      intro k cur hsum hlo hhi
      have hkn : k.val < n.val := by omega
      let k1 := mkUsize (k.val + 1) (by omega)
      have hk1_val : k1.val = k.val + 1 := mkUsize_val _ _
      have hnext := range_next_some k n hkn (by omega)
      have hidx : Array.index_usize cur k = ok (cur.val[k.val]'(by simp; omega)) := by
        simpa [arrayAt] using array_index_usize_ok cur k (by change k.val < 256; omega)
      have cm : PVQM31.CanonM31 (cur.val[k.val]'(by simp; omega)) := by
        rw [hlo k.val hkn]; exact hbasis k.val hkn
      obtain ⟨m1, hm1_x1, cm1, em1⟩ := AspisRefine.m31_mul_refines (cur.val[k.val]'(by simp; omega)) node cm hnode
      rw [← pa_m31_mul_eq_x1] at hm1_x1
      have hnk : (Usize.wrapping_add n k).val = n.val + k.val := by
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
          have := PlatformWord.uscalar_usize_max_ge
          simp only [UScalar.size_def, UScalar.max_def] at *; omega
        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by omega)]
      have hupd : Array.update cur (Usize.wrapping_add n k) m1 = ok (cur.set (Usize.wrapping_add n k) m1) :=
        array_update_ok_q cur (Usize.wrapping_add n k) m1 (by rw [hnk]; change _ < 256; omega)
      set cur1 : Array ProverAspis.aspis_core.field.M31 256#usize := cur.set (Usize.wrapping_add n k) m1
      have hcur1_val : cur1.val = cur.val.set (n.val + k.val) m1 := by
        simp [cur1, Array.set_val_eq, hnk]
      have hcur_len : cur.val.length = 256 := cur.property
      have hcur1_len : cur1.val.length = 256 := cur1.property
      have hlo1 : ∀ j (hj : j < n.val), cur1.val[j]'(by omega) = basis.val[j]'(by simp; omega) := by
        intro j hj
        have hne : n.val + k.val ≠ j := by omega
        have hcl : cur1.val[j]'(by omega) = (cur.val.set (n.val + k.val) m1)[j]'(by rw [List.length_set]; omega) := by
          simp only [hcur1_val]
        rw [hcl, List.getElem_set_ne hne]
        exact hlo j hj
      have hhi1 : ∀ j (hj : j < k1.val), PVQM31.CanonM31 (cur1.val[n.val + j]'(by omega)) ∧
          AspisRefine.absM31 (cur1.val[n.val + j]'(by omega)) =
            AspisRefine.absM31 (basis.val[j]'(by simp; omega)) * AspisRefine.absM31 node := by
        intro j hj
        have hj' : j < k.val + 1 := by omega
        have hcl : cur1.val[n.val + j]'(by omega) = (cur.val.set (n.val + k.val) m1)[n.val + j]'(by rw [List.length_set]; omega) := by
          simp only [hcur1_val]
        rw [hcl]
        by_cases hjk : j < k.val
        · rw [List.getElem_set_ne (by omega : n.val + k.val ≠ n.val + j)]
          exact hhi j hjk
        · have hjeq : j = k.val := by omega
          subst hjeq
          rw [List.getElem_set_self, ← hlo k.val hkn]
          exact ⟨cm1, em1⟩
      obtain ⟨out, hout, hlo_o, hhi_o⟩ := ih k1 cur1 (by omega) hlo1 hhi1
      refine ⟨out, ?_, hlo_o, hhi_o⟩
      have hbody : ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0.body node n
          { start := k, «end» := n } cur = ok (.cont ({ start := k1, «end» := n }, cur1)) := by
        unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0.body
        rw [hnext, bind_ok]
        simp! only [hidx, hm1_x1, Aeneas.Std.lift, hupd, bind_ok]
        rfl
      unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0_loop0 at hout ⊢
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]; dsimp only; exact hout
  exact aux n.val 0#usize basis (by simp) (fun _ _ => rfl) (fun j hj => by simp at hj)

-- expensive: simp over the translated accumulation basis hits the recursion limit
set_option maxRecDepth 2048 in
private theorem pa_accum_basis_refines
    (node0 : ProverAspis.aspis_core.field.M31) (hnode0 : PVQM31.CanonM31 node0) :
    let basis0 : Array ProverAspis.aspis_core.field.M31 256#usize :=
      (Array.repeat 256#usize ProverAspis.aspis_core.field.M31.ZERO).set 0#usize ProverAspis.aspis_core.field.M31.ONE
    ∃ basis : Array ProverAspis.aspis_core.field.M31 256#usize,
      ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0 64#usize node0 basis0 1#usize = ok basis ∧
      ∀ j : Fin 64, PVQM31.CanonM31 (basis.val[j.val]'(by have := j.isLt; simp; omega)) ∧
        AspisRefine.absM31 (basis.val[j.val]'(by have := j.isLt; simp; omega)) = queryBasisVal (AspisRefine.absM31 node0) j.val := by
  intro basis0
  have haux : ∀ (rem step : Nat) (node : ProverAspis.aspis_core.field.M31)
      (cur : Array ProverAspis.aspis_core.field.M31 256#usize) (n : Usize)
      (hsum : step + rem = 6), n.val = 2 ^ step →
      PVQM31.CanonM31 node → AspisRefine.absM31 node = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) step →
      (∀ j (hj : j < 2 ^ step),
        let hj256 : j < cur.val.length := by
          have : 2 ^ step ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : step ≤ 6)
          simp; omega
        PVQM31.CanonM31 (cur.val[j]'hj256) ∧
        AspisRefine.absM31 (cur.val[j]'hj256) =
          ∏ b : Fin 6, if b.val < step ∧ j.testBit b.val then AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) b.val else 1) →
      ∃ out : Array ProverAspis.aspis_core.field.M31 256#usize,
        ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0 64#usize node cur n = ok out ∧
        ∀ j : Fin 64, PVQM31.CanonM31 (out.val[j.val]'(by have := j.isLt; simp; omega)) ∧
          AspisRefine.absM31 (out.val[j.val]'(by have := j.isLt; simp; omega)) = queryBasisVal (AspisRefine.absM31 node0) j.val := by
    intro rem
    induction rem with
    | zero =>
      intro step node cur n hsum hn _ _ hinv
      have hs6 : step = 6 := by omega
      subst hs6
      have hn64 : n.val = 64 := hn
      refine ⟨cur, ?_, fun j => ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0
        rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0.body; dsimp only
        rw [ite_eq_right (by change ¬ n.val < 64; omega), bind_ok]
      · obtain ⟨cj, ej⟩ := hinv j.val j.isLt
        refine ⟨cj, ?_⟩
        rw [ej]; unfold queryBasisVal
        apply Finset.prod_congr rfl; intro b _; simp [b.isLt]
    | succ r ih =>
      intro step node cur n hsum hn cnode enode hinv
      have hs6 : step < 6 := by omega
      have hn32 : n.val ≤ 32 := by rw [hn]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : step ≤ 5)
      have hnlt : n.val < 64 := by omega
      obtain ⟨b1, hb1_ok, hb1_lo, hb1_hi⟩ := pa_accum_basis_inner_refines node cnode n hn32 cur
        (fun j hj => (hinv j (by omega)).1)
      obtain ⟨s, d, node1, hs_x1, hd_x1, hsub_x1, cnode1, enode1⟩ := AspisRefine.final_line_expanded node cnode
      rw [← pa_m31_mul_eq_x1] at hs_x1
      rw [← pa_m31_double_eq_x1] at hd_x1
      rw [← pa_m31_sub_eq_x1, ← pa_m31_one_eq_x1] at hsub_x1
      have enode1' : AspisRefine.absM31 node1 = AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) (step + 1) := by
        rw [enode1, enode]; rfl
      have hn2 : (Usize.wrapping_mul n 2#usize).val = 2 ^ (step + 1) := by
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
          have := PlatformWord.uscalar_usize_max_ge
          simp only [UScalar.size_def, UScalar.max_def] at *; omega
        have hp32 : 2 ^ step ≤ 32 := by rw [← hn]; exact hn32
        rw [Usize.wrapping_mul_val_eq, hn, show (2#usize : Usize).val = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.pow_succ]
      have hinv1 : ∀ j (hj : j < 2 ^ (step + 1)),
          let hj256 : j < b1.val.length := by
            have : 2 ^ (step + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : step + 1 ≤ 6)
            simp; omega
          PVQM31.CanonM31 (b1.val[j]'hj256) ∧
          AspisRefine.absM31 (b1.val[j]'hj256) =
            ∏ b : Fin 6, if b.val < step + 1 ∧ j.testBit b.val then AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) b.val else 1 := by
        intro j hj
        by_cases hjlo : j < 2 ^ step
        · have heq_lo := hb1_lo j (by omega)
          obtain ⟨cj, ej⟩ := hinv j hjlo
          refine ⟨heq_lo ▸ cj, ?_⟩
          rw [heq_lo, ej]
          apply Finset.prod_congr rfl; intro b _
          by_cases hbs : b.val = step
          · have htb : j.testBit step = false := Nat.testBit_lt_two_pow hjlo
            simp [hbs, htb]
          · simp [show (b.val < step + 1) ↔ (b.val < step) by omega]
        · have hjhi : j - n.val < n.val := by rw [Nat.pow_succ] at hj; omega
          obtain ⟨cj, ej⟩ := hb1_hi (j - n.val) hjhi
          have hget : b1.val[j]'(by have : 2 ^ (step + 1) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : step + 1 ≤ 6); simp; omega) =
              b1.val[n.val + (j - n.val)]'(by simp; omega) := by congr 1; omega
          refine ⟨hget ▸ cj, ?_⟩
          rw [hget, ej, (hinv (j - n.val) (by omega)).2, enode]
          have hbit_step : j.testBit step = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
            have h1 : j / 2 ^ step = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at hj; omega)
            rw [h1]
          have hbit_lt : ∀ b < step, j.testBit b = (j - n.val).testBit b := by
            intro b hb
            have hadd : j = (j - n.val) + 2 ^ step := by omega
            conv_lhs => rw [hadd]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdvd : 2 ^ b ∣ 2 ^ step := Nat.pow_dvd_pow 2 (by omega)
            obtain ⟨q, hq⟩ := hdvd
            have hq2 : 2 ∣ q := by
              have h1 : 2 ^ (b + 1) ∣ 2 ^ step := Nat.pow_dvd_pow 2 (by omega)
              rw [Nat.pow_succ, hq] at h1
              exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (by positivity))).mp h1
            obtain ⟨q', rfl⟩ := hq2
            have hdiv : ((j - n.val) + 2 ^ b * (2 * q')) / 2 ^ b = (j - n.val) / 2 ^ b + 2 * q' := by
              rw [Nat.add_mul_div_left _ _ (by positivity)]
            rw [hq, hdiv]; simp [Nat.add_mod]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨step, hs6⟩ : Fin 6))]
          rw [show (if (⟨step, hs6⟩ : Fin 6).val < step + 1 ∧ j.testBit (⟨step, hs6⟩ : Fin 6).val then
              AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) (⟨step, hs6⟩ : Fin 6).val else 1) =
              AspisCircleTensorBinding.doubledFactor (AspisRefine.absM31 node0) step by simp [hbit_step]]
          rw [mul_comm]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨step, hs6⟩ : Fin 6))]
          simp only [lt_self_iff_false, false_and, ↓reduceIte, one_mul]
          apply Finset.prod_congr rfl; intro b hb
          have hne : b.val ≠ step := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
          by_cases hltb : b.val < step
          · simp [hltb, show b.val < step + 1 by omega, hbit_lt b.val hltb]
          · simp [hltb, show ¬ (b.val < step + 1) by omega]
      obtain ⟨out, hout, hout_inv⟩ := ih (step + 1) node1 b1 (Usize.wrapping_mul n 2#usize)
        (by omega) hn2 cnode1 enode1' hinv1
      refine ⟨out, ?_, hout_inv⟩
      unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop0.body; dsimp only
      rw [ite_eq_left (by change n.val < 64; omega), hb1_ok, bind_ok, hs_x1, bind_ok, hd_x1, bind_ok, hsub_x1, bind_ok]
      simp only [Aeneas.Std.lift, bind_ok]
      exact hout
  have hone_c := pa_m31_one_canon
  have hone_abs : AspisRefine.absM31 ProverAspis.aspis_core.field.M31.ONE = 1 := by
    unfold AspisRefine.absM31 ProverAspis.aspis_core.field.M31.ONE; decide
  exact haux 6 0 node0 basis0 1#usize rfl rfl hnode0 rfl (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨by simp [basis0, Array.set_val_eq, hone_c], by simp [basis0, Array.set_val_eq, hone_abs]⟩)

/-- Limb-wise abstraction of a `U64[4]` residue row into `QM31Exact`. -/
private def absRowU64 (row : Array U64 4#usize) : QM31Exact :=
  ⟨⟨((row.val[0]'(by simp)).val : ZMod AspisV8R15.ExactTowerBase.P),
    ((row.val[1]'(by simp)).val : ZMod AspisV8R15.ExactTowerBase.P)⟩,
   ⟨((row.val[2]'(by simp)).val : ZMod AspisV8R15.ExactTowerBase.P),
    ((row.val[3]'(by simp)).val : ZMod AspisV8R15.ExactTowerBase.P)⟩⟩

-- expensive: isDefEq / whnf on the translated residue-row update
set_option maxHeartbeats 800000 in
private theorem pa_update_residue_row_refines
    (row : Array U64 4#usize) (bound : Nat) (hbound : bound ≤ 10737418238 + 3 * 2147483647 * 2147483647)
    (hrow : ∀ c : Fin 4, (row.val[c.val]'(by simp)).val ≤ bound)
    (power : ProverAspis.aspis_core.field.QM31) (hpow : PVQM31.CanonQM31 power)
    (basis : ProverAspis.aspis_core.field.M31) (hbas : PVQM31.CanonM31 basis)
    (flush : Bool) :
    ∃ out : Array U64 4#usize,
      ProverAspis.verifier.update_residue_row row power basis flush = ok out ∧
      (∀ c : Fin 4, (out.val[c.val]'(by simp)).val ≤
        if flush then 10737418238 else bound + 2147483647 * 2147483647) ∧
      absRowU64 out = absRowU64 row + absKQ power * algebraMap M31Exact QM31Exact (AspisRefine.absM31 basis) := by
  let limbs := Array.make 4#usize [power.c0.a, power.c0.b, power.c1.a, power.c1.b]
  have hlimb_lt : ∀ c : Fin 4, (limbs.val[c.val]'(by simp)).val < 2147483647 := by
    intro c; fin_cases c
    · exact hpow.1.1
    · exact hpow.1.2
    · exact hpow.2.1
    · exact hpow.2.2
  have hbas_lt : basis.val < 2147483647 := hbas
  have hnew_val : ∀ c : Fin 4,
      (row.val[c.val]'(by simp)).val + (limbs.val[c.val]'(by simp)).val * basis.val ≤
        bound + 2147483647 * 2147483647 := fun c => by
    have h1 := hrow c
    have h2 : (limbs.val[c.val]'(by simp)).val * basis.val ≤ 2147483647 * 2147483647 :=
      Nat.mul_le_mul (Nat.le_of_lt (hlimb_lt c)) (Nat.le_of_lt hbas_lt)
    omega
  have hnew_u64 : ∀ c : Fin 4,
      (row.val[c.val]'(by simp)).val + (limbs.val[c.val]'(by simp)).val * basis.val < 2 ^ 64 := fun c => by
    have := hnew_val c; omega
  let row1 : Array U64 4#usize := Array.make 4#usize [
    U64.wrapping_add (row.val[0]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from power.c0.a) (core.convert.num.FromU64U32.from basis)),
    U64.wrapping_add (row.val[1]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from power.c0.b) (core.convert.num.FromU64U32.from basis)),
    U64.wrapping_add (row.val[2]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from power.c1.a) (core.convert.num.FromU64U32.from basis)),
    U64.wrapping_add (row.val[3]'(by simp)) (U64.wrapping_mul (core.convert.num.FromU64U32.from power.c1.b) (core.convert.num.FromU64U32.from basis))
  ]
  have hcast_u64 : ∀ u : U32, (core.convert.num.FromU64U32.from u).val = u.val := by
    intro u
    simp only [core.convert.num.FromU64U32.from, UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    have := u.hBounds; simp [UScalar.max_def] at this; exact Nat.mod_eq_of_lt (by omega)
  have hadd_mul : ∀ (r : U64) (a b : U32), r.val + a.val * b.val < 2 ^ 64 →
      (U64.wrapping_add r (U64.wrapping_mul (core.convert.num.FromU64U32.from a)
        (core.convert.num.FromU64U32.from b))).val = r.val + a.val * b.val := by
    intro r a b hlt
    have hsz : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
    rw [U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq, hcast_u64, hcast_u64, hsz,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrow1_val : ∀ c : Fin 4, (row1.val[c.val]'(by simp)).val =
      (row.val[c.val]'(by simp)).val + (limbs.val[c.val]'(by simp)).val * basis.val := by
    intro c
    have hlt := hnew_u64 c
    fin_cases c
    · exact hadd_mul _ _ _ hlt
    · exact hadd_mul _ _ _ hlt
    · exact hadd_mul _ _ _ hlt
    · exact hadd_mul _ _ _ hlt
  have hloop0 : ProverAspis.verifier.update_residue_row_loop0 { start := 0#usize, «end» := 4#usize }
      row basis limbs = ok row1 := by
    have hstep : ∀ (k : Nat) (hk : k < 4) (cur : Array U64 4#usize),
        let ku := mkUsize k (by omega)
        let k1 := mkUsize (k + 1) (by omega)
        ProverAspis.verifier.update_residue_row_loop0.body limbs { start := ku, «end» := 4#usize } cur basis =
          ok (.cont ({ start := k1, «end» := 4#usize },
            cur.set ku (U64.wrapping_add (cur.val[k]'(by simp; omega))
              (U64.wrapping_mul (core.convert.num.FromU64U32.from (limbs.val[k]'(by simp; omega)))
                (core.convert.num.FromU64U32.from basis))), basis)) := by
      intro k hk cur ku k1
      unfold ProverAspis.verifier.update_residue_row_loop0.body
      have hku : ku.val = k := mkUsize_val _ _
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := ku, «end» := 4#usize } =
          ok (some ku, { start := k1, «end» := 4#usize }) := by
        have h := range_next_some ku 4#usize (by rw [hku]; change k < 4; omega) (by decide)
        simpa [ku, k1, hku] using h
      have h1 : ProverAspis.verifier.residue_limb_at cur ku = ok (cur.val[k]'(by simp; omega)) := by
        unfold ProverAspis.verifier.residue_limb_at
        rw [array_index_usize_ok cur ku (by rw [hku]; change k < 4; omega)]
        simp only [arrayAt, hku]
      have h2 : ProverAspis.verifier.power_limb_at limbs ku = ok (limbs.val[k]'(by simp; omega)) := by
        unfold ProverAspis.verifier.power_limb_at
        rw [array_index_usize_ok limbs ku (by rw [hku]; change k < 4; omega)]
        simp only [arrayAt, hku]
      have h3 : ∀ v, Array.update cur ku v = ok (cur.set ku v) := fun v =>
        array_update_ok_q cur ku v (by rw [hku]; change k < 4; omega)
      rw [hnext, bind_ok]
      dsimp only [ku, k1] at h1 h2 h3 ⊢
      simp! only [h1, h2, Aeneas.Std.lift, h3, bind_ok]
    have hend : ∀ cur : Array U64 4#usize,
        ProverAspis.verifier.update_residue_row_loop0.body limbs { start := 4#usize, «end» := 4#usize } cur basis = ok (.done cur) := by
      intro cur
      unfold ProverAspis.verifier.update_residue_row_loop0.body
      have hnext := range_next_none 4#usize 4#usize (by decide)
      rw [hnext, bind_ok]; rfl
    have h0_eq : (0#usize : Usize) = mkUsize 0 (by decide) := UScalar.eq_of_val_eq (by simp [mkUsize_val])
    have h4_eq : mkUsize 4 (by decide) = 4#usize := UScalar.eq_of_val_eq (by simp [mkUsize_val])
    unfold ProverAspis.verifier.update_residue_row_loop0
    rw [h0_eq, loop.eq_1]; dsimp only; rw [hstep 0 (by decide), bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hstep 1 (by decide), bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hstep 2 (by decide), bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hstep 3 (by decide), bind_ok]; dsimp only
    rw [h4_eq, loop.eq_1]; dsimp only; rw [hend, bind_ok]; dsimp only
    congr 1
    apply array_eq_of_val_eq_l
    simp only [Array.set_val_eq, mkUsize_val, row1, limbs]
    rcases row with ⟨l⟩
    cases l with
    | cons r0 l1 => cases l1 with
      | cons r1 l2 => cases l2 with
        | cons r2 l3 => cases l3 with
          | cons r3 l4 => cases l4 with
            | nil => rfl
  have hrow1_abs : absRowU64 row1 = absRowU64 row + absKQ power * algebraMap M31Exact QM31Exact (AspisRefine.absM31 basis) := by
    have h0 := hrow1_val ⟨0, by decide⟩
    have h1 := hrow1_val ⟨1, by decide⟩
    have h2 := hrow1_val ⟨2, by decide⟩
    have h3 := hrow1_val ⟨3, by decide⟩
    simp only [limbs, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    rw [qm31_mul_algebraMap_m31, absKQ_eq_absQM31_tr]
    apply qm31Exact_ext <;>
      simp [absRowU64, h0, h1, h2, h3, trQM31, trCM31, AspisRefine.absQM31, AspisRefine.absCM31, AspisRefine.absM31]
  unfold ProverAspis.verifier.update_residue_row; dsimp only
  rw [hloop0, bind_ok]
  cases flush
  · rw [ite_eq_right (by decide)]
    exact ⟨row1, rfl, fun c => by rw [hrow1_val c]; exact hnew_val c, hrow1_abs⟩
  · rw [ite_eq_left rfl]
    let fold1 : U64 → U64 := fun l => U64.wrapping_add (l &&& 2147483647#u64) (U64.wrapping_shr l 31#u32)
    let row2 : Array U64 4#usize := Array.make 4#usize [
      fold1 (row1.val[0]'(by simp)), fold1 (row1.val[1]'(by simp)),
      fold1 (row1.val[2]'(by simp)), fold1 (row1.val[3]'(by simp))
    ]
    have hloop1_gen : ∀ (a : Array U64 4#usize),
        (do let (iter, back0) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter a
            let (im, back1) ← ProverAspis.verifier.update_residue_row_loop1 iter (fun im1 => im1)
            let im1 := back1 im
            ok (back0 im1)) =
        ok (Array.make 4#usize [fold1 (a.val[0]'(by simp)), fold1 (a.val[1]'(by simp)),
          fold1 (a.val[2]'(by simp)), fold1 (a.val[3]'(by simp))]) := by
      intro a
      have hlen4 : a.to_slice.len.val = 4 := by simp [Array.to_slice, Slice.len]
      have hstep : ∀ (k : Nat) (hk : k < 4) (bk : core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64),
          ProverAspis.verifier.update_residue_row_loop1.body { slice := a.to_slice, i := k } bk =
          ok (.cont ({ slice := a.to_slice, i := k + 1 },
            fun im => bk { slice := im.slice.setAtNat k (fold1 (a.val[k]'(by simp; omega))), i := im.i })) := by
        intro k hk bk
        unfold ProverAspis.verifier.update_residue_row_loop1.body
        simp! only [core.slice.iter.IteratorIterMut.next, hlen4, hk, ↓reduceDIte, Aeneas.Std.lift, bind_ok]
        have hget : a.to_slice[k]'(by simp [Array.to_slice, Slice.length]; omega) = a.val[k]'(by simp; omega) := by
          change a.to_slice.val[k]'(by simp [Array.to_slice]; omega) = a.val[k]'(by simp; omega)
          simp only [Array.to_slice, Slice.from_val]
        rw [hget]
      have hend : ∀ (bk : core.slice.iter.IterMut U64 → core.slice.iter.IterMut U64),
          ProverAspis.verifier.update_residue_row_loop1.body { slice := a.to_slice, i := 4 } bk =
          ok (.done ({ slice := a.to_slice, i := 4 }, bk)) := by
        intro bk
        unfold ProverAspis.verifier.update_residue_row_loop1.body
        simp! only [core.slice.iter.IteratorIterMut.next, hlen4, show ¬ (4 : Nat) < 4 by decide, ↓reduceDIte, bind_ok]
      have hset4 : ∀ (y0 y1 y2 y3 : U64),
          a.from_slice ((((a.to_slice.setAtNat 3 y3).setAtNat 2 y2).setAtNat 1 y1).setAtNat 0 y0) =
          Array.make 4#usize [y0, y1, y2, y3] := by
        intro y0 y1 y2 y3
        apply array_eq_of_val_eq_l
        have hsn : ∀ (s : Slice U64) (i : Nat) (x : U64), (s.setAtNat i x).val = s.val.set i x := fun s i x => by
          simp [Slice.setAtNat]
        have hs3 : ((((a.to_slice.setAtNat 3 y3).setAtNat 2 y2).setAtNat 1 y1).setAtNat 0 y0).val =
            (((a.val.set 3 y3).set 2 y2).set 1 y1).set 0 y0 := by
          simp only [hsn, Array.to_slice, Slice.from_val]
        have hlen : a.val.length = 4 := a.property
        have hlen3 : ((((a.to_slice.setAtNat 3 y3).setAtNat 2 y2).setAtNat 1 y1).setAtNat 0 y0).val.length = (4#usize).val := by
          rw [hs3]; simp [hlen]
        rw [Array.from_slice_val a _ hlen3, hs3, Array.make_val]
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        have hi4 : i < 4 := by simpa using hi2
        interval_cases i <;> simp [hlen]
      unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
        ProverAspis.verifier.update_residue_row_loop1
      simp! only [bind_ok]
      rw [loop.eq_1]; dsimp only; rw [hstep 0 (by decide), bind_ok]; dsimp only
      rw [loop.eq_1]; dsimp only; rw [hstep 1 (by decide), bind_ok]; dsimp only
      rw [loop.eq_1]; dsimp only; rw [hstep 2 (by decide), bind_ok]; dsimp only
      rw [loop.eq_1]; dsimp only; rw [hstep 3 (by decide), bind_ok]; dsimp only
      rw [loop.eq_1]; dsimp only; rw [hend, bind_ok]; dsimp only
      rw [bind_ok]
      generalize fold1 (a.val[0]'(by simp)) = y0
      generalize fold1 (a.val[1]'(by simp)) = y1
      generalize fold1 (a.val[2]'(by simp)) = y2
      generalize fold1 (a.val[3]'(by simp)) = y3
      exact congrArg ok (hset4 y0 y1 y2 y3)
    have hloop1_ok :
        (do let (iter, back0) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter row1
            let (im, back1) ← ProverAspis.verifier.update_residue_row_loop1 iter (fun im1 => im1)
            let im1 := back1 im
            ok (back0 im1)) = ok row2 := hloop1_gen row1
    rw [hloop1_ok]
    have hfold1_val : ∀ x : U64, x.val ≤ 18446744067267100674 →
        (fold1 x).val = x.val % 2 ^ 31 + x.val / 2 ^ 31 ∧ (fold1 x).val ≤ 10737418238 := by
      intro x hx
      have hand : (x &&& 2147483647#u64).val = x.val % 2 ^ 31 := by
        simp only [UScalar.val, BitVec.toNat_and]
        change x.val &&& 2147483647 = x.val % 2 ^ 31
        rw [show (2147483647 : Nat) = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have hshr : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := by
        simpa using u64_wrapping_shr_val _ 31#u32 (by decide)
      have hmod_lt : x.val % 2 ^ 31 < 2147483648 := Nat.mod_lt x.val (by decide)
      have hdiv_le : x.val / 2 ^ 31 ≤ 8589934590 := by
        have h1 : x.val / 2147483648 ≤ 18446744067267100674 / 2147483648 := Nat.div_le_div_right hx
        exact le_trans h1 (by decide)
      have hv : (fold1 x).val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by
        rw [U64.wrapping_add_val_eq, hand, hshr, Nat.mod_eq_of_lt (by simp [UScalar.size_def]; omega)]
      exact ⟨hv, by omega⟩
    have hfold_mod : ∀ n : Nat, ((n % 2 ^ 31 + n / 2 ^ 31 : Nat) : ZMod AspisV8R15.ExactTowerBase.P) =
        (n : ZMod AspisV8R15.ExactTowerBase.P) := by
      intro n
      have hdiv : n = n % 2 ^ 31 + 2 ^ 31 * (n / 2 ^ 31) := by omega
      conv_rhs => rw [hdiv]
      push_cast; rw [one_mul]
    have hrow1_bd : ∀ c : Fin 4, (row1.val[c.val]'(by simp)).val ≤ 18446744067267100674 := fun c => by
      have h1 := hnew_val c; have h2 := hrow1_val c; omega
    have hb0 := (hfold1_val (row1.val[0]'(by simp)) (hrow1_bd ⟨0, by decide⟩)).2
    have hb1 := (hfold1_val (row1.val[1]'(by simp)) (hrow1_bd ⟨1, by decide⟩)).2
    have hb2 := (hfold1_val (row1.val[2]'(by simp)) (hrow1_bd ⟨2, by decide⟩)).2
    have hb3 := (hfold1_val (row1.val[3]'(by simp)) (hrow1_bd ⟨3, by decide⟩)).2
    refine ⟨row2, rfl, fun c => ?_, ?_⟩
    · fin_cases c
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
    · rw [← hrow1_abs]
      have hc0 := (hfold1_val (row1.val[0]'(by simp)) (hrow1_bd ⟨0, by decide⟩)).1
      have hc1 := (hfold1_val (row1.val[1]'(by simp)) (hrow1_bd ⟨1, by decide⟩)).1
      have hc2 := (hfold1_val (row1.val[2]'(by simp)) (hrow1_bd ⟨2, by decide⟩)).1
      have hc3 := (hfold1_val (row1.val[3]'(by simp)) (hrow1_bd ⟨3, by decide⟩)).1
      apply qm31Exact_ext <;>
        simp only [absRowU64, row2, Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ,
          hc0, hc1, hc2, hc3, hfold_mod]

private theorem pa_batched_weights_new_zero
    (hResPA : PATryReserveExactContents) (hSmallPA : SmallTryReserveOkPA) :
    ∃ (a0 : ProverAspis.verifier.Accumulator) (bw0 : ProverAspis.verifier.BatchedWeights),
      ProverAspis.verifier.Accumulator.new ProverAspis.transport.Variant.S2 = ok (.Ok a0) ∧
      ProverAspis.verifier.BatchedWeights.new (alloc.vec.Vec.deref a0.weights) = ok (.Ok bw0) ∧
      a0.weights.val.length = 64 ∧
      a0.power = ProverAspis.aspis_core.field.QM31.ONE ∧
      a0.next = 0#usize ∧
      bw0.raw.val = List.replicate 64 (Array.repeat 4#usize 0#u64) ∧
      bw0.terms = 0#usize := by
  obtain ⟨w0, hw0, hw0_rep⟩ := pa_heap_filled_ok ProverAspis.aspis_core.field.QM31.Insts.CoreMarkerCopy (fun _ => rfl)
    hResPA hSmallPA 64#usize (by decide) ProverAspis.aspis_core.field.QM31.ZERO
  have hflen : ProverAspis.transport.Variant.S2.final_len = ok 64#usize := by
    unfold ProverAspis.transport.Variant.final_len ProverAspis.transport.Variant.folds
    rw [pa_variant_s2_ne_s1, bind_ok, ite_eq_right (by decide), bind_ok]
    simp only [Aeneas.Std.lift, bind_ok]
    congr 1; apply UScalar.eq_of_val_eq
    have hmul : (Usize.wrapping_mul 2#usize 2#usize).val = 4 := by
      have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
        have := PlatformWord.uscalar_usize_max_ge; simp only [UScalar.size_def, UScalar.max_def] at *; omega
      rw [Usize.wrapping_mul_val_eq, show (2#usize : Usize).val = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hc : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize 2#usize)).val = 4 := by
      simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      change (Usize.wrapping_mul 2#usize 2#usize).val % 2 ^ 32 = 4; rw [hmul]
    rw [usize_wrapping_shr_val 1024#usize _ (by omega), hc]; decide
  have hacc_ok : ProverAspis.verifier.Accumulator.new ProverAspis.transport.Variant.S2 =
      ok (.Ok { weights := w0, rhs := ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO,
                power := ProverAspis.aspis_core.field.QM31.ONE, next := 0#usize }) := by
    unfold ProverAspis.verifier.Accumulator.new
    rw [hflen, bind_ok, hw0, bind_ok]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  set a0 : ProverAspis.verifier.Accumulator :=
    { weights := w0, rhs := ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO,
      power := ProverAspis.aspis_core.field.QM31.ONE, next := 0#usize }
  have ha0_len : a0.weights.val.length = 64 := by simp [a0, hw0_rep]
  obtain ⟨r0, hr0, hr0_rep⟩ := pa_heap_filled_ok
    (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
    (fun a => by
      obtain ⟨a', ha', heq⟩ := wp_to_ok_l
        (core.array.CloneArray.clone_spec core.clone.CloneU64 a (fun _ _ => rfl))
      exact heq ▸ ha')
    hResPA hSmallPA 64#usize (by decide) (Array.repeat 4#usize 0#u64)
  have hloop : ∀ (rem : Nat) (idx : Usize) (cur : alloc.vec.Vec (Array U64 4#usize)),
      idx.val + rem = 64 → cur.val = List.replicate 64 (Array.repeat 4#usize 0#u64) →
      ProverAspis.verifier.BatchedWeights.new_loop (alloc.vec.Vec.deref a0.weights) cur idx = ok cur := by
    intro rem
    induction rem with
    | zero =>
      intro idx cur hsum _
      unfold ProverAspis.verifier.BatchedWeights.new_loop
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.BatchedWeights.new_loop.body; dsimp only
      have hlen : Slice.len (alloc.vec.Vec.deref a0.weights) = 64#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, alloc.vec.Vec.deref, ha0_len]
      rw [hlen, ite_eq_right (by change ¬ idx.val < 64; omega), bind_ok]
    | succ r ih =>
      intro idx cur hsum hrep
      have hlt : idx.val < 64 := by omega
      have hclen : cur.val.length = 64 := by simp [hrep]
      have hlen : Slice.len (alloc.vec.Vec.deref a0.weights) = 64#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, alloc.vec.Vec.deref, ha0_len]
      have hw_idx : Slice.index_usize (alloc.vec.Vec.deref a0.weights) idx =
          ok ProverAspis.aspis_core.field.QM31.ZERO := by
        rw [slice_index_usize_ok_q _ idx (by simp [alloc.vec.Vec.deref, ha0_len, hlt])]
        simp only [alloc.vec.Vec.deref, Slice.from_val, a0, hw0_rep, List.getElem_replicate]
      obtain ⟨back, hcur_mut, hback⟩ := vec_index_mut_usize_ok_q cur idx (by omega)
      have hzero_arr : Array.make 4#usize
          [UScalar.cast .U64 ProverAspis.aspis_core.field.QM31.ZERO.c0.a,
           UScalar.cast .U64 ProverAspis.aspis_core.field.QM31.ZERO.c0.b,
           UScalar.cast .U64 ProverAspis.aspis_core.field.QM31.ZERO.c1.a,
           UScalar.cast .U64 ProverAspis.aspis_core.field.QM31.ZERO.c1.b] = Array.repeat 4#usize 0#u64 := by
        unfold ProverAspis.aspis_core.field.QM31.ZERO
        apply array_eq_of_val_eq_l; decide
      have hset_eq : back (Array.repeat 4#usize 0#u64) = cur := by
        apply alloc.vec.Vec.ext
        rw [hback, hrep, List.set_replicate_self]
      unfold ProverAspis.verifier.BatchedWeights.new_loop
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.BatchedWeights.new_loop.body; dsimp only
      rw [hlen, ite_eq_left (by change idx.val < 64; omega), hw_idx, bind_ok]
      simp! only [Aeneas.Std.lift, hcur_mut, hzero_arr, hset_eq, bind_ok]
      exact ih (Usize.wrapping_add idx 1#usize) cur (by rw [usize_add1_val idx hlt]; omega) hrep
  have hbw_ok : ProverAspis.verifier.BatchedWeights.new (alloc.vec.Vec.deref a0.weights) =
      ok (.Ok { raw := r0, terms := 0#usize }) := by
    unfold ProverAspis.verifier.BatchedWeights.new; dsimp only
    have hlen : Slice.len (alloc.vec.Vec.deref a0.weights) = 64#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, alloc.vec.Vec.deref, ha0_len]
    rw [hlen, hr0, bind_ok]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hloop 64 0#usize r0 rfl hr0_rep, bind_ok]
  exact ⟨a0, { raw := r0, terms := 0#usize }, hacc_ok, hbw_ok, ha0_len, rfl, rfl, hr0_rep, rfl⟩

/-- **Stage 24 `query` vector**: `Accumulator.new .S2` + `BatchedWeights.new` +
`accumulate_weights` + `BatchedWeights.finish` ALL succeed and return a 64-element canonical
`Vec QM31` whose embedded entries equal `qweight eK (absKQ p.rho) (basisE eK q22)`! -/
theorem pa_accumulate_weights_finish_refines
    (hResPA : PATryReserveExactContents) (hSmallPA : SmallTryReserveOkPA)
    (p : ProverAspis.verifier.Prepared) (g : ProverAspis.verifier.QueryGeometry)
    (q22 : Fin 22 → Fin 262144)
    (hq : ∀ i : Fin 22, (p.queries.val.getD i.val 0#u32).val = (q22 i).val)
    (hgs : g.start = 0#usize)
    (hgl : 22 ≤ g.line_z.val.length)
    (hgeom : ∀ i : Fin 22,
      PVQM31.CanonM31 (g.line_z.val[i.val]'(by have := i.isLt; omega)) ∧
      AspisRefine.absM31 (g.line_z.val[i.val]'(by have := i.isLt; omega)) =
        AspisRefine.modelGeometry (q22 i) ⟨4, by decide⟩)
    (hrho : PVQM31.CanonQM31 p.rho) :
    ∃ (a0 : ProverAspis.verifier.Accumulator) (bw0 : ProverAspis.verifier.BatchedWeights)
      (a1 : ProverAspis.verifier.Accumulator) (bw1 : ProverAspis.verifier.BatchedWeights)
      (s2 : Slice ProverAspis.aspis_core.field.QM31),
      ProverAspis.verifier.Accumulator.new ProverAspis.transport.Variant.S2 = ok (.Ok a0) ∧
      ProverAspis.verifier.BatchedWeights.new (alloc.vec.Vec.deref a0.weights) = ok (.Ok bw0) ∧
      ProverAspis.verifier.candidate.one_tx.accumulate_weights p a0 g bw0 = ok (a1, bw1) ∧
      ProverAspis.verifier.BatchedWeights.finish bw1 (alloc.vec.Vec.deref a1.weights) = ok s2 ∧
      ∃ (hs2_len : s2.val.length = 64),
      AllCanonQM31 s2.val ∧
      ∀ j : Fin 64,
        AspisR1.LiteralOpeningView.eK (absKQ (s2.val[j.val]'(by have := j.isLt; omega))) =
          qweight AspisR1.LiteralOpeningView.eK (absKQ p.rho)
            (AspisAcceptance.basisE AspisR1.LiteralOpeningView.eK q22) j.val := by
  obtain ⟨a0, bw0, ha0_ok, hbw0_ok, ha0_len, ha0_pow, ha0_next, hbw0_raw, hbw0_terms⟩ :=
    pa_batched_weights_new_zero hResPA hSmallPA
  -- Inner push loop over `j = 0..63` for one query
  have hpush_loop : ∀ (qpow : ProverAspis.aspis_core.field.QM31)
      (basis : Array ProverAspis.aspis_core.field.M31 256#usize)
      (bw : ProverAspis.verifier.BatchedWeights) (bound : Nat),
      PVQM31.CanonQM31 qpow →
      (∀ j : Fin 64, PVQM31.CanonM31 (basis.val[j.val]'(by have := j.isLt; simp; omega))) →
      ∀ (hlen : bw.raw.val.length = 64),
      bound ≤ 10737418238 + 3 * 2147483647 * 2147483647 →
      (∀ (j : Fin 64) (c : Fin 4), ((bw.raw.val[j.val]'(by have := j.isLt; omega)).val[c.val]'(by simp)).val ≤ bound) →
      ∃ bw' : ProverAspis.verifier.BatchedWeights,
        ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1
          { start := 0#usize, «end» := 64#usize } qpow bw basis = ok bw' ∧
        ∃ (hlen' : bw'.raw.val.length = 64), bw'.terms = bw.terms ∧
        (∀ (j : Fin 64) (c : Fin 4), ((bw'.raw.val[j.val]'(by have := j.isLt; omega)).val[c.val]'(by simp)).val ≤
          if (bw.terms &&& 3#usize) = 3#usize then 10737418238 else bound + 2147483647 * 2147483647) ∧
        (∀ j : Fin 64, absRowU64 (bw'.raw.val[j.val]'(by have := j.isLt; omega)) =
          absRowU64 (bw.raw.val[j.val]'(by have := j.isLt; omega)) +
          absKQ qpow * algebraMap M31Exact QM31Exact (AspisRefine.absM31 (basis.val[j.val]'(by have := j.isLt; simp; omega)))) := by
    intro qpow basis bw bound hqpow hbas hlen hbd hrows
    have aux : ∀ (rem : Nat) (k : Usize) (cur : ProverAspis.verifier.BatchedWeights),
        k.val + rem = 64 → ∀ (hclen : cur.raw.val.length = 64), cur.terms = bw.terms →
        (∀ j : Fin 64, j.val ≥ k.val → cur.raw.val[j.val]'(by have := j.isLt; omega) = bw.raw.val[j.val]'(by have := j.isLt; omega)) →
        (∀ j : Fin 64, j.val < k.val →
          (∀ c : Fin 4, ((cur.raw.val[j.val]'(by have := j.isLt; omega)).val[c.val]'(by simp)).val ≤
            if (bw.terms &&& 3#usize) = 3#usize then 10737418238 else bound + 2147483647 * 2147483647) ∧
          absRowU64 (cur.raw.val[j.val]'(by have := j.isLt; omega)) =
            absRowU64 (bw.raw.val[j.val]'(by have := j.isLt; omega)) +
            absKQ qpow * algebraMap M31Exact QM31Exact (AspisRefine.absM31 (basis.val[j.val]'(by have := j.isLt; simp; omega)))) →
        ∃ bw' : ProverAspis.verifier.BatchedWeights,
          ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1
            { start := k, «end» := 64#usize } qpow cur basis = ok bw' ∧
          ∃ (hlen' : bw'.raw.val.length = 64), bw'.terms = bw.terms ∧
          (∀ (j : Fin 64) (c : Fin 4), ((bw'.raw.val[j.val]'(by have := j.isLt; omega)).val[c.val]'(by simp)).val ≤
            if (bw.terms &&& 3#usize) = 3#usize then 10737418238 else bound + 2147483647 * 2147483647) ∧
          (∀ j : Fin 64, absRowU64 (bw'.raw.val[j.val]'(by have := j.isLt; omega)) =
            absRowU64 (bw.raw.val[j.val]'(by have := j.isLt; omega)) +
            absKQ qpow * algebraMap M31Exact QM31Exact (AspisRefine.absM31 (basis.val[j.val]'(by have := j.isLt; simp; omega)))) := by
      intro rem
      induction rem with
      | zero =>
        intro k cur hsum hclen hct _ hlo
        have hk64 : k.val = 64 := by omega
        refine ⟨cur, ?_, hclen, hct, fun j c => (hlo j (by have := j.isLt; omega)).1 c, fun j => (hlo j (by have := j.isLt; omega)).2⟩
        unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1
        rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1.body; dsimp only
        have hnext := range_next_none k 64#usize (by rw [hk64]; decide)
        rw [hnext, bind_ok]; exact bind_ok _ _
      | succ r ih =>
        intro k cur hsum hclen hct hhi hlo
        have hk64 : k.val < 64 := by omega
        let k1 := mkUsize (k.val + 1) (by omega)
        have hk1_val : k1.val = k.val + 1 := mkUsize_val _ _
        have hnext := range_next_some k 64#usize hk64 (by decide)
        have hbas_idx : Array.index_usize basis k = ok (basis.val[k.val]'(by simp; omega)) := by
          simpa [arrayAt] using array_index_usize_ok basis k (by change k.val < 256; omega)
        have hcur_k : cur.raw.val[k.val]'(by omega) = bw.raw.val[k.val]'(by omega) := hhi ⟨k.val, hk64⟩ (le_refl _)
        obtain ⟨row_new, hupd_row, hrow_bd, hrow_abs⟩ := pa_update_residue_row_refines
          (cur.raw.val[k.val]'(by omega)) bound hbd (fun c => by rw [hcur_k]; exact hrows ⟨k.val, hk64⟩ c)
          qpow hqpow (basis.val[k.val]'(by simp; omega)) (hbas ⟨k.val, hk64⟩) (decide ((bw.terms &&& 3#usize) = 3#usize))
        obtain ⟨back, hmut, hback⟩ := vec_index_mut_usize_ok_q cur.raw k (by omega)
        set cur1 : ProverAspis.verifier.BatchedWeights := { raw := back row_new, terms := cur.terms }
        have hcur1_val : cur1.raw.val = cur.raw.val.set k.val row_new := hback row_new
        have hcur1_len : cur1.raw.val.length = 64 := by rw [hcur1_val, List.length_set, hclen]
        have hpush_ok : ProverAspis.verifier.BatchedWeights.push cur k qpow (basis.val[k.val]'(by simp; omega)) = ok cur1 := by
          unfold ProverAspis.verifier.BatchedWeights.push
          simp! only [Aeneas.Std.lift, hmut, hct, hupd_row, bind_ok]
          rw [← hct]
        have hhi1 : ∀ j : Fin 64, j.val ≥ k1.val → cur1.raw.val[j.val]'(by have := j.isLt; omega) = bw.raw.val[j.val]'(by have := j.isLt; omega) := by
          intro j hj
          have hne : k.val ≠ j.val := by omega
          have hcl : cur1.raw.val[j.val]'(by have := j.isLt; omega) = (cur.raw.val.set k.val row_new)[j.val]'(by have := j.isLt; simp [hclen, j.isLt]) := by
            simp only [hcur1_val]
          rw [hcl, List.getElem_set_ne hne]
          exact hhi j (by omega)
        have hlo1 : ∀ j : Fin 64, j.val < k1.val →
            (∀ c : Fin 4, ((cur1.raw.val[j.val]'(by have := j.isLt; omega)).val[c.val]'(by simp)).val ≤
              if (bw.terms &&& 3#usize) = 3#usize then 10737418238 else bound + 2147483647 * 2147483647) ∧
            absRowU64 (cur1.raw.val[j.val]'(by have := j.isLt; omega)) =
              absRowU64 (bw.raw.val[j.val]'(by have := j.isLt; omega)) +
              absKQ qpow * algebraMap M31Exact QM31Exact (AspisRefine.absM31 (basis.val[j.val]'(by have := j.isLt; simp; omega))) := by
          intro j hj
          have hcl : cur1.raw.val[j.val]'(by have := j.isLt; omega) = (cur.raw.val.set k.val row_new)[j.val]'(by have := j.isLt; simp [hclen, j.isLt]) := by
            simp only [hcur1_val]
          rw [hcl]
          by_cases hjk : j.val < k.val
          · rw [List.getElem_set_ne (by omega : k.val ≠ j.val)]
            exact hlo j hjk
          · have hjeq : j.val = k.val := by omega
            have hjfin : j = ⟨k.val, hk64⟩ := Fin.ext hjeq
            subst hjfin
            rw [List.getElem_set_self]
            refine ⟨fun c => ?_, by rw [hrow_abs, hcur_k]⟩
            have := hrow_bd c
            by_cases hfl : (bw.terms &&& 3#usize) = 3#usize
            · simpa [hfl] using this
            · simpa [hfl] using this
        obtain ⟨bw', hbw', hblen', hbt', hbbd', hbabs'⟩ := ih k1 cur1 (by omega) hcur1_len hct hhi1 hlo1
        refine ⟨bw', ?_, hblen', hbt', hbbd', hbabs'⟩
        have hbody : ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1.body qpow basis
            { start := k, «end» := 64#usize } cur = ok (.cont ({ start := k1, «end» := 64#usize }, cur1)) := by
          unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1.body
          rw [hnext, bind_ok]
          simp! only [hbas_idx, hpush_ok, bind_ok]
          rfl
        unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0_loop1 at hbw' ⊢
        rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]; dsimp only; exact hbw'
    exact aux 64 0#usize bw rfl hlen rfl (fun _ _ => rfl) (fun j hj => by simp at hj)
  -- Outer loop over 22 queries
  have houter : ∀ (rem : Nat) (k : Usize) (qpow : ProverAspis.aspis_core.field.QM31)
      (idx : Usize) (bw : ProverAspis.verifier.BatchedWeights),
      k.val + rem = 22 → bw.terms.val = k.val → ∀ (hblen : bw.raw.val.length = 64),
      PVQM31.CanonQM31 qpow → absKQ qpow = (absKQ p.rho) ^ k.val →
      (∀ (j : Fin 64) (c : Fin 4), ((bw.raw.val[j.val]'(by have := j.isLt; omega)).val[c.val]'(by simp)).val ≤
        10737418238 + (k.val % 4) * (2147483647 * 2147483647)) →
      (∀ j : Fin 64, absRowU64 (bw.raw.val[j.val]'(by have := j.isLt; omega)) =
        ∑ i ∈ Finset.range k.val,
          if hi : i < 22 then
            (absKQ p.rho) ^ i *
            algebraMap M31Exact QM31Exact (queryBasisVal (2 * (AspisRefine.modelGeometry (q22 ⟨i, hi⟩) ⟨4, by decide⟩) ^ 2 - 1) j.val)
          else 0) →
      ∃ (q_end : ProverAspis.aspis_core.field.QM31) (i_end : Usize) (bw1 : ProverAspis.verifier.BatchedWeights),
        ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0
          { start := k, «end» := 22#usize } p qpow idx g bw 64#usize = ok (q_end, i_end, bw1) ∧
        ∃ (hblen1 : bw1.raw.val.length = 64),
        (∀ j : Fin 64, absRowU64 (bw1.raw.val[j.val]'(by have := j.isLt; omega)) =
          ∑ i : Fin 22, (absKQ p.rho) ^ i.val *
            algebraMap M31Exact QM31Exact (queryBasisVal (2 * (AspisRefine.modelGeometry (q22 i) ⟨4, by decide⟩) ^ 2 - 1) j.val)) := by
    intro rem
    induction rem with
    | zero =>
      intro k qpow idx bw hsum hbt hblen _ _ hbd habs
      have hk22 : k.val = 22 := by omega
      refine ⟨qpow, idx, bw, ?_, hblen, fun j => ?_⟩
      · unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0
        rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0.body; dsimp only
        have hnext := range_next_none k 22#usize (by rw [hk22]; decide)
        rw [hnext, bind_ok]; exact bind_ok _ _
      · rw [habs j, hk22, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    | succ r ih =>
      intro k qpow idx bw hsum hbt hblen hcq heq_q hbd habs
      have hk22 : k.val < 22 := by omega
      let k1 := mkUsize (k.val + 1) (by omega)
      have hk1_val : k1.val = k.val + 1 := mkUsize_val _ _
      have hnext := range_next_some k 22#usize hk22 (by decide)
      have hsub0 : Usize.wrapping_sub k g.start = k := by
        rw [hgs]; apply UScalar.eq_of_val_eq
        rw [usize_sub_val k 0#usize (by simp)]; simp
      have hgz : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ProverAspis.aspis_core.field.M31)
          g.line_z k = ok (g.line_z.val[k.val]'(by omega)) :=
        vec_index_usize_ok_q g.line_z k (by omega)
      obtain ⟨cz, ez⟩ := hgeom ⟨k.val, hk22⟩
      obtain ⟨s, d, node0, hs_x1, hd_x1, hsub_x1, cnode0, enode0⟩ :=
        AspisRefine.final_line_expanded (g.line_z.val[k.val]'(by omega)) cz
      rw [← pa_m31_mul_eq_x1] at hs_x1
      rw [← pa_m31_double_eq_x1] at hd_x1
      rw [← pa_m31_sub_eq_x1, ← pa_m31_one_eq_x1] at hsub_x1
      have hupd0 : Array.update (Array.repeat 256#usize ProverAspis.aspis_core.field.M31.ZERO)
          0#usize ProverAspis.aspis_core.field.M31.ONE =
          ok ((Array.repeat 256#usize ProverAspis.aspis_core.field.M31.ZERO).set 0#usize ProverAspis.aspis_core.field.M31.ONE) :=
        array_update_ok_q _ 0#usize _ (by decide)
      obtain ⟨basis1, hbas1_ok, hbas1_inv⟩ := pa_accum_basis_refines node0 cnode0
      have hbd_le : 10737418238 + (k.val % 4) * (2147483647 * 2147483647) ≤
          10737418238 + 3 * 2147483647 * 2147483647 := by
        have hmul := Nat.mul_le_mul_right (2147483647 * 2147483647) (show k.val % 4 ≤ 3 by omega)
        omega
      obtain ⟨bw_p, hbw_p_ok, hbw_p_len, hbw_p_t, hbw_p_bd, hbw_p_abs⟩ :=
        hpush_loop qpow basis1 bw (10737418238 + (k.val % 4) * (2147483647 * 2147483647))
          hcq (fun j => (hbas1_inv j).1) hblen hbd_le hbd
      obtain ⟨q1, hq1_pa, hq1_x1, cq1⟩ := pa_qm31_mul_eq_x1 qpow p.rho hcq hrho
      have eq1 : absKQ q1 = (absKQ p.rho) ^ (k.val + 1) := by
        obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.qm31_mul_refines (trQM31 qpow) (trQM31 p.rho)
          (canonQM31_tr qpow hcq) (canonQM31_tr p.rho hrho)
        have htr : trQM31 q1 = zx := Result.ok_injective (hq1_x1.symm.trans hzx)
        rw [absKQ_eq_absQM31_tr q1, htr, ezx, ← absKQ_eq_absQM31_tr, ← absKQ_eq_absQM31_tr, heq_q, pow_succ]
      set bw_next : ProverAspis.verifier.BatchedWeights :=
        { bw_p with terms := Usize.wrapping_add bw_p.terms 1#usize }
      have hbt_next : bw_next.terms.val = k1.val := by
        simp only [bw_next, hbw_p_t, hk1_val]
        rw [usize_add1_val bw.terms (by omega), hbt]
      have hbd_next : ∀ (j : Fin 64) (c : Fin 4),
          ((bw_next.raw.val[j.val]'(by have := j.isLt; simp [bw_next, hbw_p_len])).val[c.val]'(by simp)).val ≤
          10737418238 + (k1.val % 4) * (2147483647 * 2147483647) := by
        intro j c
        have hb0 := hbw_p_bd j c
        have hand3 : (bw.terms &&& 3#usize).val = k.val % 4 := by
          simp only [UScalar.val, BitVec.toNat_and]
          change bw.terms.val &&& 3 = _
          rw [hbt, show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          rfl
        by_cases hfl : (bw.terms &&& 3#usize) = 3#usize
        · have hmod3 : k.val % 4 = 3 := by have := congrArg UScalar.val hfl; rw [hand3] at this; exact this
          have hk1mod : k1.val % 4 = 0 := by omega
          simp only [bw_next, hfl, ↓reduceIte, hk1mod, Nat.zero_mul, Nat.add_zero] at hb0 ⊢
          exact hb0
        · have hmod_ne : k.val % 4 ≠ 3 := fun h => hfl (UScalar.eq_of_val_eq (by rw [hand3, h]; rfl))
          have hk1mod : k1.val % 4 = k.val % 4 + 1 := by omega
          simp only [bw_next, hfl, ↓reduceIte, hk1mod] at hb0 ⊢
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
          exact hb0
      have habs_next : ∀ j : Fin 64,
          absRowU64 (bw_next.raw.val[j.val]'(by have := j.isLt; simp [bw_next, hbw_p_len])) =
          ∑ i ∈ Finset.range k1.val,
            if hi : i < 22 then
              (absKQ p.rho) ^ i *
              algebraMap M31Exact QM31Exact (queryBasisVal (2 * (AspisRefine.modelGeometry (q22 ⟨i, hi⟩) ⟨4, by decide⟩) ^ 2 - 1) j.val)
            else 0 := by
        intro j
        simp only [bw_next, hk1_val, Finset.sum_range_succ, dite_eq_left hk22]
        rw [hbw_p_abs j, habs j, heq_q, (hbas1_inv j).2, enode0, ez]
      obtain ⟨q_end, i_end, bw1, hbw1_ok, hbw1_len, hbw1_abs⟩ :=
        ih k1 q1 (Usize.wrapping_add idx 1#usize) bw_next
          (by omega) hbt_next hbw_p_len cq1 (by rw [hk1_val]; exact eq1) hbd_next habs_next
      refine ⟨q_end, i_end, bw1, ?_, hbw1_len, hbw1_abs⟩
      have hbody : ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0.body p g 64#usize
          { start := k, «end» := 22#usize } qpow idx bw =
          ok (.cont ({ start := k1, «end» := 22#usize }, q1, Usize.wrapping_add idx 1#usize, bw_next)) := by
        unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0.body
        rw [hnext, bind_ok]
        simp! only [Aeneas.Std.lift, hsub0, hgz, hs_x1, hd_x1, hsub_x1, hupd0, hbas1_ok, hbw_p_ok, hq1_pa, bind_ok]
        rfl
      unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights_loop0 at hbw1_ok ⊢
      rw [loop.eq_1]; dsimp only; rw [hbody, bind_ok]; dsimp only; exact hbw1_ok
  have hone_c := pa_qm31_one_canon
  have hone_abs := pa_qm31_one_abs
  obtain ⟨q_end, i_end, bw1, hbw1_ok, hbw1_len, hbw1_abs⟩ :=
    houter 22 0#usize ProverAspis.aspis_core.field.QM31.ONE 0#usize bw0 rfl
      (by simp [hbw0_terms]) (by simp [hbw0_raw]) hone_c (by simp [hone_abs])
      (fun j c => by
        have hget : bw0.raw.val[j.val]'(by rw [hbw0_raw, List.length_replicate]; exact j.isLt) = Array.repeat 4#usize 0#u64 := by
          simp only [hbw0_raw, List.getElem_replicate]
        rw [hget]; fin_cases c <;> decide)
      (fun j => by
        have hget : bw0.raw.val[j.val]'(by rw [hbw0_raw, List.length_replicate]; exact j.isLt) = Array.repeat 4#usize 0#u64 := by
          simp only [hbw0_raw, List.getElem_replicate]
        rw [hget, show (0#usize : Usize).val = 0 from rfl, Finset.range_zero, Finset.sum_empty]
        apply qm31Exact_ext <;> simp [absRowU64])
  have hacc_w : ProverAspis.verifier.candidate.one_tx.accumulate_weights p a0 g bw0 =
      ok ({ a0 with power := q_end, next := i_end }, bw1) := by
    unfold ProverAspis.verifier.candidate.one_tx.accumulate_weights ProverAspis.compact.QUERIES
    have hlen : alloc.vec.Vec.len a0.weights = 64#usize := by
      apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, ha0_len]
    rw [hlen, ha0_pow, ha0_next]
    dsimp only
    rw [hbw1_ok, bind_ok]; rfl
  set a1 : ProverAspis.verifier.Accumulator := { a0 with power := q_end, next := i_end }
  -- Finish loop over `j = 0..63`
  have hfin : ∀ (rem : Nat) (k : Usize) (cur : Slice ProverAspis.aspis_core.field.QM31),
      k.val + rem = 64 → ∀ (hclen : cur.val.length = 64),
      (∀ j : Fin 64, j.val < k.val → PVQM31.CanonQM31 (cur.val[j.val]'(by have := j.isLt; omega)) ∧
        absKQ (cur.val[j.val]'(by have := j.isLt; omega)) = absRowU64 (bw1.raw.val[j.val]'(by have := j.isLt; omega))) →
      ∃ s2 : Slice ProverAspis.aspis_core.field.QM31,
        ProverAspis.verifier.BatchedWeights.finish_loop bw1 cur k = ok s2 ∧
        ∃ (hs2_len : s2.val.length = 64),
        (∀ j : Fin 64, PVQM31.CanonQM31 (s2.val[j.val]'(by have := j.isLt; omega)) ∧
          absKQ (s2.val[j.val]'(by have := j.isLt; omega)) = absRowU64 (bw1.raw.val[j.val]'(by have := j.isLt; omega))) := by
    intro rem
    induction rem with
    | zero =>
      intro k cur hsum hclen hinv
      have hk64 : k.val = 64 := by omega
      refine ⟨cur, ?_, hclen, fun j => hinv j (by have := j.isLt; omega)⟩
      unfold ProverAspis.verifier.BatchedWeights.finish_loop
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.BatchedWeights.finish_loop.body; dsimp only
      have hlen : Slice.len cur = 64#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hclen]
      rw [hlen, ite_eq_right (by change ¬ k.val < 64; omega), bind_ok]
    | succ r ih =>
      intro k cur hsum hclen hinv
      have hk64 : k.val < 64 := by omega
      set row_k := bw1.raw.val[k.val]'(by omega)
      obtain ⟨m0, hm0, cm0, em0⟩ := pa_m31_reduce_u64_refines (row_k.val[0]'(by simp))
      obtain ⟨m1, hm1, cm1, em1⟩ := pa_m31_reduce_u64_refines (row_k.val[1]'(by simp))
      obtain ⟨m2, hm2, cm2, em2⟩ := pa_m31_reduce_u64_refines (row_k.val[2]'(by simp))
      obtain ⟨m3, hm3, cm3, em3⟩ := pa_m31_reduce_u64_refines (row_k.val[3]'(by simp))
      let q_k : ProverAspis.aspis_core.field.QM31 := { c0 := { a := m0, b := m1 }, c1 := { a := m2, b := m3 } }
      have hval_ok : ProverAspis.verifier.BatchedWeights.value bw1 k = ok q_k := by
        unfold ProverAspis.verifier.BatchedWeights.value
        have hi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array U64 4#usize)) bw1.raw k = ok row_k :=
          vec_index_usize_ok_q bw1.raw k (by omega)
        have ha0i : Array.index_usize row_k 0#usize = ok (row_k.val[0]'(by simp)) := by
          simpa [arrayAt] using array_index_usize_ok row_k 0#usize (by decide)
        have ha1i : Array.index_usize row_k 1#usize = ok (row_k.val[1]'(by simp)) := by
          simpa [arrayAt] using array_index_usize_ok row_k 1#usize (by decide)
        have ha2i : Array.index_usize row_k 2#usize = ok (row_k.val[2]'(by simp)) := by
          simpa [arrayAt] using array_index_usize_ok row_k 2#usize (by decide)
        have ha3i : Array.index_usize row_k 3#usize = ok (row_k.val[3]'(by simp)) := by
          simpa [arrayAt] using array_index_usize_ok row_k 3#usize (by decide)
        rw [hi, bind_ok, ha0i, bind_ok, ha1i, bind_ok, ha2i, bind_ok, ha3i, bind_ok,
          hm0, bind_ok, hm1, bind_ok, hm2, bind_ok, hm3, bind_ok]
      have hupd : Slice.update cur k q_k = ok (cur.set k q_k) :=
        slice_update_ok_q cur k q_k (by omega)
      set cur1 : Slice ProverAspis.aspis_core.field.QM31 := cur.set k q_k
      have hcur1_val : cur1.val = cur.val.set k.val q_k := Slice.set_val_eq cur k q_k
      have hcur1_len : cur1.val.length = 64 := by rw [hcur1_val, List.length_set, hclen]
      have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add1_val k hk64
      have hinv1 : ∀ j : Fin 64, j.val < (Usize.wrapping_add k 1#usize).val →
          PVQM31.CanonQM31 (cur1.val[j.val]'(by have := j.isLt; omega)) ∧
          absKQ (cur1.val[j.val]'(by have := j.isLt; omega)) = absRowU64 (bw1.raw.val[j.val]'(by have := j.isLt; omega)) := by
        intro j hj
        have hcl : cur1.val[j.val]'(by have := j.isLt; omega) = (cur.val.set k.val q_k)[j.val]'(by have := j.isLt; simp [hclen, j.isLt]) := by
          simp only [hcur1_val]
        rw [hcl]
        by_cases hjk : j.val < k.val
        · rw [List.getElem_set_ne (by omega : k.val ≠ j.val)]
          exact hinv j hjk
        · have hjeq : j.val = k.val := by omega
          have hjfin : j = ⟨k.val, hk64⟩ := Fin.ext hjeq
          subst hjfin
          rw [List.getElem_set_self]
          refine ⟨⟨⟨cm0, cm1⟩, ⟨cm2, cm3⟩⟩, ?_⟩
          rw [absKQ_eq_absQM31_tr]
          apply qm31Exact_ext <;>
            simp [q_k, trQM31, trCM31, AspisRefine.absQM31, AspisRefine.absCM31, AspisRefine.absM31, absRowU64, row_k,
              em0, em1, em2, em3]
      obtain ⟨s2, hs2, hs2_len, hs2_inv⟩ := ih (Usize.wrapping_add k 1#usize) cur1 (by omega) hcur1_len hinv1
      refine ⟨s2, ?_, hs2_len, hs2_inv⟩
      unfold ProverAspis.verifier.BatchedWeights.finish_loop
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.BatchedWeights.finish_loop.body; dsimp only
      have hlen : Slice.len cur = 64#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hclen]
      rw [hlen, ite_eq_left (by change k.val < 64; omega), hval_ok, bind_ok, hupd, bind_ok]
      simp only [Aeneas.Std.lift, bind_ok]
      exact hs2
  obtain ⟨s2, hs2_ok, hs2_len, hs2_inv⟩ := hfin 64 0#usize (alloc.vec.Vec.deref a1.weights) rfl
    (by simp [a1, alloc.vec.Vec.deref, ha0_len]) (fun j hj => by simp at hj)
  refine ⟨a0, bw0, a1, bw1, s2, ha0_ok, hbw0_ok, hacc_w, hs2_ok, hs2_len, ?_, ?_⟩
  · intro i hi; exact (hs2_inv ⟨i, by omega⟩).1
  · intro j
    rw [(hs2_inv j).2, hbw1_abs j]
    have hfq := AspisRefine.final_query_weight_model AspisR1.LiteralOpeningView.eK (boolArr6 j) (absKQ p.rho) q22
    rw [foldAll_boolArr6 j] at hfq
    rw [hfq, map_sum]
    apply Finset.sum_congr rfl; intro i _
    apply congrArg AspisR1.LiteralOpeningView.eK
    apply congrArg ((absKQ p.rho) ^ i.val * ·)
    set x := 2 * (AspisRefine.modelGeometry (q22 i) ⟨4, by decide⟩) ^ 2 - 1
    have hprod_eq : AspisRefine.finalQueryProduct (boolArr6 j) x =
        algebraMap M31Exact QM31Exact (queryBasisVal x j.val) := by
      unfold AspisRefine.finalQueryProduct queryBasisVal
      rw [map_prod, Fin.prod_univ_six]
      simp only [AspisRefine.finalQueryFactors, boolArr6, Array.make,
        List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil, mul_one,
        AspisRefine.final_challenge_values, finalChallengeAt, Array.from_val,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.map_cons, List.map_nil, boolQM31X1_abs,
        AspisRefine.final_doubled_map (algebraMap M31Exact QM31Exact)]
      have hterm : ∀ b : Nat,
          (1 + (if j.val.testBit b then (1 : QM31Exact) else 0) *
            (AspisCircleTensorBinding.doubledFactor (algebraMap M31Exact QM31Exact x) b - 1)) =
          algebraMap M31Exact QM31Exact (if j.val.testBit b then AspisCircleTensorBinding.doubledFactor x b else 1) := by
        intro b
        cases j.val.testBit b <;> simp [AspisRefine.final_doubled_map]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
        show (5 : Fin 6).val = 5 from rfl, hterm]
      ring
    exact hprod_eq.symm

#print axioms pa_accumulate_weights_finish_refines

end CpAlign
end
