import E2EForestCarriedBorrow
import E2ELeafTreeCore
import AspisSemanticFieldBlockCodec
import AspisM31MulRefine
import AspisSemBEmptyRoot
import R1AppendPath
import SpendAppendBinding

/-!
# E2EPoseidonCompressBridge — Symbolic Model (`M31Exact`) ↔ Pool (`AspisX2`) Compression & Path Bridge

Purely algebraic bridge connecting the Pool's concrete `AspisX2` Poseidon2 compression
(`poolCompress` / `aspis_statement.pool_v1.format.pool_v1_tree_parent`), frozen empty-root chain
(`emptyNode poolCompress poolEmptyLeaf`), and incremental append recurrence (`appendPathPrefix`,
`carryLevel`, `bitAt`) to the verifier's `M31Exact` model (`R0P.nodeCompress`,
`AspisR1.AppendNode.frozenEmpty`, `AspisR1.AppendPath.pathPrefix`, `R0P.digestCarry`,
`R0P.digestBitZero`), with ZERO large kernel reductions, ZERO `sorry`, ZERO `native_decide`,
and ZERO new axioms.

Main theorems:
1. `absDigest_injective_of_canonical`: `absDigest` is injective on `CanonicalWords11` digests.
2. `absState_permute_optimized_untraced`: for any canonical 16-word `AspisX2` state,
   `aspis_statement.poseidon2.permute_optimized_untraced` refines `R0P.poseidonPermutation`.
3. `absDigest_poolCompress_eq_nodeCompress`: for any canonical `l r : Digest12`,
   `absDigest (poolCompress l r) = R0P.nodeCompress (absDigest l) (absDigest r)`.
4. `absDigest_emptyNode_eq_frozenEmpty`: for every `level : Fin 21`,
   `absDigest (emptyNode poolCompress poolEmptyLeaf level.val) = AspisR1.AppendNode.frozenEmpty level`.
5. `empty_root_x1_eq_emptyNode`: for every `level : Fin 20`,
   `AspisX1...empty_root ⟨level.val, _⟩ = .ok (emptyNode poolCompress poolEmptyLeaf level.val)`.
6. `carryLevel_eq_digestCarry` and `bitAt_false_iff_digestBitZero`: exact bitwise match.
7. `absDigest_appendPathPrefix_eq_pathPrefix` and `appendPathPrefix_canonical`:
   20-step symbolic induction matching `appendPathPrefix` to `AspisR1.AppendPath.pathPrefix`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PoseidonBridge

open Aeneas Aeneas.Std Aeneas.Std.WP
open AspisRefine AspisRefine.Semantic AspisRefine.Payment.Codecs AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisV8R15.ExactTowerBase

abbrev M31E := M31Exact
abbrev State16 := Array U32 16#usize

abbrev at4 (a : Array U32 4#usize) (i : Fin 4) : U32 := arrayAt a ⟨i.val, i.isLt⟩
abbrev at8 (a : Digest12) (i : Fin 8) : U32 := arrayAt a ⟨i.val, i.isLt⟩
abbrev at14 (a : Array U32 14#usize) (i : Fin 14) : U32 := arrayAt a ⟨i.val, i.isLt⟩
abbrev at15 (a : Array U8 15#usize) (i : Fin 15) : U8 := arrayAt a ⟨i.val, i.isLt⟩
abbrev at16 (a : State16) (i : Fin 16) : U32 := arrayAt a ⟨i.val, i.isLt⟩

/-! ## 1. Canonical M31 & Digest Abstraction / Injectivity -/

theorem canon_of_canonicalWords11 {n : Usize} (a : Array U32 n) (hc : CanonicalWords11 a)
    (i : Fin n.val) : (arrayAt a i).val < 2147483647 := by
  apply hc
  exact List.getElem_mem _

theorem absM31_eq_natCast (x : U32) : absM31 x = (x.val : M31E) := rfl

theorem m31_eq_of_absM31_eq {a b : U32} (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : absM31 a = absM31 b) : a = b := by
  have hval := congrArg ZMod.val h
  simp only [absM31, ZMod.val_natCast] at hval
  have hm1 : a.val % AspisV8R15.ExactTowerBase.P = a.val := Nat.mod_eq_of_lt ha
  have hm2 : b.val % AspisV8R15.ExactTowerBase.P = b.val := Nat.mod_eq_of_lt hb
  rw [hm1, hm2] at hval
  exact UScalar.eq_of_val_eq hval

theorem absDigest_injective_of_canonical (a b : Digest12)
    (ha : CanonicalWords11 a) (hb : CanonicalWords11 b)
    (heq : absDigest a = absDigest b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, b.property]
  · intro i hi1 hi2
    have hi8 : i < (8#usize).val := by simpa [a.property] using hi1
    have hfi := congrFun heq ⟨i, hi8⟩
    have hca : (arrayAt a ⟨i, hi8⟩).val < 2147483647 := canon_of_canonicalWords11 a ha ⟨i, hi8⟩
    have hcb : (arrayAt b ⟨i, hi8⟩).val < 2147483647 := canon_of_canonicalWords11 b hb ⟨i, hi8⟩
    exact m31_eq_of_absM31_eq hca hcb hfi

theorem absDigest_zeroDigest : absDigest zeroDigest = fun _ => (0 : M31E) := by
  funext i
  have hElem : arrayAt zeroDigest ⟨i.val, i.isLt⟩ = 0#u32 := by
    change zeroDigest.val[i.val]'(by rw [zeroDigest.property]; exact i.isLt) = 0#u32
    have hval : zeroDigest.val = List.replicate 8 0#u32 := by
      simp [zeroDigest, Array.repeat, AspisX2.aspis_core.field.M31.ZERO]
    simp only [hval, List.getElem_replicate]
  change absM31 (arrayAt zeroDigest ⟨i.val, i.isLt⟩) = 0
  rw [hElem]
  rfl

theorem zeroDigest_canonical : CanonicalWords11 zeroDigest := by
  intro x hx
  have hx0 : x = 0#u32 := by simpa [zeroDigest, Array.repeat, AspisX2.aspis_core.field.M31.ZERO] using hx
  subst hx0
  decide

theorem frontierAt_eq_arrayAt (f : Frontier12) (level : Fin 20) :
    frontierAt f level = arrayAt f ⟨level.val, level.isLt⟩ := rfl

theorem absFrontier_apply (f : Frontier12) (level : Fin 20) :
    absFrontier f level = absDigest (frontierAt f level) := rfl

/-! ## 2. Exact Field Homomorphism of `AspisX2` M31 Arithmetic into `M31Exact` -/

theorem absM31_reduce_u64 (x : U64) :
    ∃ out : U32, AspisX2.aspis_core.field.reduce_u64 x = .ok out ∧
      out.val < 2147483647 ∧ absM31 out = (x.val : M31E) := by
  obtain ⟨z, he, hz, habs⟩ := AspisRefine.reduce_u64_refines x
  have same : AspisX2.aspis_core.field.reduce_u64 x = AspisX1.aspis_core.field.reduce_u64 x := by
    unfold AspisX2.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    rw [show AspisX2.aspis_core.field.P = AspisX1.aspis_core.field.P from by
      unfold AspisX2.aspis_core.field.P AspisX1.aspis_core.field.P; rfl]
  exact ⟨z, same.trans he, hz, habs⟩

theorem absM31_reduce_u62 (x : U64) :
    ∃ out : U32, AspisX2.aspis_core.field.M31.reduce_u62 x = .ok out ∧
      out.val < 2147483647 ∧ absM31 out = (x.val : M31E) := by
  obtain ⟨out, hok, hc, habs⟩ := absM31_reduce_u64 x
  exact ⟨out, by simp [AspisX2.aspis_core.field.M31.reduce_u62, hok], hc, habs⟩

theorem absM31_add (a b : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647) :
    ∃ out : U32, AspisX2.aspis_core.field.M31.add a b = .ok out ∧
      out.val < 2147483647 ∧ absM31 out = absM31 a + absM31 b := by
  obtain ⟨z, he, hz, habs⟩ := AspisRefine.m31_add_refines a b ha hb
  have same : AspisX2.aspis_core.field.M31.add a b = AspisX1.aspis_core.field.M31.add a b := by
    unfold AspisX2.aspis_core.field.M31.add AspisX1.aspis_core.field.M31.add
    rw [show AspisX2.aspis_core.field.P = AspisX1.aspis_core.field.P from by
      unfold AspisX2.aspis_core.field.P AspisX1.aspis_core.field.P; rfl]
  exact ⟨z, same.trans he, hz, habs⟩

theorem absM31_mul (a b : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647) :
    ∃ out : U32, AspisX2.aspis_core.field.M31.mul a b = .ok out ∧
      out.val < 2147483647 ∧ absM31 out = absM31 a * absM31 b := by
  obtain ⟨z, he, hz, habs⟩ := AspisRefine.m31_mul_refines a b ha hb
  have same : AspisX2.aspis_core.field.M31.mul a b = AspisX1.aspis_core.field.M31.mul a b := by
    unfold AspisX2.aspis_core.field.M31.mul AspisX1.aspis_core.field.M31.mul
    have red : AspisX2.aspis_core.field.reduce_u64 = AspisX1.aspis_core.field.reduce_u64 := by
      funext y
      unfold AspisX2.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
      rw [show AspisX2.aspis_core.field.P = AspisX1.aspis_core.field.P from by
        unfold AspisX2.aspis_core.field.P AspisX1.aspis_core.field.P; rfl]
    rw [red]
  exact ⟨z, same.trans he, hz, habs⟩

theorem absM31_pow5 (a : U32) (ha : a.val < 2147483647) :
    ∃ out : U32, AspisX2.aspis_statement.poseidon2.pow5 a = .ok out ∧
      out.val < 2147483647 ∧ absM31 out = R0P.poseidonPow5 (absM31 a) := by
  obtain ⟨sq, hsq, hcsq, hasq⟩ := absM31_mul a a ha ha
  obtain ⟨q, hq, hcq, haq⟩ := absM31_mul sq sq hcsq hcsq
  obtain ⟨out, hout, hcout, haout⟩ := absM31_mul q a hcq ha
  refine ⟨out, ?_, hcout, ?_⟩
  · unfold AspisX2.aspis_statement.poseidon2.pow5
    rw [hsq, bind_ok, hq, bind_ok, hout]
  · rw [haout, haq, hasq]; rfl

/-! ## 3. Exact Homomorphism of Poseidon2 Linear Layers & Full Permutation -/

def absState16 (s : State16) : Fin 16 → M31E :=
  fun i => absM31 (at16 s i)

private theorem u64_cast_u32_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem u64_wrapping_add_eq (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    (U64.wrapping_add a b).val = a.val + b.val := by
  rw [U64.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using h)

private theorem u64_wrapping_mul_eq (a b : U64) (h : a.val * b.val < 2 ^ 64) :
    (U64.wrapping_mul a b).val = a.val * b.val := by
  rw [U64.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using h)

private theorem u64_wrapping_sub_eq (a b : U64) (h : b.val ≤ a.val) :
    (U64.wrapping_sub a b).val = a.val - b.val := by
  rw [U64.wrapping_sub_val_eq]
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hsize : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
  rw [hsize]
  omega

private theorem u64_wrapping_shl_eq (a : U64) (s : U32) (hs : s.val ≤ 16) (ha : a.val < 2147483647) :
    (U64.wrapping_shl a s).val = a.val * (1 <<< s.val) := by
  have hpow : 2 ^ s.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hs
  have hmul : a.val * 2 ^ s.val < 2 ^ 64 := by
    calc a.val * 2 ^ s.val ≤ 2147483647 * 2 ^ 16 := Nat.mul_le_mul (le_of_lt ha) hpow
      _ < 2 ^ 64 := by decide
  change (a.bv <<< (s.val % 64)).toNat = a.val * (1 <<< s.val)
  rw [BitVec.toNat_shiftLeft, show s.val % 64 = s.val from Nat.mod_eq_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  have hbv : a.bv.toNat = a.val := rfl
  rw [hbv]
  exact Nat.mod_eq_of_lt hmul

private theorem u64_add4_val (x0 x1 x2 x3 : U64)
    (h : x0.val + x1.val + x2.val + x3.val < 2 ^ 64) :
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add x0 x1) x2) x3).val =
      x0.val + x1.val + x2.val + x3.val := by
  have h1 : (U64.wrapping_add x0 x1).val = x0.val + x1.val := u64_wrapping_add_eq x0 x1 (by omega)
  have h2 : (U64.wrapping_add (U64.wrapping_add x0 x1) x2).val = x0.val + x1.val + x2.val := by
    rw [u64_wrapping_add_eq _ _ (by omega), h1]
  rw [u64_wrapping_add_eq _ _ (by omega), h2]

theorem absMat4_lazy_values (v0 v1 v2 v3 : U32)
    (h0 : v0.val < 2147483647) (h1 : v1.val < 2147483647)
    (h2 : v2.val < 2147483647) (h3 : v3.val < 2147483647) :
    ∃ out : Array U32 4#usize,
      AspisX2.aspis_statement.poseidon2.mat4_lazy_values v0 v1 v2 v3 = .ok out ∧
      CanonicalWords11 out ∧
      ∀ i : Fin 4, absM31 (at4 out i) = R0P.poseidonMat4 ![absM31 v0, absM31 v1, absM31 v2, absM31 v3] i := by
  unfold AspisX2.aspis_statement.poseidon2.mat4_lazy_values
  simp only [Aeneas.Std.lift, bind_ok]
  set a := UScalar.cast .U64 v0
  set b := UScalar.cast .U64 v1
  set c := UScalar.cast .U64 v2
  set d := UScalar.cast .U64 v3
  have ha : a.val = v0.val := u64_cast_u32_val v0
  have hb : b.val = v1.val := u64_cast_u32_val v1
  have hc : c.val = v2.val := u64_cast_u32_val v2
  have hd : d.val = v3.val := u64_cast_u32_val v3
  obtain ⟨m0, hm0, hcm0, ham0⟩ := absM31_reduce_u62
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul 2#u64 a) (U64.wrapping_mul 3#u64 b)) c) d)
  obtain ⟨m1, hm1, hcm1, ham1⟩ := absM31_reduce_u62
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add a (U64.wrapping_mul 2#u64 b)) (U64.wrapping_mul 3#u64 c)) d)
  obtain ⟨m2, hm2, hcm2, ham2⟩ := absM31_reduce_u62
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add a b) (U64.wrapping_mul 2#u64 c)) (U64.wrapping_mul 3#u64 d))
  obtain ⟨m3, hm3, hcm3, ham3⟩ := absM31_reduce_u62
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul 3#u64 a) b) c) (U64.wrapping_mul 2#u64 d))
  rw [hm0, bind_ok, hm1, bind_ok, hm2, bind_ok, hm3, bind_ok]
  refine ⟨Array.make 4#usize [m0, m1, m2, m3], rfl, ?_, ?_⟩
  · intro x hx
    simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · intro i
    have hm2a : (U64.wrapping_mul 2#u64 a).val = 2 * v0.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [ha]; change 2 * v0.val < 2 ^ 64; omega), ha]; rfl
    have hm3a : (U64.wrapping_mul 3#u64 a).val = 3 * v0.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [ha]; change 3 * v0.val < 2 ^ 64; omega), ha]; rfl
    have hm2b : (U64.wrapping_mul 2#u64 b).val = 2 * v1.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [hb]; change 2 * v1.val < 2 ^ 64; omega), hb]; rfl
    have hm3b : (U64.wrapping_mul 3#u64 b).val = 3 * v1.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [hb]; change 3 * v1.val < 2 ^ 64; omega), hb]; rfl
    have hm2c : (U64.wrapping_mul 2#u64 c).val = 2 * v2.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [hc]; change 2 * v2.val < 2 ^ 64; omega), hc]; rfl
    have hm3c : (U64.wrapping_mul 3#u64 c).val = 3 * v2.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [hc]; change 3 * v2.val < 2 ^ 64; omega), hc]; rfl
    have hm2d : (U64.wrapping_mul 2#u64 d).val = 2 * v3.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [hd]; change 2 * v3.val < 2 ^ 64; omega), hd]; rfl
    have hm3d : (U64.wrapping_mul 3#u64 d).val = 3 * v3.val := by
      rw [u64_wrapping_mul_eq _ _ (by rw [hd]; change 3 * v3.val < 2 ^ 64; omega), hd]; rfl
    have hv0 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul 2#u64 a)
        (U64.wrapping_mul 3#u64 b)) c) d).val = 2 * v0.val + 3 * v1.val + v2.val + v3.val := by
      rw [u64_add4_val _ _ _ _ (by omega), hm2a, hm3b, hc, hd]
    have hv1 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add a (U64.wrapping_mul 2#u64 b))
        (U64.wrapping_mul 3#u64 c)) d).val = v0.val + 2 * v1.val + 3 * v2.val + v3.val := by
      rw [u64_add4_val _ _ _ _ (by omega), ha, hm2b, hm3c, hd]
    have hv2 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add a b) (U64.wrapping_mul 2#u64 c))
        (U64.wrapping_mul 3#u64 d)).val = v0.val + v1.val + 2 * v2.val + 3 * v3.val := by
      rw [u64_add4_val _ _ _ _ (by omega), ha, hb, hm2c, hm3d]
    have hv3 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul 3#u64 a) b) c)
        (U64.wrapping_mul 2#u64 d)).val = 3 * v0.val + v1.val + v2.val + 2 * v3.val := by
      rw [u64_add4_val _ _ _ _ (by omega), hm3a, hb, hc, hm2d]
    fin_cases i
    · change absM31 m0 = _
      rw [ham0, hv0]; unfold R0P.poseidonMat4; simp [absM31]; ring
    · change absM31 m1 = _
      rw [ham1, hv1]; unfold R0P.poseidonMat4; simp [absM31]; ring
    · change absM31 m2 = _
      rw [ham2, hv2]; unfold R0P.poseidonMat4; simp [absM31]; ring
    · change absM31 m3 = _
      rw [ham3, hv3]; unfold R0P.poseidonMat4; simp [absM31]; ring

private theorem array_update_ok_getElem {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = .ok a' ∧
      ∀ j : Fin n.val, arrayAt a' j = if j.val = i.val then v else arrayAt a j := by
  obtain ⟨a', h, hsp⟩ := spec_result (Array.update_spec a i v (by simpa using hi))
  refine ⟨a', h, fun j => ?_⟩
  simp only [arrayAt, hsp, Array.set_val_eq]
  by_cases hje : j.val = i.val
  · simp [hje]
  · rw [if_neg hje]
    exact List.getElem_set_ne (Ne.symm hje) _

private theorem lift_bind {α β : Type} (a : α) (f : α → Result β) :
    (do let x ← Aeneas.Std.lift a; f x) = f a := by
  simp only [Aeneas.Std.lift, bind_ok]

private theorem at4_mk0 (a : Array U32 4#usize) (h : 0 < (4#usize).val) : at4 a ⟨0, h⟩ = at4 a 0 := rfl
private theorem at4_mk1 (a : Array U32 4#usize) (h : 1 < (4#usize).val) : at4 a ⟨1, h⟩ = at4 a 1 := rfl
private theorem at4_mk2 (a : Array U32 4#usize) (h : 2 < (4#usize).val) : at4 a ⟨2, h⟩ = at4 a 2 := rfl
private theorem at4_mk3 (a : Array U32 4#usize) (h : 3 < (4#usize).val) : at4 a ⟨3, h⟩ = at4 a 3 := rfl

private theorem prod_match_eta {α β γ : Type} (x : α × β) (f : α → β → γ) :
    (match x with | (a, b) => f a b) = f x.1 x.2 := by
  cases x; rfl

theorem absState_external_linear_lazy (state : State16) (hc : CanonicalWords11 state) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.external_linear_lazy state = .ok out ∧
      CanonicalWords11 out ∧
      absState16 out = R0P.poseidonExternalLinear (absState16 state) := by
  have hci : ∀ j : Fin 16, (at16 state j).val < 2147483647 := fun j =>
    canon_of_canonicalWords11 state hc ⟨j.val, j.isLt⟩
  obtain ⟨r0, hr0, hcr0, har0⟩ := absMat4_lazy_values _ _ _ _ (hci 0) (hci 1) (hci 2) (hci 3)
  obtain ⟨r1, hr1, hcr1, har1⟩ := absMat4_lazy_values _ _ _ _ (hci 4) (hci 5) (hci 6) (hci 7)
  obtain ⟨r2, hr2, hcr2, har2⟩ := absMat4_lazy_values _ _ _ _ (hci 8) (hci 9) (hci 10) (hci 11)
  obtain ⟨r3, hr3, hcr3, har3⟩ := absMat4_lazy_values _ _ _ _ (hci 12) (hci 13) (hci 14) (hci 15)
  have hcr0i : ∀ j : Fin 4, (at4 r0 j).val < 2147483647 := fun j => canon_of_canonicalWords11 r0 hcr0 ⟨j.val, j.isLt⟩
  have hcr1i : ∀ j : Fin 4, (at4 r1 j).val < 2147483647 := fun j => canon_of_canonicalWords11 r1 hcr1 ⟨j.val, j.isLt⟩
  have hcr2i : ∀ j : Fin 4, (at4 r2 j).val < 2147483647 := fun j => canon_of_canonicalWords11 r2 hcr2 ⟨j.val, j.isLt⟩
  have hcr3i : ∀ j : Fin 4, (at4 r3 j).val < 2147483647 := fun j => canon_of_canonicalWords11 r3 hcr3 ⟨j.val, j.isLt⟩
  set s0 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (UScalar.cast .U64 (at4 r0 0)) (UScalar.cast .U64 (at4 r1 0)))
    (UScalar.cast .U64 (at4 r2 0))) (UScalar.cast .U64 (at4 r3 0))
  set s1 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (UScalar.cast .U64 (at4 r0 1)) (UScalar.cast .U64 (at4 r1 1)))
    (UScalar.cast .U64 (at4 r2 1))) (UScalar.cast .U64 (at4 r3 1))
  set s2 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (UScalar.cast .U64 (at4 r0 2)) (UScalar.cast .U64 (at4 r1 2)))
    (UScalar.cast .U64 (at4 r2 2))) (UScalar.cast .U64 (at4 r3 2))
  set s3 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (UScalar.cast .U64 (at4 r0 3)) (UScalar.cast .U64 (at4 r1 3)))
    (UScalar.cast .U64 (at4 r2 3))) (UScalar.cast .U64 (at4 r3 3))
  have hs0v : s0.val = (at4 r0 0).val + (at4 r1 0).val + (at4 r2 0).val + (at4 r3 0).val := by
    have := hcr0i 0; have := hcr1i 0; have := hcr2i 0; have := hcr3i 0
    rw [u64_add4_val _ _ _ _ (by simp only [u64_cast_u32_val]; omega)]
    simp only [u64_cast_u32_val]
  have hs1v : s1.val = (at4 r0 1).val + (at4 r1 1).val + (at4 r2 1).val + (at4 r3 1).val := by
    have := hcr0i 1; have := hcr1i 1; have := hcr2i 1; have := hcr3i 1
    rw [u64_add4_val _ _ _ _ (by simp only [u64_cast_u32_val]; omega)]
    simp only [u64_cast_u32_val]
  have hs2v : s2.val = (at4 r0 2).val + (at4 r1 2).val + (at4 r2 2).val + (at4 r3 2).val := by
    have := hcr0i 2; have := hcr1i 2; have := hcr2i 2; have := hcr3i 2
    rw [u64_add4_val _ _ _ _ (by simp only [u64_cast_u32_val]; omega)]
    simp only [u64_cast_u32_val]
  have hs3v : s3.val = (at4 r0 3).val + (at4 r1 3).val + (at4 r2 3).val + (at4 r3 3).val := by
    have := hcr0i 3; have := hcr1i 3; have := hcr2i 3; have := hcr3i 3
    rw [u64_add4_val _ _ _ _ (by simp only [u64_cast_u32_val]; omega)]
    simp only [u64_cast_u32_val]
  obtain ⟨w0, hw0, hcw0, haw0⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r0 0)) s0)
  obtain ⟨w1, hw1, hcw1, haw1⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r0 1)) s1)
  obtain ⟨w2, hw2, hcw2, haw2⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r0 2)) s2)
  obtain ⟨w3, hw3, hcw3, haw3⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r0 3)) s3)
  obtain ⟨w4, hw4, hcw4, haw4⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r1 0)) s0)
  obtain ⟨w5, hw5, hcw5, haw5⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r1 1)) s1)
  obtain ⟨w6, hw6, hcw6, haw6⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r1 2)) s2)
  obtain ⟨w7, hw7, hcw7, haw7⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r1 3)) s3)
  obtain ⟨w8, hw8, hcw8, haw8⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r2 0)) s0)
  obtain ⟨w9, hw9, hcw9, haw9⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r2 1)) s1)
  obtain ⟨w10, hw10, hcw10, haw10⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r2 2)) s2)
  obtain ⟨w11, hw11, hcw11, haw11⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r2 3)) s3)
  obtain ⟨w12, hw12, hcw12, haw12⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r3 0)) s0)
  obtain ⟨w13, hw13, hcw13, haw13⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r3 1)) s1)
  obtain ⟨w14, hw14, hcw14, haw14⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r3 2)) s2)
  obtain ⟨w15, hw15, hcw15, haw15⟩ := absM31_reduce_u62 (U64.wrapping_add (UScalar.cast .U64 (at4 r3 3)) s3)
  obtain ⟨st1, hst1, hg1⟩ := array_update_ok_getElem state 0#usize w0 (by decide)
  obtain ⟨st2, hst2, hg2⟩ := array_update_ok_getElem st1 1#usize w1 (by decide)
  obtain ⟨st3, hst3, hg3⟩ := array_update_ok_getElem st2 2#usize w2 (by decide)
  obtain ⟨st4, hst4, hg4⟩ := array_update_ok_getElem st3 3#usize w3 (by decide)
  obtain ⟨st5, hst5, hg5⟩ := array_update_ok_getElem st4 4#usize w4 (by decide)
  obtain ⟨st6, hst6, hg6⟩ := array_update_ok_getElem st5 5#usize w5 (by decide)
  obtain ⟨st7, hst7, hg7⟩ := array_update_ok_getElem st6 6#usize w6 (by decide)
  obtain ⟨st8, hst8, hg8⟩ := array_update_ok_getElem st7 7#usize w7 (by decide)
  obtain ⟨st9, hst9, hg9⟩ := array_update_ok_getElem st8 8#usize w8 (by decide)
  obtain ⟨st10, hst10, hg10⟩ := array_update_ok_getElem st9 9#usize w9 (by decide)
  obtain ⟨st11, hst11, hg11⟩ := array_update_ok_getElem st10 10#usize w10 (by decide)
  obtain ⟨st12, hst12, hg12⟩ := array_update_ok_getElem st11 11#usize w11 (by decide)
  obtain ⟨st13, hst13, hg13⟩ := array_update_ok_getElem st12 12#usize w12 (by decide)
  obtain ⟨st14, hst14, hg14⟩ := array_update_ok_getElem st13 13#usize w13 (by decide)
  obtain ⟨st15, hst15, hg15⟩ := array_update_ok_getElem st14 14#usize w14 (by decide)
  obtain ⟨st16, hst16, hg16⟩ := array_update_ok_getElem st15 15#usize w15 (by decide)
  have hRun : AspisX2.aspis_statement.poseidon2.external_linear_lazy state = .ok st16 := by
    have ia : ∀ (k : Usize) (j : Fin 16), k.val = j.val → Array.index_usize state k = .ok (at16 state j) :=
      fun k j h => by
        rw [array_index_at state k (h ▸ j.isLt)]; congr 1; unfold at16 arrayAt; simp [h]
    have ir0 : ∀ (k : Usize) (j : Fin 4), k.val = j.val → Array.index_usize r0 k = .ok (at4 r0 j) :=
      fun k j h => by
        rw [array_index_at r0 k (h ▸ j.isLt)]; congr 1; unfold at4 arrayAt; simp [h]
    have ir1 : ∀ (k : Usize) (j : Fin 4), k.val = j.val → Array.index_usize r1 k = .ok (at4 r1 j) :=
      fun k j h => by
        rw [array_index_at r1 k (h ▸ j.isLt)]; congr 1; unfold at4 arrayAt; simp [h]
    have ir2 : ∀ (k : Usize) (j : Fin 4), k.val = j.val → Array.index_usize r2 k = .ok (at4 r2 j) :=
      fun k j h => by
        rw [array_index_at r2 k (h ▸ j.isLt)]; congr 1; unfold at4 arrayAt; simp [h]
    have ir3 : ∀ (k : Usize) (j : Fin 4), k.val = j.val → Array.index_usize r3 k = .ok (at4 r3 j) :=
      fun k j h => by
        rw [array_index_at r3 k (h ▸ j.isLt)]; congr 1; unfold at4 arrayAt; simp [h]
    unfold AspisX2.aspis_statement.poseidon2.external_linear_lazy
    rw [ia 0#usize 0 rfl, bind_ok, ia 1#usize 1 rfl, bind_ok,
        ia 2#usize 2 rfl, bind_ok, ia 3#usize 3 rfl, bind_ok, hr0, bind_ok,
        ia 4#usize 4 rfl, bind_ok, ia 5#usize 5 rfl, bind_ok,
        ia 6#usize 6 rfl, bind_ok, ia 7#usize 7 rfl, bind_ok, hr1, bind_ok,
        ia 8#usize 8 rfl, bind_ok, ia 9#usize 9 rfl, bind_ok,
        ia 10#usize 10 rfl, bind_ok, ia 11#usize 11 rfl, bind_ok, hr2, bind_ok,
        ia 12#usize 12 rfl, bind_ok, ia 13#usize 13 rfl, bind_ok,
        ia 14#usize 14 rfl, bind_ok, ia 15#usize 15 rfl, bind_ok, hr3, bind_ok]
    rw [ir0 0#usize 0 rfl, bind_ok, lift_bind, ir1 0#usize 0 rfl, bind_ok, lift_bind, lift_bind,
        ir2 0#usize 0 rfl, bind_ok, lift_bind, lift_bind, ir3 0#usize 0 rfl, bind_ok, lift_bind, lift_bind,
        ir0 1#usize 1 rfl, bind_ok, lift_bind, ir1 1#usize 1 rfl, bind_ok, lift_bind, lift_bind,
        ir2 1#usize 1 rfl, bind_ok, lift_bind, lift_bind, ir3 1#usize 1 rfl, bind_ok, lift_bind, lift_bind,
        ir0 2#usize 2 rfl, bind_ok, lift_bind, ir1 2#usize 2 rfl, bind_ok, lift_bind, lift_bind,
        ir2 2#usize 2 rfl, bind_ok, lift_bind, lift_bind, ir3 2#usize 2 rfl, bind_ok, lift_bind, lift_bind,
        ir0 3#usize 3 rfl, bind_ok, lift_bind, ir1 3#usize 3 rfl, bind_ok, lift_bind, lift_bind,
        ir2 3#usize 3 rfl, bind_ok, lift_bind, lift_bind, ir3 3#usize 3 rfl, bind_ok, lift_bind, lift_bind]
    rw [lift_bind, lift_bind, hw0, bind_ok, hst1, bind_ok,
        lift_bind, lift_bind, hw1, bind_ok, hst2, bind_ok,
        lift_bind, lift_bind, hw2, bind_ok, hst3, bind_ok,
        lift_bind, lift_bind, hw3, bind_ok, hst4, bind_ok,
        lift_bind, lift_bind, hw4, bind_ok, hst5, bind_ok,
        lift_bind, lift_bind, hw5, bind_ok, hst6, bind_ok,
        lift_bind, lift_bind, hw6, bind_ok, hst7, bind_ok,
        lift_bind, lift_bind, hw7, bind_ok, hst8, bind_ok,
        lift_bind, lift_bind, hw8, bind_ok, hst9, bind_ok,
        lift_bind, lift_bind, hw9, bind_ok, hst10, bind_ok,
        lift_bind, lift_bind, hw10, bind_ok, hst11, bind_ok,
        lift_bind, lift_bind, hw11, bind_ok, hst12, bind_ok,
        lift_bind, lift_bind, hw12, bind_ok, hst13, bind_ok,
        lift_bind, lift_bind, hw13, bind_ok, hst14, bind_ok,
        lift_bind, lift_bind, hw14, bind_ok, hst15, bind_ok,
        lift_bind, lift_bind, hw15, bind_ok, hst16]
  have hCanon : CanonicalWords11 st16 := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hi16 : idx < 16 := by simpa [st16.property] using hidx
    change (at16 st16 ⟨idx, hi16⟩).val < 2147483647
    interval_cases idx <;>
      simp [at16, hg16, hg15, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1] <;>
      assumption
  refine ⟨st16, hRun, hCanon, ?_⟩
  have hLocal : ∀ (g col : Fin 4),
      R0P.poseidonMat4 (fun lane : Fin 4 => absState16 state ⟨4 * g.val + lane.val, by omega⟩) col =
        match g with
        | 0 => absM31 (at4 r0 col)
        | 1 => absM31 (at4 r1 col)
        | 2 => absM31 (at4 r2 col)
        | 3 => absM31 (at4 r3 col) := by
    intro g col
    fin_cases g <;> dsimp only
    · rw [har0 col]; congr 1; funext l; fin_cases l <;> rfl
    · rw [har1 col]; congr 1; funext l; fin_cases l <;> rfl
    · rw [har2 col]; congr 1; funext l; fin_cases l <;> rfl
    · rw [har3 col]; congr 1; funext l; fin_cases l <;> rfl
  have hs0c : (s0.val : M31E) = absM31 (at4 r0 0) + absM31 (at4 r1 0) + absM31 (at4 r2 0) + absM31 (at4 r3 0) := by
    rw [hs0v]; push_cast; rfl
  have hs1c : (s1.val : M31E) = absM31 (at4 r0 1) + absM31 (at4 r1 1) + absM31 (at4 r2 1) + absM31 (at4 r3 1) := by
    rw [hs1v]; push_cast; rfl
  have hs2c : (s2.val : M31E) = absM31 (at4 r0 2) + absM31 (at4 r1 2) + absM31 (at4 r2 2) + absM31 (at4 r3 2) := by
    rw [hs2v]; push_cast; rfl
  have hs3c : (s3.val : M31E) = absM31 (at4 r0 3) + absM31 (at4 r1 3) + absM31 (at4 r2 3) + absM31 (at4 r3 3) := by
    rw [hs3v]; push_cast; rfl
  have h0b := hcr0i 0; have h0b1 := hcr0i 1; have h0b2 := hcr0i 2; have h0b3 := hcr0i 3
  have h1b := hcr1i 0; have h1b1 := hcr1i 1; have h1b2 := hcr1i 2; have h1b3 := hcr1i 3
  have h2b := hcr2i 0; have h2b1 := hcr2i 1; have h2b2 := hcr2i 2; have h2b3 := hcr2i 3
  have h3b := hcr3i 0; have h3b1 := hcr3i 1; have h3b2 := hcr3i 2; have h3b3 := hcr3i 3
  have hL0 : ∀ col : Fin 4, R0P.poseidonMat4 (fun lane : Fin 4 => ((arrayAt state ⟨lane.val, by show _ < 16; omega⟩).val : M31E)) col = absM31 (at4 r0 col) :=
    fun col => hLocal 0 col
  have hL0' : ∀ col : Fin 4, R0P.poseidonMat4 (fun lane : Fin 4 => ((arrayAt state ⟨0 + lane.val, by show _ < 16; omega⟩).val : M31E)) col = absM31 (at4 r0 col) :=
    fun col => hLocal 0 col
  have hL1 : ∀ col : Fin 4, R0P.poseidonMat4 (fun lane : Fin 4 => ((arrayAt state ⟨4 + lane.val, by show _ < 16; omega⟩).val : M31E)) col = absM31 (at4 r1 col) :=
    fun col => hLocal 1 col
  have hL2 : ∀ col : Fin 4, R0P.poseidonMat4 (fun lane : Fin 4 => ((arrayAt state ⟨8 + lane.val, by show _ < 16; omega⟩).val : M31E)) col = absM31 (at4 r2 col) :=
    fun col => hLocal 2 col
  have hL3 : ∀ col : Fin 4, R0P.poseidonMat4 (fun lane : Fin 4 => ((arrayAt state ⟨12 + lane.val, by show _ < 16; omega⟩).val : M31E)) col = absM31 (at4 r3 col) :=
    fun col => hLocal 3 col
  funext idx
  unfold R0P.poseidonExternalLinear
  dsimp only
  fin_cases idx <;>
    (try simp only [Fin.isValue, Nat.reduceDiv, Nat.reduceMod, hLocal]) <;>
    simp only [absState16, at16, hg16, hg15, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1,
      UScalar.ofNatCore_val_eq, Fin.val_mk, Nat.reduceDiv, Nat.reduceMod] <;>
    (norm_num only) <;>
    (try simp only [hL0, hL0', hL1, hL2, hL3, at4_mk0, at4_mk1, at4_mk2, at4_mk3]) <;>
    (simp only [ite_true, ite_false]) <;>
    first
    | (rw [haw0, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs0c]; simp only [absM31]; ring)
    | (rw [haw1, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs1c]; simp only [absM31]; ring)
    | (rw [haw2, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs2c]; simp only [absM31]; ring)
    | (rw [haw3, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs3c]; simp only [absM31]; ring)
    | (rw [haw4, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs0c]; simp only [absM31]; ring)
    | (rw [haw5, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs1c]; simp only [absM31]; ring)
    | (rw [haw6, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs2c]; simp only [absM31]; ring)
    | (rw [haw7, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs3c]; simp only [absM31]; ring)
    | (rw [haw8, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs0c]; simp only [absM31]; ring)
    | (rw [haw9, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs1c]; simp only [absM31]; ring)
    | (rw [haw10, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs2c]; simp only [absM31]; ring)
    | (rw [haw11, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs3c]; simp only [absM31]; ring)
    | (rw [haw12, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs0c]; simp only [absM31]; ring)
    | (rw [haw13, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs1c]; simp only [absM31]; ring)
    | (rw [haw14, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs2c]; simp only [absM31]; ring)
    | (rw [haw15, u64_wrapping_add_eq _ _ (by simp only [u64_cast_u32_val]; omega), u64_cast_u32_val, Nat.cast_add, hs3c]; simp only [absM31]; ring)
  all_goals (try erw [hL0])
  all_goals (try erw [hL0'])
  all_goals (try erw [hL1])
  all_goals (try erw [hL2])
  all_goals (try erw [hL3])
  all_goals (try simp only [at4_mk0, at4_mk1, at4_mk2, at4_mk3])
  all_goals (first | rfl | (simp only [absM31]; ring))

private theorem array_index_fin {α : Type} {n : Usize} (a : Array α n)
    (k : Usize) (j : Fin n.val) (hj : k.val = j.val) :
    Array.index_usize a k = .ok (arrayAt a j) := by
  have hk : k.val < n.val := hj ▸ j.isLt
  rw [array_index_at a k hk]
  congr 1; unfold arrayAt; simp [hj]

private theorem array_index_16 (a : State16) (k : Usize) (j : Fin 16) (hj : k.val = j.val) :
    Array.index_usize a k = .ok (at16 a j) :=
  array_index_fin a k j hj

private theorem internal_shifts_match (j : Fin 15) :
    (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS j).val = R0P.poseidonInternalShifts j := by
  unfold AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS R0P.poseidonInternalShifts
  fin_cases j <;> rfl

theorem absState_internal_linear_lazy (state : State16) (hc : CanonicalWords11 state) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.internal_linear_lazy state = .ok out ∧
      CanonicalWords11 out ∧
      absState16 out = R0P.poseidonInternalLinear (absState16 state) := by
  have hci : ∀ j : Fin 16, (at16 state j).val < 2147483647 := fun j =>
    canon_of_canonicalWords11 state hc ⟨j.val, j.isLt⟩
  have h0 := hci 0; have h1 := hci 1; have h2 := hci 2; have h3 := hci 3
  have h4 := hci 4; have h5 := hci 5; have h6 := hci 6; have h7 := hci 7
  have h8 := hci 8; have h9 := hci 9; have h10 := hci 10; have h11 := hci 11
  have h12 := hci 12; have h13 := hci 13; have h14 := hci 14; have h15 := hci 15
  set c0 := UScalar.cast .U64 (at16 state 0)
  set c1 := UScalar.cast .U64 (at16 state 1)
  set c2 := UScalar.cast .U64 (at16 state 2)
  set c3 := UScalar.cast .U64 (at16 state 3)
  set c4 := UScalar.cast .U64 (at16 state 4)
  set c5 := UScalar.cast .U64 (at16 state 5)
  set c6 := UScalar.cast .U64 (at16 state 6)
  set c7 := UScalar.cast .U64 (at16 state 7)
  set c8 := UScalar.cast .U64 (at16 state 8)
  set c9 := UScalar.cast .U64 (at16 state 9)
  set c10 := UScalar.cast .U64 (at16 state 10)
  set c11 := UScalar.cast .U64 (at16 state 11)
  set c12 := UScalar.cast .U64 (at16 state 12)
  set c13 := UScalar.cast .U64 (at16 state 13)
  set c14 := UScalar.cast .U64 (at16 state 14)
  set c15 := UScalar.cast .U64 (at16 state 15)
  set part_sum := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
      c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15
  have hpsv : part_sum.val = (at16 state 1).val + (at16 state 2).val + (at16 state 3).val +
      (at16 state 4).val + (at16 state 5).val + (at16 state 6).val + (at16 state 7).val +
      (at16 state 8).val + (at16 state 9).val + (at16 state 10).val + (at16 state 11).val +
      (at16 state 12).val + (at16 state 13).val + (at16 state 14).val + (at16 state 15).val := by
    have hc1 : c1.val = (at16 state 1).val := u64_cast_u32_val _
    have hc2 : c2.val = (at16 state 2).val := u64_cast_u32_val _
    have hc3 : c3.val = (at16 state 3).val := u64_cast_u32_val _
    have hc4 : c4.val = (at16 state 4).val := u64_cast_u32_val _
    have hc5 : c5.val = (at16 state 5).val := u64_cast_u32_val _
    have hc6 : c6.val = (at16 state 6).val := u64_cast_u32_val _
    have hc7 : c7.val = (at16 state 7).val := u64_cast_u32_val _
    have hc8 : c8.val = (at16 state 8).val := u64_cast_u32_val _
    have hc9 : c9.val = (at16 state 9).val := u64_cast_u32_val _
    have hc10 : c10.val = (at16 state 10).val := u64_cast_u32_val _
    have hc11 : c11.val = (at16 state 11).val := u64_cast_u32_val _
    have hc12 : c12.val = (at16 state 12).val := u64_cast_u32_val _
    have hc13 : c13.val = (at16 state 13).val := u64_cast_u32_val _
    have hc14 : c14.val = (at16 state 14).val := u64_cast_u32_val _
    have hc15 : c15.val = (at16 state 15).val := u64_cast_u32_val _
    let s4 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add c1 c2) c3) c4
    let s7 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s4 c5) c6) c7
    let s10 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s7 c8) c9) c10
    let s13 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s10 c11) c12) c13
    let s14 := U64.wrapping_add s13 c14
    have ha4 : s4.val = c1.val + c2.val + c3.val + c4.val := u64_add4_val c1 c2 c3 c4 (by omega)
    have ha7 : s7.val = s4.val + c5.val + c6.val + c7.val := u64_add4_val s4 c5 c6 c7 (by omega)
    have ha10 : s10.val = s7.val + c8.val + c9.val + c10.val := u64_add4_val s7 c8 c9 c10 (by omega)
    have ha13 : s13.val = s10.val + c11.val + c12.val + c13.val := u64_add4_val s10 c11 c12 c13 (by omega)
    have ha14 : s14.val = s13.val + c14.val := u64_wrapping_add_eq s13 c14 (by omega)
    have ha15 : (U64.wrapping_add s14 c15).val = s14.val + c15.val := u64_wrapping_add_eq s14 c15 (by omega)
    change (U64.wrapping_add s14 c15).val = _
    rw [ha15, ha14, ha13, ha10, ha7, ha4]
    omega
  set full_sum := U64.wrapping_add part_sum c0
  have hfsv : full_sum.val = part_sum.val + (at16 state 0).val := by
    rw [u64_wrapping_add_eq]
    · simp only [c0, u64_cast_u32_val]
    · simp only [c0, u64_cast_u32_val]; omega
  obtain ⟨w0, hw0, hcw0, haw0⟩ := absM31_reduce_u62
    (U64.wrapping_sub (U64.wrapping_add part_sum (UScalar.cast .U64 AspisX2.aspis_core.field.P)) c0)
  let sh (j : Fin 15) : U32 := core.convert.num.FromU32U8.from
    (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS j)
  let term (j : Fin 15) : U64 := U64.wrapping_add full_sum
    (U64.wrapping_shl (UScalar.cast .U64 (at16 state j.succ)) (sh j))
  obtain ⟨w1, hw1, hcw1, haw1⟩ := absM31_reduce_u62 (term 0)
  obtain ⟨w2, hw2, hcw2, haw2⟩ := absM31_reduce_u62 (term 1)
  obtain ⟨w3, hw3, hcw3, haw3⟩ := absM31_reduce_u62 (term 2)
  obtain ⟨w4, hw4, hcw4, haw4⟩ := absM31_reduce_u62 (term 3)
  obtain ⟨w5, hw5, hcw5, haw5⟩ := absM31_reduce_u62 (term 4)
  obtain ⟨w6, hw6, hcw6, haw6⟩ := absM31_reduce_u62 (term 5)
  obtain ⟨w7, hw7, hcw7, haw7⟩ := absM31_reduce_u62 (term 6)
  obtain ⟨w8, hw8, hcw8, haw8⟩ := absM31_reduce_u62 (term 7)
  obtain ⟨w9, hw9, hcw9, haw9⟩ := absM31_reduce_u62 (term 8)
  obtain ⟨w10, hw10, hcw10, haw10⟩ := absM31_reduce_u62 (term 9)
  obtain ⟨w11, hw11, hcw11, haw11⟩ := absM31_reduce_u62 (term 10)
  obtain ⟨w12, hw12, hcw12, haw12⟩ := absM31_reduce_u62 (term 11)
  obtain ⟨w13, hw13, hcw13, haw13⟩ := absM31_reduce_u62 (term 12)
  obtain ⟨w14, hw14, hcw14, haw14⟩ := absM31_reduce_u62 (term 13)
  obtain ⟨w15, hw15, hcw15, haw15⟩ := absM31_reduce_u62 (term 14)
  obtain ⟨st1, hst1, hg1⟩ := array_update_ok_getElem state 0#usize w0 (by decide)
  obtain ⟨st2, hst2, hg2⟩ := array_update_ok_getElem st1 1#usize w1 (by decide)
  obtain ⟨st3, hst3, hg3⟩ := array_update_ok_getElem st2 2#usize w2 (by decide)
  obtain ⟨st4, hst4, hg4⟩ := array_update_ok_getElem st3 3#usize w3 (by decide)
  obtain ⟨st5, hst5, hg5⟩ := array_update_ok_getElem st4 4#usize w4 (by decide)
  obtain ⟨st6, hst6, hg6⟩ := array_update_ok_getElem st5 5#usize w5 (by decide)
  obtain ⟨st7, hst7, hg7⟩ := array_update_ok_getElem st6 6#usize w6 (by decide)
  obtain ⟨st8, hst8, hg8⟩ := array_update_ok_getElem st7 7#usize w7 (by decide)
  obtain ⟨st9, hst9, hg9⟩ := array_update_ok_getElem st8 8#usize w8 (by decide)
  obtain ⟨st10, hst10, hg10⟩ := array_update_ok_getElem st9 9#usize w9 (by decide)
  obtain ⟨st11, hst11, hg11⟩ := array_update_ok_getElem st10 10#usize w10 (by decide)
  obtain ⟨st12, hst12, hg12⟩ := array_update_ok_getElem st11 11#usize w11 (by decide)
  obtain ⟨st13, hst13, hg13⟩ := array_update_ok_getElem st12 12#usize w12 (by decide)
  obtain ⟨st14, hst14, hg14⟩ := array_update_ok_getElem st13 13#usize w13 (by decide)
  obtain ⟨st15, hst15, hg15⟩ := array_update_ok_getElem st14 14#usize w14 (by decide)
  obtain ⟨st16, hst16, hg16⟩ := array_update_ok_getElem st15 15#usize w15 (by decide)
  have hRun : AspisX2.aspis_statement.poseidon2.internal_linear_lazy state = .ok st16 := by
    have ia : ∀ (k : Usize) (j : Fin 16), k.val = j.val → Array.index_usize state k = .ok (at16 state j) :=
      fun k j h => array_index_fin state k j h
    have ish : ∀ (k : Usize) (j : Fin 15), k.val = j.val →
        Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS k =
          .ok (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS j) :=
      fun k j h => array_index_fin AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS k j h
    have hi1 : Array.index_usize st1 1#usize = .ok (at16 state 1) := by
      rw [array_index_16 st1 1#usize 1 rfl]; simp [at16, hg1]
    have hi2 : Array.index_usize st2 2#usize = .ok (at16 state 2) := by
      rw [array_index_16 st2 2#usize 2 rfl]; simp [at16, hg2, hg1]
    have hi3 : Array.index_usize st3 3#usize = .ok (at16 state 3) := by
      rw [array_index_16 st3 3#usize 3 rfl]; simp [at16, hg3, hg2, hg1]
    have hi4 : Array.index_usize st4 4#usize = .ok (at16 state 4) := by
      rw [array_index_16 st4 4#usize 4 rfl]; simp [at16, hg4, hg3, hg2, hg1]
    have hi5 : Array.index_usize st5 5#usize = .ok (at16 state 5) := by
      rw [array_index_16 st5 5#usize 5 rfl]; simp [at16, hg5, hg4, hg3, hg2, hg1]
    have hi6 : Array.index_usize st6 6#usize = .ok (at16 state 6) := by
      rw [array_index_16 st6 6#usize 6 rfl]; simp [at16, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi7 : Array.index_usize st7 7#usize = .ok (at16 state 7) := by
      rw [array_index_16 st7 7#usize 7 rfl]; simp [at16, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi8 : Array.index_usize st8 8#usize = .ok (at16 state 8) := by
      rw [array_index_16 st8 8#usize 8 rfl]; simp [at16, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi9 : Array.index_usize st9 9#usize = .ok (at16 state 9) := by
      rw [array_index_16 st9 9#usize 9 rfl]; simp [at16, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi10 : Array.index_usize st10 10#usize = .ok (at16 state 10) := by
      rw [array_index_16 st10 10#usize 10 rfl]; simp [at16, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi11 : Array.index_usize st11 11#usize = .ok (at16 state 11) := by
      rw [array_index_16 st11 11#usize 11 rfl]; simp [at16, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi12 : Array.index_usize st12 12#usize = .ok (at16 state 12) := by
      rw [array_index_16 st12 12#usize 12 rfl]; simp [at16, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi13 : Array.index_usize st13 13#usize = .ok (at16 state 13) := by
      rw [array_index_16 st13 13#usize 13 rfl]; simp [at16, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi14 : Array.index_usize st14 14#usize = .ok (at16 state 14) := by
      rw [array_index_16 st14 14#usize 14 rfl]; simp [at16, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hi15 : Array.index_usize st15 15#usize = .ok (at16 state 15) := by
      rw [array_index_16 st15 15#usize 15 rfl]; simp [at16, hg15, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]
    have hw1' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 1)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 0)))) = .ok w1 := hw1
    have hw2' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 2)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 1)))) = .ok w2 := hw2
    have hw3' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 3)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 2)))) = .ok w3 := hw3
    have hw4' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 4)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 3)))) = .ok w4 := hw4
    have hw5' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 5)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 4)))) = .ok w5 := hw5
    have hw6' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 6)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 5)))) = .ok w6 := hw6
    have hw7' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 7)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 6)))) = .ok w7 := hw7
    have hw8' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 8)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 7)))) = .ok w8 := hw8
    have hw9' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 9)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 8)))) = .ok w9 := hw9
    have hw10' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 10)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 9)))) = .ok w10 := hw10
    have hw11' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 11)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 10)))) = .ok w11 := hw11
    have hw12' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 12)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 11)))) = .ok w12 := hw12
    have hw13' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 13)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 12)))) = .ok w13 := hw13
    have hw14' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 14)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 13)))) = .ok w14 := hw14
    have hw15' : AspisX2.aspis_core.field.M31.reduce_u62 (U64.wrapping_add full_sum
        (U64.wrapping_shl (UScalar.cast .U64 (at16 state 15)) (core.convert.num.FromU32U8.from
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 14)))) = .ok w15 := hw15
    unfold AspisX2.aspis_statement.poseidon2.internal_linear_lazy
    rw [ia 1#usize 1 rfl, bind_ok, lift_bind,
        ia 2#usize 2 rfl, bind_ok, lift_bind, lift_bind,
        ia 3#usize 3 rfl, bind_ok, lift_bind, lift_bind,
        ia 4#usize 4 rfl, bind_ok, lift_bind, lift_bind,
        ia 5#usize 5 rfl, bind_ok, lift_bind, lift_bind,
        ia 6#usize 6 rfl, bind_ok, lift_bind, lift_bind,
        ia 7#usize 7 rfl, bind_ok, lift_bind, lift_bind,
        ia 8#usize 8 rfl, bind_ok, lift_bind, lift_bind,
        ia 9#usize 9 rfl, bind_ok, lift_bind, lift_bind,
        ia 10#usize 10 rfl, bind_ok, lift_bind, lift_bind,
        ia 11#usize 11 rfl, bind_ok, lift_bind, lift_bind,
        ia 12#usize 12 rfl, bind_ok, lift_bind, lift_bind,
        ia 13#usize 13 rfl, bind_ok, lift_bind, lift_bind,
        ia 14#usize 14 rfl, bind_ok, lift_bind, lift_bind,
        ia 15#usize 15 rfl, bind_ok, lift_bind, lift_bind,
        ia 0#usize 0 rfl, bind_ok, lift_bind, lift_bind,
        lift_bind, lift_bind, lift_bind, lift_bind]
    change (do
      let m16 ← AspisX2.aspis_core.field.M31.reduce_u62
        (U64.wrapping_sub (U64.wrapping_add part_sum (UScalar.cast .U64 AspisX2.aspis_core.field.P)) c0)
      let state1 ← Array.update state 0#usize m16
      let m17 ← Array.index_usize state1 1#usize
      let i33 ← lift (UScalar.cast .U64 m17)
      let i34 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 0#usize
      let i35 ← lift (core.convert.num.FromU32U8.from i34)
      let i36 ← lift (U64.wrapping_shl i33 i35)
      let i37 ← lift (U64.wrapping_add full_sum i36)
      let m18 ← AspisX2.aspis_core.field.M31.reduce_u62 i37
      let state2 ← Array.update state1 1#usize m18
      let m19 ← Array.index_usize state2 2#usize
      let i38 ← lift (UScalar.cast .U64 m19)
      let i39 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 1#usize
      let i40 ← lift (core.convert.num.FromU32U8.from i39)
      let i41 ← lift (U64.wrapping_shl i38 i40)
      let i42 ← lift (U64.wrapping_add full_sum i41)
      let m20 ← AspisX2.aspis_core.field.M31.reduce_u62 i42
      let state3 ← Array.update state2 2#usize m20
      let m21 ← Array.index_usize state3 3#usize
      let i43 ← lift (UScalar.cast .U64 m21)
      let i44 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 2#usize
      let i45 ← lift (core.convert.num.FromU32U8.from i44)
      let i46 ← lift (U64.wrapping_shl i43 i45)
      let i47 ← lift (U64.wrapping_add full_sum i46)
      let m22 ← AspisX2.aspis_core.field.M31.reduce_u62 i47
      let state4 ← Array.update state3 3#usize m22
      let m23 ← Array.index_usize state4 4#usize
      let i48 ← lift (UScalar.cast .U64 m23)
      let i49 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 3#usize
      let i50 ← lift (core.convert.num.FromU32U8.from i49)
      let i51 ← lift (U64.wrapping_shl i48 i50)
      let i52 ← lift (U64.wrapping_add full_sum i51)
      let m24 ← AspisX2.aspis_core.field.M31.reduce_u62 i52
      let state5 ← Array.update state4 4#usize m24
      let m25 ← Array.index_usize state5 5#usize
      let i53 ← lift (UScalar.cast .U64 m25)
      let i54 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 4#usize
      let i55 ← lift (core.convert.num.FromU32U8.from i54)
      let i56 ← lift (U64.wrapping_shl i53 i55)
      let i57 ← lift (U64.wrapping_add full_sum i56)
      let m26 ← AspisX2.aspis_core.field.M31.reduce_u62 i57
      let state6 ← Array.update state5 5#usize m26
      let m27 ← Array.index_usize state6 6#usize
      let i58 ← lift (UScalar.cast .U64 m27)
      let i59 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 5#usize
      let i60 ← lift (core.convert.num.FromU32U8.from i59)
      let i61 ← lift (U64.wrapping_shl i58 i60)
      let i62 ← lift (U64.wrapping_add full_sum i61)
      let m28 ← AspisX2.aspis_core.field.M31.reduce_u62 i62
      let state7 ← Array.update state6 6#usize m28
      let m29 ← Array.index_usize state7 7#usize
      let i63 ← lift (UScalar.cast .U64 m29)
      let i64 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 6#usize
      let i65 ← lift (core.convert.num.FromU32U8.from i64)
      let i66 ← lift (U64.wrapping_shl i63 i65)
      let i67 ← lift (U64.wrapping_add full_sum i66)
      let m30 ← AspisX2.aspis_core.field.M31.reduce_u62 i67
      let state8 ← Array.update state7 7#usize m30
      let m31 ← Array.index_usize state8 8#usize
      let i68 ← lift (UScalar.cast .U64 m31)
      let i69 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 7#usize
      let i70 ← lift (core.convert.num.FromU32U8.from i69)
      let i71 ← lift (U64.wrapping_shl i68 i70)
      let i72 ← lift (U64.wrapping_add full_sum i71)
      let m32 ← AspisX2.aspis_core.field.M31.reduce_u62 i72
      let state9 ← Array.update state8 8#usize m32
      let m33 ← Array.index_usize state9 9#usize
      let i73 ← lift (UScalar.cast .U64 m33)
      let i74 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 8#usize
      let i75 ← lift (core.convert.num.FromU32U8.from i74)
      let i76 ← lift (U64.wrapping_shl i73 i75)
      let i77 ← lift (U64.wrapping_add full_sum i76)
      let m34 ← AspisX2.aspis_core.field.M31.reduce_u62 i77
      let state10 ← Array.update state9 9#usize m34
      let m35 ← Array.index_usize state10 10#usize
      let i78 ← lift (UScalar.cast .U64 m35)
      let i79 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 9#usize
      let i80 ← lift (core.convert.num.FromU32U8.from i79)
      let i81 ← lift (U64.wrapping_shl i78 i80)
      let i82 ← lift (U64.wrapping_add full_sum i81)
      let m36 ← AspisX2.aspis_core.field.M31.reduce_u62 i82
      let state11 ← Array.update state10 10#usize m36
      let m37 ← Array.index_usize state11 11#usize
      let i83 ← lift (UScalar.cast .U64 m37)
      let i84 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 10#usize
      let i85 ← lift (core.convert.num.FromU32U8.from i84)
      let i86 ← lift (U64.wrapping_shl i83 i85)
      let i87 ← lift (U64.wrapping_add full_sum i86)
      let m38 ← AspisX2.aspis_core.field.M31.reduce_u62 i87
      let state12 ← Array.update state11 11#usize m38
      let m39 ← Array.index_usize state12 12#usize
      let i88 ← lift (UScalar.cast .U64 m39)
      let i89 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 11#usize
      let i90 ← lift (core.convert.num.FromU32U8.from i89)
      let i91 ← lift (U64.wrapping_shl i88 i90)
      let i92 ← lift (U64.wrapping_add full_sum i91)
      let m40 ← AspisX2.aspis_core.field.M31.reduce_u62 i92
      let state13 ← Array.update state12 12#usize m40
      let m41 ← Array.index_usize state13 13#usize
      let i93 ← lift (UScalar.cast .U64 m41)
      let i94 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 12#usize
      let i95 ← lift (core.convert.num.FromU32U8.from i94)
      let i96 ← lift (U64.wrapping_shl i93 i95)
      let i97 ← lift (U64.wrapping_add full_sum i96)
      let m42 ← AspisX2.aspis_core.field.M31.reduce_u62 i97
      let state14 ← Array.update state13 13#usize m42
      let m43 ← Array.index_usize state14 14#usize
      let i98 ← lift (UScalar.cast .U64 m43)
      let i99 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 13#usize
      let i100 ← lift (core.convert.num.FromU32U8.from i99)
      let i101 ← lift (U64.wrapping_shl i98 i100)
      let i102 ← lift (U64.wrapping_add full_sum i101)
      let m44 ← AspisX2.aspis_core.field.M31.reduce_u62 i102
      let state15 ← Array.update state14 14#usize m44
      let m45 ← Array.index_usize state15 15#usize
      let i103 ← lift (UScalar.cast .U64 m45)
      let i104 ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS 14#usize
      let i105 ← lift (core.convert.num.FromU32U8.from i104)
      let i106 ← lift (U64.wrapping_shl i103 i105)
      let i107 ← lift (U64.wrapping_add full_sum i106)
      let m46 ← AspisX2.aspis_core.field.M31.reduce_u62 i107
      Array.update state15 15#usize m46) = .ok st16
    simp only [bind_tc_eq]
    rw [hw0, bind_ok, hst1, bind_ok,
        hi1, bind_ok, lift_bind, ish 0#usize 0 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw1', bind_ok, hst2, bind_ok,
        hi2, bind_ok, lift_bind, ish 1#usize 1 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw2', bind_ok, hst3, bind_ok,
        hi3, bind_ok, lift_bind, ish 2#usize 2 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw3', bind_ok, hst4, bind_ok,
        hi4, bind_ok, lift_bind, ish 3#usize 3 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw4', bind_ok, hst5, bind_ok,
        hi5, bind_ok, lift_bind, ish 4#usize 4 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw5', bind_ok, hst6, bind_ok,
        hi6, bind_ok, lift_bind, ish 5#usize 5 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw6', bind_ok, hst7, bind_ok,
        hi7, bind_ok, lift_bind, ish 6#usize 6 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw7', bind_ok, hst8, bind_ok,
        hi8, bind_ok, lift_bind, ish 7#usize 7 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw8', bind_ok, hst9, bind_ok,
        hi9, bind_ok, lift_bind, ish 8#usize 8 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw9', bind_ok, hst10, bind_ok,
        hi10, bind_ok, lift_bind, ish 9#usize 9 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw10', bind_ok, hst11, bind_ok,
        hi11, bind_ok, lift_bind, ish 10#usize 10 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw11', bind_ok, hst12, bind_ok,
        hi12, bind_ok, lift_bind, ish 11#usize 11 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw12', bind_ok, hst13, bind_ok,
        hi13, bind_ok, lift_bind, ish 12#usize 12 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw13', bind_ok, hst14, bind_ok,
        hi14, bind_ok, lift_bind, ish 13#usize 13 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw14', bind_ok, hst15, bind_ok,
        hi15, bind_ok, lift_bind, ish 14#usize 14 rfl, bind_ok,
        lift_bind, lift_bind, lift_bind, hw15', bind_ok, hst16]
  have hCanon : CanonicalWords11 st16 := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hi16 : idx < 16 := by simpa [st16.property] using hidx
    change (at16 st16 ⟨idx, hi16⟩).val < 2147483647
    interval_cases idx <;>
      simp [at16, hg16, hg15, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1] <;>
      assumption
  refine ⟨st16, hRun, hCanon, ?_⟩
  have hFold : (List.ofFn (fun i : Fin 15 => absState16 state i.succ)).foldl (· + ·) 0 =
      (part_sum.val : M31E) := by
    rw [hpsv]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, absState16, absM31, zero_add]
    push_cast
    ring
  have hTermCast (j : Fin 15) : ((term j).val : M31E) =
      ((part_sum.val : M31E) + absState16 state 0) +
        absState16 state j.succ * ((1 <<< R0P.poseidonInternalShifts j : Nat) : M31E) := by
    have hshVal : (sh j).val = R0P.poseidonInternalShifts j := by
      have h1 : (sh j).val = (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS j).val := by
        dsimp only [sh, core.convert.num.FromU32U8.from]
        change (BitVec.setWidth 32 (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS j).bv).toNat =
          (at15 AspisX2.aspis_statement.poseidon2.INTERNAL_SHIFTS j).bv.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (at15 _ j).bv.isLt (by decide))]
      rw [h1, internal_shifts_match j]
    have hshLe : (sh j).val ≤ 16 := by rw [hshVal]; fin_cases j <;> decide
    have hShl : (U64.wrapping_shl (UScalar.cast .U64 (at16 state j.succ)) (sh j)).val =
        (at16 state j.succ).val * (1 <<< R0P.poseidonInternalShifts j) := by
      rw [u64_wrapping_shl_eq _ _ hshLe (by rw [u64_cast_u32_val]; exact hci j.succ),
        u64_cast_u32_val, hshVal]
    have hpow16 : 1 <<< R0P.poseidonInternalShifts j ≤ 2 ^ 16 := by fin_cases j <;> decide
    have hShlLt : (U64.wrapping_shl (UScalar.cast .U64 (at16 state j.succ)) (sh j)).val < 2 ^ 48 := by
      rw [hShl]
      have hcj := hci j.succ
      calc (at16 state j.succ).val * (1 <<< R0P.poseidonInternalShifts j)
          ≤ 2147483647 * 2 ^ 16 := Nat.mul_le_mul (le_of_lt hcj) hpow16
        _ < 2 ^ 48 := by decide
    have hAdd : (term j).val = full_sum.val +
        (at16 state j.succ).val * (1 <<< R0P.poseidonInternalShifts j) := by
      dsimp only [term]
      rw [u64_wrapping_add_eq _ _ (by omega), hShl]
    rw [hAdd, hfsv]
    push_cast
    rfl
  funext idx
  unfold R0P.poseidonInternalLinear
  rw [hFold]
  unfold absState16
  fin_cases idx
  · simp only [at16, hg16, hg15, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1,
      UScalar.ofNatCore_val_eq, Fin.val_zero, _root_.dite_true]
    norm_num only
    simp only [ite_true, ite_false]
    rw [haw0]
    have hPval : (UScalar.cast .U64 AspisX2.aspis_core.field.P).val = 2147483647 := by
      unfold AspisX2.aspis_core.field.P; decide
    have hAddP : (U64.wrapping_add part_sum (UScalar.cast .U64 AspisX2.aspis_core.field.P)).val =
        part_sum.val + 2147483647 := by
      rw [u64_wrapping_add_eq _ _ (by rw [hPval]; omega), hPval]
    have hSub : (U64.wrapping_sub (U64.wrapping_add part_sum (UScalar.cast .U64 AspisX2.aspis_core.field.P)) c0).val =
        part_sum.val + 2147483647 - (at16 state 0).val := by
      rw [u64_wrapping_sub_eq _ _ (by rw [hAddP]; simp only [c0, u64_cast_u32_val]; omega), hAddP]
      simp only [c0, u64_cast_u32_val]
    rw [hSub, Nat.cast_sub (by omega), Nat.cast_add]
    have hP0 : ((2147483647 : Nat) : M31E) = 0 := by
      change ((AspisV8R15.ExactTowerBase.P : Nat) : M31E) = 0; exact ZMod.natCast_self _
    rw [hP0, add_zero]; rfl
  all_goals
    simp only [at16, hg16, hg15, hg14, hg13, hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1,
      UScalar.ofNatCore_val_eq, Fin.val_mk, _root_.dite_false]
    norm_num only
    simp only [ite_true, ite_false]
    first
    | exact haw1.trans (hTermCast 0)
    | exact haw2.trans (hTermCast 1)
    | exact haw3.trans (hTermCast 2)
    | exact haw4.trans (hTermCast 3)
    | exact haw5.trans (hTermCast 4)
    | exact haw6.trans (hTermCast 5)
    | exact haw7.trans (hTermCast 6)
    | exact haw8.trans (hTermCast 7)
    | exact haw9.trans (hTermCast 8)
    | exact haw10.trans (hTermCast 9)
    | exact haw11.trans (hTermCast 10)
    | exact haw12.trans (hTermCast 11)
    | exact haw13.trans (hTermCast 12)
    | exact haw14.trans (hTermCast 13)
    | exact haw15.trans (hTermCast 14)

private theorem external_sbox_loop0_spec (constants state0 : State16)
    (cc : CanonicalWords11 constants) (hc0 : CanonicalWords11 state0) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
        { start := 0#usize, «end» := 16#usize } state0 constants = .ok out ∧
      CanonicalWords11 out ∧
      ∀ i : Fin 16, absState16 out i = R0P.poseidonPow5 (absState16 state0 i + absState16 constants i) := by
  let Inv : (core.ops.range.Range Usize × State16) → Prop := fun (r, st) =>
    r.end = 16#usize ∧ r.start.val ≤ 16 ∧ CanonicalWords11 st ∧
    ∀ i : Fin 16, absState16 st i =
      if i.val < r.start.val then R0P.poseidonPow5 (absState16 state0 i + absState16 constants i)
      else absState16 state0 i
  have hSpec : AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
      { start := 0#usize, «end» := 16#usize } state0 constants ⦃ fun out =>
        CanonicalWords11 out ∧
        ∀ i : Fin 16, absState16 out i = R0P.poseidonPow5 (absState16 state0 i + absState16 constants i) ⦄ := by
    unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
    apply loop.spec_decr_nat (fun s => 16 - s.1.start.val) Inv
    · rintro ⟨range, current⟩ ⟨hend, hbound, hcanon, hinv⟩
      unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
      apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) range)
      rintro ⟨opt, next⟩ ⟨hnext, hendnext⟩
      have hend' : next.end = 16#usize := hendnext.trans hend
      by_cases hlt : range.start.val < range.end.val
      · rw [if_pos hlt] at hnext
        rcases hnext with ⟨rfl, hstart⟩
        have hkLt : range.start.val < 16 := by scalar_tac
        have hIdxS : Array.index_usize current range.start = .ok (at16 current ⟨range.start.val, hkLt⟩) :=
          array_index_at current range.start hkLt
        have hIdxC : Array.index_usize constants range.start = .ok (at16 constants ⟨range.start.val, hkLt⟩) :=
          array_index_at constants range.start hkLt
        obtain ⟨m1, hm1, hcm1, ham1⟩ := absM31_add (at16 current ⟨range.start.val, hkLt⟩)
          (at16 constants ⟨range.start.val, hkLt⟩)
          (canon_of_canonicalWords11 current hcanon ⟨range.start.val, hkLt⟩)
          (canon_of_canonicalWords11 constants cc ⟨range.start.val, hkLt⟩)
        obtain ⟨m2, hm2, hcm2, ham2⟩ := absM31_pow5 m1 hcm1
        obtain ⟨st1, hst1, hget1⟩ := array_update_ok_getElem current range.start m2 hkLt
        dsimp only [Inv]
        refine (?_ : (do
          let m ← Array.index_usize current range.start
          let i ← Array.index_usize constants range.start
          let m1 ← AspisX2.aspis_core.field.M31.add m i
          let m2 ← AspisX2.aspis_statement.poseidon2.pow5 m1
          let a ← Array.update current range.start m2
          Result.ok (ControlFlow.cont (next, a))) ⦃ _ ⦄)
        simp only [hIdxS, hIdxC, hm1, hm2, hst1, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨hend', by omega, ?_, ?_⟩, by omega⟩
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hj16 : j < 16 := by simpa [st1.property] using hj
          change (at16 st1 ⟨j, hj16⟩).val < 2147483647
          rw [show at16 st1 ⟨j, hj16⟩ = arrayAt st1 ⟨j, hj16⟩ from rfl, hget1 ⟨j, hj16⟩]
          split_ifs
          · exact hcm2
          · exact canon_of_canonicalWords11 current hcanon ⟨j, hj16⟩
        · intro i
          rw [hstart]
          by_cases heq : i.val = range.start.val
          · have hfin : i = ⟨range.start.val, hkLt⟩ := Fin.ext heq
            subst hfin
            rw [if_pos (by omega)]
            have hprev := hinv ⟨range.start.val, hkLt⟩
            rw [if_neg (by omega)] at hprev
            simp only [absState16, at16, hget1 ⟨range.start.val, hkLt⟩, ↓reduceIte, ham2, ham1]
            exact congrArg (fun z => R0P.poseidonPow5 (z + absM31 (at16 constants ⟨range.start.val, hkLt⟩))) hprev
          · have hlt_iff : (i.val < range.start.val + 1) ↔ (i.val < range.start.val) := by omega
            simp only [absState16, at16, hget1 ⟨i.val, i.isLt⟩, heq, ↓reduceIte, hlt_iff]
            exact hinv i
      · rw [if_neg hlt] at hnext
        rcases hnext with ⟨rfl, _⟩
        refine (?_ : (Result.ok (ControlFlow.done current)) ⦃ _ ⦄)
        rw [spec_ok]
        have heq16 : range.start.val = 16 := by scalar_tac
        refine ⟨hcanon, fun i => ?_⟩
        have := hinv i
        rw [heq16, if_pos i.isLt] at this
        exact this
    · refine ⟨rfl, by decide, hc0, fun i => ?_⟩
      rw [if_neg (by simp)]
  obtain ⟨out, hout, h1, h2⟩ := spec_result hSpec
  exact ⟨out, hout, h1, h2⟩

private theorem external_sbox_loop2_spec (constants state0 : State16)
    (cc : CanonicalWords11 constants) (hc0 : CanonicalWords11 state0) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0
        { start := 0#usize, «end» := 16#usize } state0 constants = .ok out ∧
      CanonicalWords11 out ∧
      ∀ i : Fin 16, absState16 out i = R0P.poseidonPow5 (absState16 state0 i + absState16 constants i) := by
  let Inv : (core.ops.range.Range Usize × State16) → Prop := fun (r, st) =>
    r.end = 16#usize ∧ r.start.val ≤ 16 ∧ CanonicalWords11 st ∧
    ∀ i : Fin 16, absState16 st i =
      if i.val < r.start.val then R0P.poseidonPow5 (absState16 state0 i + absState16 constants i)
      else absState16 state0 i
  have hSpec : AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0
      { start := 0#usize, «end» := 16#usize } state0 constants ⦃ fun out =>
        CanonicalWords11 out ∧
        ∀ i : Fin 16, absState16 out i = R0P.poseidonPow5 (absState16 state0 i + absState16 constants i) ⦄ := by
    unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0
    apply loop.spec_decr_nat (fun s => 16 - s.1.start.val) Inv
    · rintro ⟨range, current⟩ ⟨hend, hbound, hcanon, hinv⟩
      unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0.body
      apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) range)
      rintro ⟨opt, next⟩ ⟨hnext, hendnext⟩
      have hend' : next.end = 16#usize := hendnext.trans hend
      by_cases hlt : range.start.val < range.end.val
      · rw [if_pos hlt] at hnext
        rcases hnext with ⟨rfl, hstart⟩
        have hkLt : range.start.val < 16 := by scalar_tac
        have hIdxS : Array.index_usize current range.start = .ok (at16 current ⟨range.start.val, hkLt⟩) :=
          array_index_at current range.start hkLt
        have hIdxC : Array.index_usize constants range.start = .ok (at16 constants ⟨range.start.val, hkLt⟩) :=
          array_index_at constants range.start hkLt
        obtain ⟨m1, hm1, hcm1, ham1⟩ := absM31_add (at16 current ⟨range.start.val, hkLt⟩)
          (at16 constants ⟨range.start.val, hkLt⟩)
          (canon_of_canonicalWords11 current hcanon ⟨range.start.val, hkLt⟩)
          (canon_of_canonicalWords11 constants cc ⟨range.start.val, hkLt⟩)
        obtain ⟨m2, hm2, hcm2, ham2⟩ := absM31_pow5 m1 hcm1
        obtain ⟨st1, hst1, hget1⟩ := array_update_ok_getElem current range.start m2 hkLt
        dsimp only [Inv]
        refine (?_ : (do
          let m ← Array.index_usize current range.start
          let i ← Array.index_usize constants range.start
          let m1 ← AspisX2.aspis_core.field.M31.add m i
          let m2 ← AspisX2.aspis_statement.poseidon2.pow5 m1
          let a ← Array.update current range.start m2
          Result.ok (ControlFlow.cont (next, a))) ⦃ _ ⦄)
        simp only [hIdxS, hIdxC, hm1, hm2, hst1, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨hend', by omega, ?_, ?_⟩, by omega⟩
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hj16 : j < 16 := by simpa [st1.property] using hj
          change (at16 st1 ⟨j, hj16⟩).val < 2147483647
          rw [show at16 st1 ⟨j, hj16⟩ = arrayAt st1 ⟨j, hj16⟩ from rfl, hget1 ⟨j, hj16⟩]
          split_ifs
          · exact hcm2
          · exact canon_of_canonicalWords11 current hcanon ⟨j, hj16⟩
        · intro i
          rw [hstart]
          by_cases heq : i.val = range.start.val
          · have hfin : i = ⟨range.start.val, hkLt⟩ := Fin.ext heq
            subst hfin
            rw [if_pos (by omega)]
            have hprev := hinv ⟨range.start.val, hkLt⟩
            rw [if_neg (by omega)] at hprev
            simp only [absState16, at16, hget1 ⟨range.start.val, hkLt⟩, ↓reduceIte, ham2, ham1]
            exact congrArg (fun z => R0P.poseidonPow5 (z + absM31 (at16 constants ⟨range.start.val, hkLt⟩))) hprev
          · have hlt_iff : (i.val < range.start.val + 1) ↔ (i.val < range.start.val) := by omega
            simp only [absState16, at16, hget1 ⟨i.val, i.isLt⟩, heq, ↓reduceIte, hlt_iff]
            exact hinv i
      · rw [if_neg hlt] at hnext
        rcases hnext with ⟨rfl, _⟩
        refine (?_ : (Result.ok (ControlFlow.done current)) ⦃ _ ⦄)
        rw [spec_ok]
        have heq16 : range.start.val = 16 := by scalar_tac
        refine ⟨hcanon, fun i => ?_⟩
        have := hinv i
        rw [heq16, if_pos i.isLt] at this
        exact this
    · refine ⟨rfl, by decide, hc0, fun i => ?_⟩
      rw [if_neg (by simp)]
  obtain ⟨out, hout, h1, h2⟩ := spec_result hSpec
  exact ⟨out, hout, h1, h2⟩

private theorem external_initial_const_eq (r : Fin 4) (i : Fin 16) :
    absM31 (at16 (arrayAt AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨r.val, r.isLt⟩) i) =
      R0P.poseidonExternalInitial (K := M31E) r i := by
  unfold AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL R0P.poseidonExternalInitial
  fin_cases r <;> fin_cases i <;> rfl

private theorem external_final_const_eq (r : Fin 4) (i : Fin 16) :
    absM31 (at16 (arrayAt AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL ⟨r.val, r.isLt⟩) i) =
      R0P.poseidonExternalFinal (K := M31E) r i := by
  unfold AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL R0P.poseidonExternalFinal
  fin_cases r <;> fin_cases i <;> rfl

private theorem internal_const_eq (r : Fin 14) :
    absM31 (at14 AspisX2.aspis_statement.poseidon2.INTERNAL r) =
      R0P.poseidonInternalConstants (K := M31E) r := by
  unfold AspisX2.aspis_statement.poseidon2.INTERNAL R0P.poseidonInternalConstants
  fin_cases r <;> rfl

private theorem list_take_succ_ofFn {α : Type} {n : Nat} (f : Fin n → α) (k : Nat) (hk : k < n) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp [hk])]
  simp

private theorem initial_phase_abs (state0 : State16) (hc0 : CanonicalWords11 state0) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0
        { start := 0#usize, «end» := 4#usize } state0 = .ok out ∧
      CanonicalWords11 out ∧
      absState16 out =
        (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalInitial (K := M31E) r)).foldl
          R0P.poseidonFullRound (absState16 state0) := by
  let Inv : (core.ops.range.Range Usize × State16) → Prop := fun (r, st) =>
    r.end = 4#usize ∧ r.start.val ≤ 4 ∧ CanonicalWords11 st ∧
    absState16 st =
      ((List.ofFn (fun j : Fin 4 => R0P.poseidonExternalInitial (K := M31E) j)).take r.start.val).foldl
        R0P.poseidonFullRound (absState16 state0)
  have hSpec : AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0
      { start := 0#usize, «end» := 4#usize } state0 ⦃ fun out =>
        CanonicalWords11 out ∧
        absState16 out =
          (List.ofFn (fun j : Fin 4 => R0P.poseidonExternalInitial (K := M31E) j)).foldl
            R0P.poseidonFullRound (absState16 state0) ⦄ := by
    unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0
    apply loop.spec_decr_nat (fun s => 4 - s.1.start.val) Inv
    · rintro ⟨range, current⟩ ⟨hend, hbound, hcanon, hinv⟩
      unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0.body
      apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) range)
      rintro ⟨opt, next⟩ ⟨hnext, hendnext⟩
      have hend' : next.end = 4#usize := hendnext.trans hend
      by_cases hlt : range.start.val < range.end.val
      · rw [if_pos hlt] at hnext
        rcases hnext with ⟨rfl, hstart⟩
        have hkLt : range.start.val < 4 := by scalar_tac
        have hIdxC : Array.index_usize AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL range.start =
            .ok (arrayAt AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨range.start.val, hkLt⟩) :=
          array_index_at AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL range.start hkLt
        have hcc : CanonicalWords11 (arrayAt AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL ⟨range.start.val, hkLt⟩) :=
          initial_constants _ (List.getElem_mem _)
        obtain ⟨st1, hst1, hc1, ha1⟩ := external_sbox_loop0_spec _ current hcc hcanon
        obtain ⟨st2, hst2, hc2, ha2⟩ := absState_external_linear_lazy st1 hc1
        dsimp only [Inv]
        refine (?_ : (do
          let constants ← Array.index_usize AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL range.start
          let state1 ← AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 { start := 0#usize, «end» := 16#usize } current constants
          let state2 ← AspisX2.aspis_statement.poseidon2.external_linear_lazy state1
          Result.ok (ControlFlow.cont (next, state2))) ⦃ _ ⦄)
        simp only [hIdxC, hst1, hst2, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨hend', by omega, hc2, ?_⟩, by omega⟩
        rw [hstart, list_take_succ_ofFn _ range.start.val hkLt, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv, ha2]
        unfold R0P.poseidonFullRound
        congr 1; funext i
        rw [ha1 i]
        simp only [absState16, external_initial_const_eq ⟨range.start.val, hkLt⟩ i]
      · rw [if_neg hlt] at hnext
        rcases hnext with ⟨rfl, _⟩
        refine (?_ : (Result.ok (ControlFlow.done current)) ⦃ _ ⦄)
        rw [spec_ok]
        have heq4 : range.start.val = 4 := by scalar_tac
        rw [heq4, List.take_of_length_le (by simp)] at hinv
        exact ⟨hcanon, hinv⟩
    · exact ⟨rfl, by decide, hc0, by simp⟩
  obtain ⟨out, hout, h1, h2⟩ := spec_result hSpec
  exact ⟨out, hout, h1, h2⟩

private theorem internal_phase_abs (state0 : State16) (hc0 : CanonicalWords11 state0) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop1
        { start := 0#usize, «end» := 14#usize } state0 = .ok out ∧
      CanonicalWords11 out ∧
      absState16 out =
        (List.ofFn (fun r : Fin 14 => R0P.poseidonInternalConstants (K := M31E) r)).foldl
          R0P.poseidonInternalRound (absState16 state0) := by
  let Inv : (core.ops.range.Range Usize × State16) → Prop := fun (r, st) =>
    r.end = 14#usize ∧ r.start.val ≤ 14 ∧ CanonicalWords11 st ∧
    absState16 st =
      ((List.ofFn (fun j : Fin 14 => R0P.poseidonInternalConstants (K := M31E) j)).take r.start.val).foldl
        R0P.poseidonInternalRound (absState16 state0)
  have hSpec : AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop1
      { start := 0#usize, «end» := 14#usize } state0 ⦃ fun out =>
        CanonicalWords11 out ∧
        absState16 out =
          (List.ofFn (fun j : Fin 14 => R0P.poseidonInternalConstants (K := M31E) j)).foldl
            R0P.poseidonInternalRound (absState16 state0) ⦄ := by
    unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop1
    apply loop.spec_decr_nat (fun s => 14 - s.1.start.val) Inv
    · rintro ⟨range, current⟩ ⟨hend, hbound, hcanon, hinv⟩
      unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop1.body
      apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) range)
      rintro ⟨opt, next⟩ ⟨hnext, hendnext⟩
      have hend' : next.end = 14#usize := hendnext.trans hend
      by_cases hlt : range.start.val < range.end.val
      · rw [if_pos hlt] at hnext
        rcases hnext with ⟨rfl, hstart⟩
        have hkLt : range.start.val < 14 := by scalar_tac
        have hIdx0 : Array.index_usize current 0#usize = .ok (at16 current ⟨0, by decide⟩) :=
          array_index_fin current 0#usize ⟨0, by decide⟩ rfl
        have hIdxC : Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL range.start =
            .ok (at14 AspisX2.aspis_statement.poseidon2.INTERNAL ⟨range.start.val, hkLt⟩) :=
          array_index_at AspisX2.aspis_statement.poseidon2.INTERNAL range.start hkLt
        have hcc : (at14 AspisX2.aspis_statement.poseidon2.INTERNAL ⟨range.start.val, hkLt⟩).val < 2147483647 :=
          internal_constants _ (List.getElem_mem _)
        obtain ⟨m1, hm1, hcm1, ham1⟩ := absM31_add (at16 current ⟨0, by decide⟩)
          (at14 AspisX2.aspis_statement.poseidon2.INTERNAL ⟨range.start.val, hkLt⟩)
          (canon_of_canonicalWords11 current hcanon ⟨0, by decide⟩) hcc
        obtain ⟨m2, hm2, hcm2, ham2⟩ := absM31_pow5 m1 hcm1
        obtain ⟨st1, hst1, hget1⟩ := array_update_ok_getElem current 0#usize m2 (by decide)
        have hc1 : CanonicalWords11 st1 := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hj16 : j < 16 := by simpa [st1.property] using hj
          change (at16 st1 ⟨j, hj16⟩).val < 2147483647
          rw [show at16 st1 ⟨j, hj16⟩ = arrayAt st1 ⟨j, hj16⟩ from rfl, hget1 ⟨j, hj16⟩]
          split_ifs
          · exact hcm2
          · exact canon_of_canonicalWords11 current hcanon ⟨j, hj16⟩
        obtain ⟨st2, hst2, hc2, ha2⟩ := absState_internal_linear_lazy st1 hc1
        dsimp only [Inv]
        refine (?_ : (do
          let m ← Array.index_usize current 0#usize
          let i ← Array.index_usize AspisX2.aspis_statement.poseidon2.INTERNAL range.start
          let m1 ← AspisX2.aspis_core.field.M31.add m i
          let m2 ← AspisX2.aspis_statement.poseidon2.pow5 m1
          let state1 ← Array.update current 0#usize m2
          let state2 ← AspisX2.aspis_statement.poseidon2.internal_linear_lazy state1
          Result.ok (ControlFlow.cont (next, state2))) ⦃ _ ⦄)
        simp only [hIdx0, hIdxC, hm1, hm2, hst1, hst2, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨hend', by omega, hc2, ?_⟩, by omega⟩
        rw [hstart, list_take_succ_ofFn _ range.start.val hkLt, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv, ha2]
        unfold R0P.poseidonInternalRound
        congr 1; funext i
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos rfl]
          have h0 : at16 st1 (0 : Fin 16) = m2 := by
            have := hget1 ⟨0, by decide⟩; simp at this; exact this
          simp only [absState16, h0, ham2, ham1, internal_const_eq ⟨range.start.val, hkLt⟩]
          rfl
        · rw [if_neg hi0]
          have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hi : at16 st1 i = at16 current i := by
            have := hget1 i; simp [hne] at this; exact this
          simp only [absState16, hi]
      · rw [if_neg hlt] at hnext
        rcases hnext with ⟨rfl, _⟩
        refine (?_ : (Result.ok (ControlFlow.done current)) ⦃ _ ⦄)
        rw [spec_ok]
        have heq14 : range.start.val = 14 := by scalar_tac
        rw [heq14, List.take_of_length_le (by simp)] at hinv
        exact ⟨hcanon, hinv⟩
    · exact ⟨rfl, by decide, hc0, by simp⟩
  obtain ⟨out, hout, h1, h2⟩ := spec_result hSpec
  exact ⟨out, hout, h1, h2⟩

private theorem final_phase_abs (state0 : State16) (hc0 : CanonicalWords11 state0) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2
        { start := 0#usize, «end» := 4#usize } state0 = .ok out ∧
      CanonicalWords11 out ∧
      absState16 out =
        (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalFinal (K := M31E) r)).foldl
          R0P.poseidonFullRound (absState16 state0) := by
  let Inv : (core.ops.range.Range Usize × State16) → Prop := fun (r, st) =>
    r.end = 4#usize ∧ r.start.val ≤ 4 ∧ CanonicalWords11 st ∧
    absState16 st =
      ((List.ofFn (fun j : Fin 4 => R0P.poseidonExternalFinal (K := M31E) j)).take r.start.val).foldl
        R0P.poseidonFullRound (absState16 state0)
  have hSpec : AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2
      { start := 0#usize, «end» := 4#usize } state0 ⦃ fun out =>
        CanonicalWords11 out ∧
        absState16 out =
          (List.ofFn (fun j : Fin 4 => R0P.poseidonExternalFinal (K := M31E) j)).foldl
            R0P.poseidonFullRound (absState16 state0) ⦄ := by
    unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2
    apply loop.spec_decr_nat (fun s => 4 - s.1.start.val) Inv
    · rintro ⟨range, current⟩ ⟨hend, hbound, hcanon, hinv⟩
      unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2.body
      apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec (fun _ => rfl) (fun _ _ => rfl) range)
      rintro ⟨opt, next⟩ ⟨hnext, hendnext⟩
      have hend' : next.end = 4#usize := hendnext.trans hend
      by_cases hlt : range.start.val < range.end.val
      · rw [if_pos hlt] at hnext
        rcases hnext with ⟨rfl, hstart⟩
        have hkLt : range.start.val < 4 := by scalar_tac
        have hIdxC : Array.index_usize AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL range.start =
            .ok (arrayAt AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL ⟨range.start.val, hkLt⟩) :=
          array_index_at AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL range.start hkLt
        have hcc : CanonicalWords11 (arrayAt AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL ⟨range.start.val, hkLt⟩) :=
          final_constants _ (List.getElem_mem _)
        obtain ⟨st1, hst1, hc1, ha1⟩ := external_sbox_loop2_spec _ current hcc hcanon
        obtain ⟨st2, hst2, hc2, ha2⟩ := absState_external_linear_lazy st1 hc1
        dsimp only [Inv]
        refine (?_ : (do
          let constants ← Array.index_usize AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL range.start
          let state1 ← AspisX2.aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0 { start := 0#usize, «end» := 16#usize } current constants
          let state2 ← AspisX2.aspis_statement.poseidon2.external_linear_lazy state1
          Result.ok (ControlFlow.cont (next, state2))) ⦃ _ ⦄)
        simp only [hIdxC, hst1, hst2, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨hend', by omega, hc2, ?_⟩, by omega⟩
        rw [hstart, list_take_succ_ofFn _ range.start.val hkLt, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv, ha2]
        unfold R0P.poseidonFullRound
        congr 1; funext i
        rw [ha1 i]
        simp only [absState16, external_final_const_eq ⟨range.start.val, hkLt⟩ i]
      · rw [if_neg hlt] at hnext
        rcases hnext with ⟨rfl, _⟩
        refine (?_ : (Result.ok (ControlFlow.done current)) ⦃ _ ⦄)
        rw [spec_ok]
        have heq4 : range.start.val = 4 := by scalar_tac
        rw [heq4, List.take_of_length_le (by simp)] at hinv
        exact ⟨hcanon, hinv⟩
    · exact ⟨rfl, by decide, hc0, by simp⟩
  obtain ⟨out, hout, h1, h2⟩ := spec_result hSpec
  exact ⟨out, hout, h1, h2⟩

theorem absState_permute_optimized_untraced (state : State16) (hc : CanonicalWords11 state) :
    ∃ out : State16,
      AspisX2.aspis_statement.poseidon2.permute_optimized_untraced state = .ok out ∧
      CanonicalWords11 out ∧
      absState16 out = R0P.poseidonPermutation (absState16 state) := by
  obtain ⟨st1, hst1, hc1, ha1⟩ := absState_external_linear_lazy state hc
  obtain ⟨st2, hst2, hc2, ha2⟩ := initial_phase_abs st1 hc1
  obtain ⟨st3, hst3, hc3, ha3⟩ := internal_phase_abs st2 hc2
  obtain ⟨st4, hst4, hc4, ha4⟩ := final_phase_abs st3 hc3
  have hLen0 : Slice.len (Array.to_slice AspisX2.aspis_statement.poseidon2.EXTERNAL_INITIAL) = 4#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, Array.property]
  have hLen1 : Slice.len (Array.to_slice AspisX2.aspis_statement.poseidon2.INTERNAL) = 14#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, Array.property]
  have hLen2 : Slice.len (Array.to_slice AspisX2.aspis_statement.poseidon2.EXTERNAL_FINAL) = 4#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.to_slice, Slice.from_val, Array.property]
  refine ⟨st4, ?_, hc4, ?_⟩
  · unfold AspisX2.aspis_statement.poseidon2.permute_optimized_untraced
    simp only [Aeneas.Std.lift, bind_ok, hst1, hLen0, hst2, hLen1, hst3, hLen2, hst4]
  · unfold R0P.poseidonPermutation
    simpa only [ha3, ha2, ha1] using ha4

/-! ## 4. Exact Pool Compression ↔ `R0P.nodeCompress` Bridge -/

theorem absDigest_poolCompress_eq_nodeCompress (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    absDigest (poolCompress left right) = R0P.nodeCompress (absDigest left) (absDigest right) := by
  obtain ⟨hPar, _⟩ := poolCompress_spec left right hl hr
  have hTweak : (AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK).val < 2147483647 := by
    unfold AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK; decide
  obtain ⟨r7t, hr7t, hcr7t, har7t⟩ := absM31_add (at8 right 7)
    AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    (canon_of_canonicalWords11 right hr ⟨7, by decide⟩) hTweak
  let stIn : State16 := Array.make 16#usize
    [at8 left 0, at8 left 1, at8 left 2, at8 left 3,
     at8 left 4, at8 left 5, at8 left 6, at8 left 7,
     at8 right 0, at8 right 1, at8 right 2, at8 right 3,
     at8 right 4, at8 right 5, at8 right 6, r7t]
  have hcIn : CanonicalWords11 stIn := by
    intro x hx
    simp only [stIn, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact canon_of_canonicalWords11 left hl ⟨0, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨1, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨2, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨3, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨4, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨5, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨6, by decide⟩
    · exact canon_of_canonicalWords11 left hl ⟨7, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨0, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨1, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨2, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨3, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨4, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨5, by decide⟩
    · exact canon_of_canonicalWords11 right hr ⟨6, by decide⟩
    · exact hcr7t
  obtain ⟨stOut, hPerm, _, hPermAbs⟩ := absState_permute_optimized_untraced stIn hcIn
  have hRun : AspisX2.aspis_statement.pool_v1.format.pool_v1_tree_parent left right =
      .ok (Array.make 8#usize
        [at16 stOut 0, at16 stOut 1, at16 stOut 2, at16 stOut 3,
         at16 stOut 4, at16 stOut 5, at16 stOut 6, at16 stOut 7]) := by
    have hr7 : r7t = AspisRefine.PoolHash3.modWord3
        ((at8 right 7).val + (AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK).val) := by
      have hadd := AspisRefine.PoolHash3.add_returns3 (at8 right 7)
        AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        (canon_of_canonicalWords11 right hr ⟨7, by decide⟩) hTweak
      exact Result.ok_injective (hr7t.symm.trans hadd)
    have hEq : AspisRefine.PoolHash3.compressionInput3 left right = stIn := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · simp [AspisRefine.PoolHash3.compressionInput3, stIn]
      · intro j hj1 hj2
        have hj16 : j < 16 := by simpa [stIn] using hj2
        have hlenL : left.val.length = 8 := by simpa using left.property
        have hlenR : right.val.length = 8 := by simpa using right.property
        interval_cases j <;>
          simp [AspisRefine.PoolHash3.compressionInput3, stIn, AspisRefine.PoolHash3.index3,
            Array.set_val_eq, List.getElem_set, List.getElem_append, hlenL, hlenR, at8, arrayAt, hr7]
    exact AspisRefine.PoolHash3.compression_from_cell3 left right stOut hl hr (by rw [hEq]; exact hPerm)
  have hEqPool : poolCompress left right = Array.make 8#usize
      [at16 stOut 0, at16 stOut 1, at16 stOut 2, at16 stOut 3,
       at16 stOut 4, at16 stOut 5, at16 stOut 6, at16 stOut 7] :=
    Result.ok_injective (hPar.symm.trans hRun)
  have hInEq : absState16 stIn = (fun l : Fin 16 =>
      if h : l.val < 8 then absDigest left ⟨l.val, h⟩
      else if l.val = 15 then absDigest right 7 - (1051521018 : M31E)
      else absDigest right ⟨l.val - 8, by omega⟩) := by
    funext l
    fin_cases l
    all_goals first
      | rfl
      | (change absM31 r7t = absM31 (at8 right 7) - (1051521018 : M31E)
         rw [har7t]
         have hT : absM31 AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK =
             -(1051521018 : M31E) := by
           unfold AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK absM31
           have hsum : (0x4153_1005 : Nat) + 1051521018 = 2147483647 := by decide
           have hP0 : ((2147483647 : Nat) : M31E) = 0 := by
             change ((AspisV8R15.ExactTowerBase.P : Nat) : M31E) = 0; exact ZMod.natCast_self _
           have hc : ((0x4153_1005 : Nat) : M31E) + ((1051521018 : Nat) : M31E) = 0 := by
             rw [← Nat.cast_add, hsum, hP0]
           exact eq_neg_of_add_eq_zero_left hc
         rw [hT, sub_eq_add_neg])
  funext i
  rw [hEqPool]
  have hOutAt : absDigest (Array.make 8#usize
      [at16 stOut 0, at16 stOut 1, at16 stOut 2, at16 stOut 3,
       at16 stOut 4, at16 stOut 5, at16 stOut 6, at16 stOut 7]) i =
      absState16 stOut ⟨i.val, by omega⟩ := by
    fin_cases i <;> rfl
  rw [hOutAt, hPermAbs, hInEq]
  rfl

/-! ## 5. Empty-Root Table Bridges (`chain3` ↔ `R0P.emptyRootsNat` ↔ `AspisX1.empty_root`) -/

theorem absDigest_emptyNode_eq_frozenEmpty (level : Fin 21) :
    absDigest (emptyNode poolCompress poolEmptyLeaf level.val) =
      AspisR1.AppendNode.frozenEmpty (K := M31E) level := by
  rw [emptyNode_pool_eq_chain3 level.val (by omega)]
  funext i
  unfold AspisR1.AppendNode.frozenEmpty R0P.emptyRootsNat absDigest arrayAt absM31
  fin_cases level <;>
    first
    | (rw [chain_at_01_3]; fin_cases i <;> rfl)
    | (rw [chain_at_02_3]; fin_cases i <;> rfl)
    | (rw [chain_at_03_3]; fin_cases i <;> rfl)
    | (rw [chain_at_04_3]; fin_cases i <;> rfl)
    | (rw [chain_at_05_3]; fin_cases i <;> rfl)
    | (rw [chain_at_06_3]; fin_cases i <;> rfl)
    | (rw [chain_at_07_3]; fin_cases i <;> rfl)
    | (rw [chain_at_08_3]; fin_cases i <;> rfl)
    | (rw [chain_at_09_3]; fin_cases i <;> rfl)
    | (rw [chain_at_10_3]; fin_cases i <;> rfl)
    | (rw [chain_at_11_3]; fin_cases i <;> rfl)
    | (rw [chain_at_12_3]; fin_cases i <;> rfl)
    | (rw [chain_at_13_3]; fin_cases i <;> rfl)
    | (rw [chain_at_14_3]; fin_cases i <;> rfl)
    | (rw [chain_at_15_3]; fin_cases i <;> rfl)
    | (rw [chain_at_16_3]; fin_cases i <;> rfl)
    | (rw [chain_at_17_3]; fin_cases i <;> rfl)
    | (rw [chain_at_18_3]; fin_cases i <;> rfl)
    | (rw [chain_at_19_3]; fin_cases i <;> rfl)
    | (rw [chain_at_20_3]; fin_cases i <;> rfl)
    | (rw [chain_at_21_3]; fin_cases i <;> rfl)

theorem empty_root_x1_eq_emptyNode (level : Fin 20) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root
      (Usize.ofNatCore level.val (by scalar_tac)) =
    .ok (emptyNode poolCompress poolEmptyLeaf level.val) := by
  set levU : Usize := Usize.ofNatCore level.val (by scalar_tac)
  have hlt : levU.val < 21 := by change level.val < 21; omega
  have hSem := AspisRefine.Semantic.SemBFact_empty_root levU
  rw [dif_pos hlt] at hSem
  obtain ⟨out, hout, hcan, hvals⟩ := hSem
  rw [hout]
  congr 1
  have hcOut : CanonicalWords11 out := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj8 : j < 8 := by simpa [out.property] using hj
    exact hcan ⟨j, hj8⟩
  have hcEmpty : CanonicalWords11 (emptyNode poolCompress poolEmptyLeaf level.val) := by
    rw [emptyNode_pool_eq_chain3 level.val (by omega)]
    exact chain_canonical3 (level.val + 1) (by omega)
  apply absDigest_injective_of_canonical out _ hcOut hcEmpty
  rw [absDigest_emptyNode_eq_frozenEmpty ⟨level.val, by omega⟩]
  funext j
  unfold absDigest absM31 AspisR1.AppendNode.frozenEmpty
  have hv := hvals j
  change ((arrayAt out ⟨j.val, by scalar_tac⟩).val : M31E) = _
  rw [hv]
  rfl

/-! ## 6. Bitwise Carry / Shift Correspondence & `appendPathPrefix` Bridge -/

theorem bitAt_false_iff_shift_and_zero (n level : Nat) :
    bitAt n level = false ↔ ((n >>> level) &&& 1) = 0 := by
  rw [bitAt_eq_mod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ level) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / 2 ^ level) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    simp

theorem bitAt_false_iff_digestBitZero (pub : R0P.Public M31E) (level : Fin 20) :
    bitAt pub.nextPairIndex level.val = false ↔ R0P.digestBitZero pub level :=
  bitAt_false_iff_shift_and_zero pub.nextPairIndex level.val

private theorem carryLevel_go_eq_trailingOnes (d n k : Nat) (hk : k ≤ d) :
    carryLevel.go d n k = k + R0P.digestTrailingOnes (d - k) (n >>> k) := by
  induction hrem : d - k generalizing k with
  | zero =>
    have hkeq : k = d := by omega
    subst hkeq
    unfold carryLevel.go R0P.digestTrailingOnes
    simp
  | succ rem ih =>
    have hklt : k < d := by omega
    unfold carryLevel.go R0P.digestTrailingOnes
    rw [dif_pos hklt]
    by_cases hb : bitAt n k = true
    · have hnz : ¬ ((n >>> k) &&& 1) = 0 := by
        intro hz
        have hf := (bitAt_false_iff_shift_and_zero n k).mpr hz
        rw [hb] at hf; cases hf
      rw [if_pos hb, if_neg hnz]
      have hshr : (n >>> k) >>> 1 = n >>> (k + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hshr, ih (k + 1) (by omega) (by omega)]
      omega
    · have hf : bitAt n k = false := by cases h : bitAt n k <;> simp_all
      have hz : ((n >>> k) &&& 1) = 0 := (bitAt_false_iff_shift_and_zero n k).mp hf
      rw [if_neg hb, if_pos hz]
      omega

theorem carryLevel_eq_digestCarry (n : Nat) :
    carryLevel 20 n = R0P.digestCarry n := by
  unfold carryLevel R0P.digestCarry
  simpa using carryLevel_go_eq_trailingOnes 20 n 0 (by omega)

theorem appendPathPrefix_canonical (n : Nat) (f : Frontier12) (pair : Digest12)
    (hf : CanonicalNodes12 f) (hp : CanonicalWords11 pair) :
    ∀ k ≤ 20, CanonicalWords11 (appendPathPrefix poolCompress poolEmptyLeaf n (frontierAt f) pair k) := by
  intro k hk
  induction k with
  | zero => exact hp
  | succ k ih =>
    have hk20 : k < 20 := by omega
    unfold appendPathPrefix
    rw [dif_pos hk20]
    unfold appendStep
    split_ifs
    · have hfl : CanonicalWords11 (frontierAt f ⟨k, hk20⟩) := hf _ (List.getElem_mem _)
      exact (poolCompress_spec _ _ hfl (ih (by omega))).2
    · have hem : CanonicalWords11 (emptyNode poolCompress poolEmptyLeaf k) := by
        rw [emptyNode_pool_eq_chain3 k (by omega)]
        exact chain_canonical3 (k + 1) (by omega)
      exact (poolCompress_spec _ _ (ih (by omega)) hem).2

theorem absDigest_appendPathPrefix_eq_pathPrefix
    (n : Nat) (pub : R0P.Public M31E) (f : Frontier12) (pair : Digest12)
    (hIdx : pub.nextPairIndex = n)
    (hFront : pub.snapshotFrontier = absFrontier f)
    (hf : CanonicalNodes12 f) (hp : CanonicalWords11 pair) :
    ∀ k ≤ 20,
      absDigest (appendPathPrefix poolCompress poolEmptyLeaf n (frontierAt f) pair k) =
        AspisR1.AppendPath.pathPrefix pub (absDigest pair) k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk20 : k < 20 := by omega
    unfold appendPathPrefix AspisR1.AppendPath.pathPrefix
    rw [dif_pos hk20, dif_pos hk20]
    unfold appendStep AspisR1.AppendPath.step
    have hcCur : CanonicalWords11 (appendPathPrefix poolCompress poolEmptyLeaf n (frontierAt f) pair k) :=
      appendPathPrefix_canonical n f pair hf hp k (by omega)
    have hBit : bitAt n k = false ↔ R0P.digestBitZero pub ⟨k, hk20⟩ := by
      rw [← hIdx]; exact bitAt_false_iff_digestBitZero pub ⟨k, hk20⟩
    by_cases hb : bitAt n k = true
    · have hnz : ¬ R0P.digestBitZero pub ⟨k, hk20⟩ := by
        intro hz; have hf0 := hBit.mpr hz; rw [hb] at hf0; cases hf0
      rw [if_pos hb, if_neg hnz]
      have hfl : CanonicalWords11 (frontierAt f ⟨k, hk20⟩) := hf _ (List.getElem_mem _)
      rw [absDigest_poolCompress_eq_nodeCompress _ _ hfl hcCur, ih (by omega), hFront]
      rfl
    · have hf0 : bitAt n k = false := by cases h : bitAt n k <;> simp_all
      have hz : R0P.digestBitZero pub ⟨k, hk20⟩ := hBit.mp hf0
      rw [if_neg hb, if_pos hz]
      have hem : CanonicalWords11 (emptyNode poolCompress poolEmptyLeaf k) := by
        rw [emptyNode_pool_eq_chain3 k (by omega)]
        exact chain_canonical3 (k + 1) (by omega)
      rw [absDigest_poolCompress_eq_nodeCompress _ _ hcCur hem, ih (by omega)]
      have hEm := absDigest_emptyNode_eq_frozenEmpty ⟨k, by omega⟩
      simpa using congrArg (R0P.nodeCompress _) hEm

#print axioms absDigest_injective_of_canonical
#print axioms absState_permute_optimized_untraced
#print axioms absDigest_poolCompress_eq_nodeCompress
#print axioms absDigest_emptyNode_eq_frozenEmpty
#print axioms empty_root_x1_eq_emptyNode
#print axioms carryLevel_eq_digestCarry
#print axioms absDigest_appendPathPrefix_eq_pathPrefix

end AspisE2E.PoseidonBridge
end
