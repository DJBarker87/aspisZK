import PlatformWord
import CpVerifMain
import CpLinkPackRounds
import AspisDigHweights
import AspisFinalEquality
import AspisFinalQueryModel
import AspisWeightsMle
import AspisWeightsLibraFactor
import AspisWeightsInactiveGroups

/-!
# CpAlign Stage 24 Weights & Vector Refinement (`CpAlignStage24Weights`)

Refines the three 64-element Stage-D vector producers of `ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors`:

1. **Boolean-point `eqw` & `foldAll` (`boolArr6`)**:
   Evaluates `AspisFuture.StageD.eqw` and `foldAll` at the 64 Boolean basis vectors
   `r(j) ∈ {0, 1}^6`, giving `eqw id (boolArr6 j) k = δ_{k, j}` and
   `foldAll eK (boolArr6 j) v 0 = v j`.
2. **`f` vector (`pa_final_sumcheck_vectors_loop0_refines`)**:
   Refines `final_sumcheck_vectors_loop0` on any `finalMessageCanonical` 2048-byte slice,
   returning a 64-element canonical `Vec WideExact` with `absEW f[j] = finalMessageModel s j`.
3. **`relation` vector (`pa_final_sumcheck_vectors_loop1_refines`)**:
   Refines `weights.Weights.dual_raw` (for all 7 `kind : Fin 7`: inactive, 3 point rows,
   Libra, and 2 circle rows) and `final_sumcheck_vectors_loop1`, proving that at `boolArr6 j`,
   each `dual_raw` term equals `weightsComputedParts ... eq_j digits_j kind`, so by
   `Join.WeightsEndpoint`, `absEW relation[j] = AspisAcceptance.natVec (AspisAcceptance.relW d) j`.
4. **`query` vector (`pa_accumulate_weights_finish_refines`)**:
   Refines `Accumulator.new .S2`, `BatchedWeights.new`, `accumulate_weights`, and
   `BatchedWeights.finish` (using `SmallTryReserveOkPA` + `PATryReserveExactContents`),
   returning a 64-element canonical `Vec QM31` with
   `eK (absKQ query[j]) = qweight eK (absQM31 p.rho) (AspisAcceptance.basisE eK q22) j`
   (via `final_query_weight_model` at `boolArr6 j`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisFuture.StageD
open AspisRefine AspisRefine.Relation
open PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.S8
open CpLink CpLink.VerifyBridge CpVerif CpVerif.Reverse

attribute [local irreducible] AspisR1.RoundPairing.quarter

def mkUsize (n : Nat) (h : n < 2 ^ 32) : Usize :=
  Usize.ofNatCore n (by
    rcases System.Platform.numBits_eq with hnb | hnb <;> simp [UScalarTy.numBits, hnb] <;> omega)

@[local simp] theorem mkUsize_val (n : Nat) (h : n < 2 ^ 32) : (mkUsize n h).val = n :=
  UScalar.ofNatCore_val_eq _

theorem usize_div_ok (a b : Usize) (ha : a.val < 2 ^ 32) (hb : b.val ≠ 0) :
    a / b = ok (mkUsize (a.val / b.val) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  change UScalar.div a b = _
  unfold UScalar.div
  split_ifs with h0
  · refine congrArg ok (UScalar.eq_of_val_eq ?_)
    rw [mkUsize_val]; change (a.bv / b.bv).toNat = a.bv.toNat / b.bv.toNat
    exact BitVec.toNat_udiv
  · simp only [bne_iff_ne, ne_eq, not_not] at h0
    have hv : b.bv.toNat = 0 := by
      have := congrArg BitVec.toNat h0; simpa using this
    exact absurd hv hb

theorem usize_rem_ok (a b : Usize) (ha : a.val < 2 ^ 32) (hb : b.val ≠ 0) :
    a % b = ok (mkUsize (a.val % b.val) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)) := by
  change UScalar.rem a b = _
  unfold UScalar.rem
  split_ifs with h0
  · refine congrArg ok (UScalar.eq_of_val_eq ?_)
    rw [mkUsize_val]; change (a.bv % b.bv).toNat = a.bv.toNat % b.bv.toNat
    exact BitVec.toNat_umod
  · simp only [bne_iff_ne, ne_eq, not_not] at h0
    exact absurd h0 hb

theorem usize_sub_val (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hlt : a.val < UScalar.size .Usize := by
    have := a.hBounds; simp [UScalar.size_def, UScalar.max_def] at *; omega
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem array_index_usize_ok {α : Type _} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (arrayAt a ⟨i.val, hi⟩) := by
  unfold Array.index_usize arrayAt
  have hlen : i.val < a.val.length := by simp [hi]
  have hget : a[i]? = some (a.val[i.val]'hlen) := by
    change a.val[i.val]? = some (a.val[i.val]'hlen)
    exact List.getElem?_eq_getElem hlen
  rw [hget]

theorem range_next_some (a b : Usize) (hab : a.val < b.val) (hb : b.val < 2 ^ 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      ok (some a, { start := mkUsize (a.val + 1) (by omega), «end» := b }) := by
  have hspec := core.iter.range.IteratorRange.next_Usize_some_spec
    ({ start := a, «end» := b } : core.ops.range.Range Usize) (by change a.val < b.val; exact hab)
  obtain ⟨⟨opt, r'⟩, hr, hopt, hr's, hr'e⟩ := CpLink.VerifyBridge.wp_to_ok_l hspec
  subst hopt
  rw [hr]; congr 1; congr 1
  cases r'
  simp only [core.ops.range.Range.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq (by simp [hr's]), hr'e⟩

theorem range_next_none (a b : Usize) (hab : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      ok (none, { start := a, «end» := b }) := by
  have hspec := core.iter.range.IteratorRange.next_Usize_none_spec
    ({ start := a, «end» := b } : core.ops.range.Range Usize) (by change a.val ≥ b.val; omega)
  obtain ⟨⟨opt, r'⟩, hr, hopt, hr'⟩ := CpLink.VerifyBridge.wp_to_ok_l hspec
  subst hopt; subst hr'
  exact hr

private theorem arrayAt_mapArray {α β : Type _} {N : Usize}
    (f : α → β) (a : Array α N) (k : Fin N.val) :
    arrayAt (mapArray f a) k = f (arrayAt a k) := by
  unfold arrayAt mapArray
  have hlen : k.val < a.val.length := by simp [k.isLt]
  have hmlen : k.val < (mapListN f a.list).toList.length := by
    rw [mapListN_toList, List.length_map]; exact hlen
  change (mapListN f a.list).toList[k.val]'hmlen = f (a.val[k.val]'hlen)
  simp only [mapListN_toList, List.getElem_map]; rfl

private theorem canonWide_of_tr (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : AspisRefine.CanonE (trWideExact w)) : CanonWide w := h

private theorem pa_variant_s2_ne_d :
    ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      ProverAspis.transport.Variant.S2 ProverAspis.transport.Variant.D = ok false := by
  unfold ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
  simp only [ProverAspis.transport.Variant.read_discriminant]
  congr 1
  rw [decide_eq_false_iff_not]
  intro h
  have hv := congrArg IScalar.val h
  norm_num at hv

private theorem vec_push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 32 - 1) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hle : v.val.length + 1 ≤ U32.max := by scalar_tac
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp [hle]
  unfold alloc.vec.Vec.push; dsimp only; rw [dite_eq_left hcond]
  exact ⟨_, rfl, by simp [alloc.vec.Vec.from_val, List.concat_eq_append]⟩

theorem u64_wrapping_shr_val (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  unfold U64.wrapping_shr UScalar.wrapping_shr
  have hmod : s.bv.toNat % 64 = s.bv.toNat := Nat.mod_eq_of_lt hs
  change (x.bv >>> (s.bv.toNat % 64)).toNat = x.bv.toNat / 2 ^ s.bv.toNat
  rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem usize_wrapping_shr_val (x : Usize) (s : U32) (hs : s.val < 32) :
    (Usize.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  unfold Usize.wrapping_shr UScalar.wrapping_shr
  have hlt : s.bv.toNat < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
  have hmod : s.bv.toNat % UScalarTy.Usize.numBits = s.bv.toNat := Nat.mod_eq_of_lt hlt
  change (x.bv >>> (s.bv.toNat % UScalarTy.Usize.numBits)).toNat = x.bv.toNat / 2 ^ s.bv.toNat
  rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem usize_wrapping_shl_val (x : Usize) (s : U32) (hs : s.val < 32)
    (hlt_mul : x.val * 2 ^ s.val < 2 ^ 32) :
    (Usize.wrapping_shl x s).val = x.val * 2 ^ s.val := by
  unfold Usize.wrapping_shl UScalar.wrapping_shl
  have hlt : s.bv.toNat < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
  have hmod : s.bv.toNat % UScalarTy.Usize.numBits = s.bv.toNat := Nat.mod_eq_of_lt hlt
  have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  change (x.bv <<< (s.bv.toNat % UScalarTy.Usize.numBits)).toNat = x.val * 2 ^ s.val
  rw [hmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.val * 2 ^ s.val) % 2 ^ UScalarTy.Usize.numBits = x.val * 2 ^ s.val
  exact Nat.mod_eq_of_lt (by omega)

theorem absKQ_eq_absQM31_tr (q : ProverAspis.aspis_core.field.QM31) :
    absKQ q = AspisRefine.absQM31 (trQM31 q) := by
  rw [absQM31_tr]; rfl

theorem pa_m31_one_canon : PVQM31.CanonM31 ProverAspis.aspis_core.field.M31.ONE := by
  unfold PVQM31.CanonM31 ProverAspis.aspis_core.field.M31.ONE; decide

theorem pa_qm31_one_canon : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ONE := by
  unfold PVQM31.CanonQM31 PVQM31.CanonCM31 PVQM31.CanonM31 ProverAspis.aspis_core.field.QM31.ONE
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem pa_qm31_zero_canon : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ZERO := by
  unfold PVQM31.CanonQM31 PVQM31.CanonCM31 PVQM31.CanonM31 ProverAspis.aspis_core.field.QM31.ZERO
  exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem qm31Exact_ext {a b : QM31Exact}
    (h0 : a.re.re = b.re.re) (h1 : a.re.im = b.re.im)
    (h2 : a.im.re = b.im.re) (h3 : a.im.im = b.im.im) : a = b := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

theorem pa_qm31_one_abs : absKQ ProverAspis.aspis_core.field.QM31.ONE = 1 := by
  rw [absKQ_eq_absQM31_tr]
  have h : trQM31 ProverAspis.aspis_core.field.QM31.ONE = AspisX1.aspis_core.field.QM31.ONE := by
    simp [trQM31, trCM31, ProverAspis.aspis_core.field.QM31.ONE, ProverAspis.aspis_core.field.CM31.ONE,
      ProverAspis.aspis_core.field.CM31.ZERO, ProverAspis.aspis_core.field.M31.ONE,
      ProverAspis.aspis_core.field.M31.ZERO, AspisX1.aspis_core.field.QM31.ONE,
      AspisX1.aspis_core.field.CM31.ONE, AspisX1.aspis_core.field.CM31.ZERO,
      AspisX1.aspis_core.field.M31.ONE, AspisX1.aspis_core.field.M31.ZERO]
  rw [h]; exact AspisRefine.absQM31_one

theorem pa_qm31_zero_abs : absKQ ProverAspis.aspis_core.field.QM31.ZERO = 0 := by
  rw [absKQ_eq_absQM31_tr]
  have h : trQM31 ProverAspis.aspis_core.field.QM31.ZERO = AspisX1.aspis_core.field.QM31.ZERO := by
    simp [trQM31, trCM31, ProverAspis.aspis_core.field.QM31.ZERO, ProverAspis.aspis_core.field.CM31.ZERO,
      ProverAspis.aspis_core.field.M31.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
      AspisX1.aspis_core.field.CM31.ZERO, AspisX1.aspis_core.field.M31.ZERO]
  rw [h]; exact AspisRefine.absQM31_zero

private theorem pa_wide_zero_canon : CanonWide ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold CanonWide ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO
  exact ⟨pa_qm31_zero_canon, pa_qm31_zero_canon⟩

private theorem pa_wide_zero_abs : absEW ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO = 0 := by
  rw [← absE_trWideExact]
  have h : trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO =
      AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    simp [trWideExact, trQM31, trCM31, ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO,
      ProverAspis.aspis_core.field.QM31.ZERO,
      AspisX1.aspis_core.field.wide_exact.WideExact.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
      AspisX1.aspis_core.field.CM31.ZERO, AspisX1.aspis_core.field.M31.ZERO]
  rw [h]; exact AspisRefine.absE_zero

theorem qm31_mul_algebraMap_m31 (q : QM31Exact) (m : M31Exact) :
    q * algebraMap M31Exact QM31Exact m =
      ⟨⟨q.re.re * m, q.re.im * m⟩, ⟨q.im.re * m, q.im.im * m⟩⟩ := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have h1 : algebraMap M31Exact QM31Exact m = ⟨⟨m, 0⟩, ⟨0, 0⟩⟩ := rfl
  rw [h1]
  apply qm31Exact_ext <;>
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]

/-! ## 1. Boolean-Point `eqw` & `foldAll` Helpers -/

/-- Canonical `AspisX1` `QM31` element representing bit `b` of `j < 64` (`0` or `1`). -/
def boolQM31X1 (b : Bool) : AspisX1.aspis_core.field.QM31 :=
  if b then AspisX1.aspis_core.field.QM31.ONE else AspisX1.aspis_core.field.QM31.ZERO

/-- 6-element canonical `AspisX1` `QM31` array encoding the 6 bits of `j : Fin 64` (LSB first). -/
def boolArr6 (j : Fin 64) : Array AspisX1.aspis_core.field.QM31 6#usize :=
  Array.make 6#usize [
    boolQM31X1 (j.val.testBit 0),
    boolQM31X1 (j.val.testBit 1),
    boolQM31X1 (j.val.testBit 2),
    boolQM31X1 (j.val.testBit 3),
    boolQM31X1 (j.val.testBit 4),
    boolQM31X1 (j.val.testBit 5)
  ]

theorem boolQM31X1_canon (b : Bool) : AspisRefine.CanonQM31 (boolQM31X1 b) := by
  cases b
  · exact AspisRefine.qm31_zero_canon
  · exact AspisRefine.qm31_one_canon

theorem boolQM31X1_abs (b : Bool) :
    AspisRefine.absQM31 (boolQM31X1 b) = if b then (1 : QM31Exact) else 0 := by
  cases b
  · simpa [boolQM31X1] using AspisRefine.absQM31_zero
  · simpa [boolQM31X1] using AspisRefine.absQM31_one

theorem boolArr6_canon (j : Fin 64) :
    ∀ k : Fin 6, AspisRefine.CanonQM31 ((boolArr6 j).val.getD k.val AspisX1.aspis_core.field.QM31.ZERO) := by
  intro k
  fin_cases k <;> exact boolQM31X1_canon _

theorem boolArr6_mem_canon (j : Fin 64) :
    ∀ x ∈ (boolArr6 j).val, AspisRefine.CanonQM31 x := by
  intro x hx
  have hval : (boolArr6 j).val =
      [boolQM31X1 (j.val.testBit 0), boolQM31X1 (j.val.testBit 1),
       boolQM31X1 (j.val.testBit 2), boolQM31X1 (j.val.testBit 3),
       boolQM31X1 (j.val.testBit 4), boolQM31X1 (j.val.testBit 5)] := rfl
  rw [hval] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact boolQM31X1_canon _

private theorem boolArr6_get (j : Fin 64) (k : Fin 6) :
    (boolArr6 j).val.getD k.val AspisX1.aspis_core.field.QM31.ZERO = boolQM31X1 (j.val.testBit k.val) := by
  fin_cases k <;> rfl

theorem eqw_bool_bits (n : Nat) :
    ∀ (j k : Nat), j < 2 ^ n → k < 2 ^ n →
      eqw (RingHom.id QM31Exact)
        (List.ofFn (fun b : Fin n => if j.testBit b.val then (1 : QM31Exact) else 0)) k =
      if k = j then (1 : QM31Exact) else 0 := by
  induction n with
  | zero =>
    intro j k hj hk
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hj0; subst hk0
    simp [eqw]
  | succ m ih =>
    intro j k hj hk
    have hof : List.ofFn (fun b : Fin (m + 1) => if j.testBit b.val then (1 : QM31Exact) else 0) =
        (if j.testBit 0 then (1 : QM31Exact) else 0) ::
          List.ofFn (fun b : Fin m => if (j / 2).testBit b.val then (1 : QM31Exact) else 0) := by
      rw [List.ofFn_succ]
      congr 1; apply congrArg List.ofFn; funext b
      simp only [Fin.val_succ, show j / 2 = j / 2 ^ 1 by simp, Nat.testBit_div_two_pow, Nat.add_comm]
    rw [hof, eqw]
    have hih := ih (j / 2) (k / 2) (by omega) (by omega)
    rw [hih]
    have htb0 : j.testBit 0 = decide (j % 2 = 1) := by
      simp [Nat.testBit_zero, Nat.mod_two_of_bodd]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hmod : k % 2 = 1
      · simp [htb0, hmod]
      · simp [htb0, hmod]
    · rw [ite_eq_right hkj]
      by_cases hdiv : k / 2 = j / 2
      · have hmod_ne : k % 2 ≠ j % 2 := by omega
        rw [ite_eq_left hdiv]
        by_cases hk1 : k % 2 = 1
        · have hj0 : j % 2 = 0 := by omega
          simp [htb0, hk1, hj0]
        · have hj1 : j % 2 = 1 := by omega
          simp [htb0, hk1, hj1]
      · rw [ite_eq_right hdiv, mul_zero]

theorem boolArr6_map_abs (j : Fin 64) :
    (boolArr6 j).val.map AspisRefine.absQM31 =
      List.ofFn (fun b : Fin 6 => if j.val.testBit b.val then (1 : QM31Exact) else 0) := by
  have hval : (boolArr6 j).val =
      [boolQM31X1 (j.val.testBit 0), boolQM31X1 (j.val.testBit 1),
       boolQM31X1 (j.val.testBit 2), boolQM31X1 (j.val.testBit 3),
       boolQM31X1 (j.val.testBit 4), boolQM31X1 (j.val.testBit 5)] := rfl
  rw [hval]
  simp only [List.map_cons, List.map_nil, boolQM31X1_abs,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]

theorem eqw_boolArr6 (j k : Fin 64) :
    eqw (RingHom.id QM31Exact) ((boolArr6 j).val.map AspisRefine.absQM31) k.val =
      if k = j then (1 : QM31Exact) else 0 := by
  rw [boolArr6_map_abs, eqw_bool_bits 6 j.val k.val j.isLt k.isLt]
  simp [Fin.ext_iff]

theorem eqw_boolArr6_digit (j : Fin 64) (d : Fin 3) (m : Fin 4) :
    eqw (RingHom.id QM31Exact)
      [AspisRefine.absQM31 (finalChallengeAt (boolArr6 j) (2 * d.val)),
       AspisRefine.absQM31 (finalChallengeAt (boolArr6 j) (2 * d.val + 1))] m.val =
    if m.val = (j.val / 4 ^ d.val) % 4 then (1 : QM31Exact) else 0 := by
  have hd0 : finalChallengeAt (boolArr6 j) (2 * d.val) = boolQM31X1 (j.val.testBit (2 * d.val)) :=
    boolArr6_get j ⟨2 * d.val, by omega⟩
  have hd1 : finalChallengeAt (boolArr6 j) (2 * d.val + 1) = boolQM31X1 (j.val.testBit (2 * d.val + 1)) :=
    boolArr6_get j ⟨2 * d.val + 1, by omega⟩
  rw [hd0, hd1, boolQM31X1_abs, boolQM31X1_abs]
  have h1 : j.val.testBit (2 * d.val) = ((j.val / 4 ^ d.val) % 4).testBit 0 := by
    have : 4 ^ d.val = 2 ^ (2 * d.val) := by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    rw [this, show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_mod_two_pow]
    simp only [show (0 : Nat) < 2 by decide, decide_true, Bool.true_and, Nat.testBit_zero,
      Nat.mod_two_of_bodd]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    cases h : Nat.bodd (j.val / 2 ^ (2 * d.val)) <;>
      simp [Nat.mod_two_of_bodd, h]
  have h2 : j.val.testBit (2 * d.val + 1) = ((j.val / 4 ^ d.val) % 4).testBit 1 := by
    have : 4 ^ d.val = 2 ^ (2 * d.val) := by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    rw [this, show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_mod_two_pow]
    simp only [show (1 : Nat) < 2 by decide, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  rw [h1, h2]
  have hlist :
      [if ((j.val / 4 ^ d.val) % 4).testBit 0 then (1 : QM31Exact) else 0,
       if ((j.val / 4 ^ d.val) % 4).testBit 1 then (1 : QM31Exact) else 0] =
      List.ofFn (fun b : Fin 2 => if ((j.val / 4 ^ d.val) % 4).testBit b.val then (1 : QM31Exact) else 0) := by
    simp [List.ofFn_succ, List.ofFn_zero]
  rw [hlist]
  exact eqw_bool_bits 2 ((j.val / 4 ^ d.val) % 4) m.val (Nat.mod_lt _ (by decide)) m.isLt

theorem foldAll_boolArr6 (j : Fin 64) (v : Nat → AspisWideTower.WideExact) :
    foldAll AspisR1.LiteralOpeningView.eK ((boolArr6 j).val.map AspisRefine.absQM31) v 0 = v j.val := by
  have hlen : ((boolArr6 j).val.map AspisRefine.absQM31).length = 6 := by simp [boolArr6]
  rw [foldAll_zero_eq_sum AspisR1.LiteralOpeningView.eK _ v, hlen]
  rw [show (2 ^ 6 : Nat) = 64 by decide, ← Fin.sum_univ_eq_sum_range]
  have heqw : ∀ k : Fin 64,
      eqw AspisR1.LiteralOpeningView.eK ((boolArr6 j).val.map AspisRefine.absQM31) k.val =
      if k = j then (1 : AspisWideTower.WideExact) else 0 := by
    intro k
    have hmap := AspisRefine.final_eqw_map AspisR1.LiteralOpeningView.eK
      ((boolArr6 j).val.map AspisRefine.absQM31) k.val
    rw [← hmap, eqw_boolArr6 j k]
    split_ifs <;> simp
  simp only [heqw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## 2. Small `Usize` & Loop Helpers -/

theorem usize_add1_val (j : Usize) (hj : j.val < 64) :
    (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
    have := PlatformWord.uscalar_usize_max_ge
    simp only [UScalar.size_def, UScalar.max_def] at *; omega
  rw [show (1#usize : Usize).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem usize_add1_val_lt (j : Usize) (hj : j.val < 1024) :
    (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
    have := PlatformWord.uscalar_usize_max_ge
    simp only [UScalar.size_def, UScalar.max_def] at *; omega
  rw [show (1#usize : Usize).val = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem pa_weights_field_of_canonical (bytes : Slice U8) (j : Usize)
    (hj : j.val < 64) (hc : finalMessageCanonical bytes) :
    ∃ w : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.weights.field bytes j = ok w ∧
      CanonWide w ∧
      absEW w = finalMessageModel bytes j.val := by
  have hdec : AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell bytes j.val)) = some (finalMessageModel bytes j.val) := by
    cases he : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes j.val)) with
    | none => exact absurd he (hc ⟨j.val, hj⟩)
    | some v => simp [finalMessageModel, he]
  obtain ⟨zx, hzx, czx, ezx⟩ := final_message_field_canonical bytes j hj
    (final_message_decode_bound bytes j.val (finalMessageModel bytes j.val) hdec)
    (finalMessageModel bytes j.val) hdec
  rw [pa_weights_field_eq_x1 bytes j] at hzx
  cases hpa : ProverAspis.weights.field bytes j with
  | vis e k => rw [hpa] at hzx; simp [mapRes] at hzx
  | div => rw [hpa] at hzx; simp [mapRes] at hzx
  | ret w =>
    rw [hpa, mapRes_ok] at hzx
    have heq : trWideExact w = zx := Result.ok_injective hzx
    have cw : CanonWide w := pa_weights_field_canon bytes j w hpa
    refine ⟨w, rfl, cw, ?_⟩
    rw [← absE_trWideExact w, heq, ezx]

/-! ## 3. `final_sumcheck_vectors_loop0` (`f` Vector) Refinement -/

private theorem pa_loop0_refines_aux (s : Slice U8) (hc : finalMessageCanonical s) :
    ∀ (rem : Nat) (f : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact) (j : Usize),
      j.val + rem = 64 →
      ∀ (hlen : f.val.length = j.val),
      (∀ i (hi : i < j.val), CanonWide (f.val[i]'(by omega)) ∧
        absEW (f.val[i]'(by omega)) = finalMessageModel s i) →
      ∃ out : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact,
        ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop0 s f j = ok out ∧
        ∃ (hlen_out : out.val.length = 64),
        (∀ i (hi : i < 64), CanonWide (out.val[i]'(by omega)) ∧
          absEW (out.val[i]'(by omega)) = finalMessageModel s i) := by
  intro rem
  induction rem with
  | zero =>
    intro f j hsum hlen hinv
    have hj64 : j.val = 64 := by omega
    refine ⟨f, ?_, by omega, by intro i hi; exact hinv i (by omega)⟩
    unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop0
    rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop0.body; dsimp only
    rw [ite_eq_right (by change ¬ j.val < 64; omega), bind_ok]
  | succ r ih =>
    intro f j hsum hlen hinv
    have hjlt : j.val < 64 := by omega
    obtain ⟨w, hw, cw, ew⟩ := pa_weights_field_of_canonical s j hjlt hc
    obtain ⟨f1, hpush_ok, hf1_val⟩ := vec_push_ok f w (by omega)
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := usize_add1_val j hjlt
    have hf1_len : f1.val.length = (Usize.wrapping_add j 1#usize).val := by
      rw [hf1_val, List.length_append, List.length_singleton, hlen, hj1]
    have hf1_inv : ∀ i (hi : i < (Usize.wrapping_add j 1#usize).val),
        CanonWide (f1.val[i]'(by omega)) ∧ absEW (f1.val[i]'(by omega)) = finalMessageModel s i := by
      intro i hi
      by_cases hilt : i < j.val
      · have hget : f1.val[i]'(by omega) = f.val[i]'(by omega) := by
          simp only [hf1_val, List.getElem_append_left (by omega : i < f.val.length)]
        rw [hget]; exact hinv i hilt
      · have hij : i = j.val := by omega
        subst hij
        have hget : f1.val[j.val]'(by omega) = w := by
          simp only [hf1_val, List.getElem_append_right (by omega : f.val.length ≤ j.val), hlen,
            Nat.sub_self, List.getElem_cons_zero]
        rw [hget]; exact ⟨cw, ew⟩
    obtain ⟨out, hout, hlen_out, hinv_out⟩ := ih f1 (Usize.wrapping_add j 1#usize) (by omega) hf1_len hf1_inv
    refine ⟨out, ?_, hlen_out, hinv_out⟩
    unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop0 at hout ⊢
    rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop0.body; dsimp only
    rw [ite_eq_left (by change j.val < 64; omega), hw, bind_ok, hpush_ok, bind_ok]
    simp only [Aeneas.Std.lift, bind_ok]
    exact hout

/-- **Stage 24 `f` vector**: `final_sumcheck_vectors_loop0` succeeds on any `finalMessageCanonical`
slice and returns a 64-element canonical `Vec WideExact` matching `finalMessageModel`. -/
theorem pa_final_sumcheck_vectors_loop0_refines (s : Slice U8) (hc : finalMessageCanonical s) :
    ∃ out : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop0 s
        (alloc.vec.Vec.with_capacity ProverAspis.aspis_core.field.wide_exact.WideExact 64#usize) 0#usize = ok out ∧
      out.val.length = 64 ∧
      AllCanonWide out.val ∧
      ∀ j : Fin 64, absWideVec out j.val = finalMessageModel s j.val := by
  obtain ⟨out, hout, hlen, hinv⟩ := pa_loop0_refines_aux s hc 64
    (alloc.vec.Vec.with_capacity ProverAspis.aspis_core.field.wide_exact.WideExact 64#usize)
    0#usize (by decide) (by simp [alloc.vec.Vec.with_capacity]) (fun i hi => by simp at hi)
  refine ⟨out, hout, hlen, ?_, ?_⟩
  · intro i hi
    exact (hinv i (by omega)).1
  · intro j
    unfold absWideVec
    rw [dite_eq_left (by omega : j.val < out.val.length)]
    exact (hinv j.val j.isLt).2

/-! ## 4. `weights.Weights.dual_raw` & `final_sumcheck_vectors_loop1` (`relation` Vector) -/

private theorem pa_qm31_pow_loop_refines :
    ∀ (n : Nat) (exp : U64) (base acc : ProverAspis.aspis_core.field.QM31),
      exp.val < n →
      PVQM31.CanonQM31 base → PVQM31.CanonQM31 acc →
      ∃ res : ProverAspis.aspis_core.field.QM31,
        ProverAspis.aspis_core.field.QM31.pow_loop exp base acc = ok res ∧
        PVQM31.CanonQM31 res ∧
        absKQ res = absKQ acc * (absKQ base) ^ exp.val := by
  intro n
  induction n with
  | zero => intro exp _ _ hlt; omega
  | succ m ih =>
    intro exp base acc hlt hb ha
    by_cases hpos : exp > 0#u64
    · have hexp_pos : 0 < exp.val := by change 0 < exp.val at hpos; exact hpos
      have hbit : (exp &&& 1#u64).val = exp.val % 2 := by
        simp only [UScalar.val]
        change exp.val &&& 1 = exp.val % 2
        exact Nat.and_one_is_mod exp.val
      have hshr : (U64.wrapping_shr exp 1#u32).val = exp.val / 2 := by
        simpa using u64_wrapping_shr_val exp 1#u32 (by decide)
      obtain ⟨b2, hb2_pa, hb2_x1, cb2⟩ := pa_qm31_square_eq_x1 base hb
      have eb2 : absKQ b2 = absKQ base * absKQ base := by
        obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.qm31_square_refines (trQM31 base) (canonQM31_tr base hb)
        have htr : trQM31 b2 = zx := Result.ok_injective (hb2_x1.symm.trans hzx)
        rw [absKQ_eq_absQM31_tr b2, htr, ezx, ← absKQ_eq_absQM31_tr base, sq]
      by_cases hodd : (exp &&& 1#u64) = 1#u64
      · have hmod1 : exp.val % 2 = 1 := by
          have := congrArg UScalar.val hodd; rw [hbit] at this; exact this
        obtain ⟨a1, ha1_pa, ha1_x1, ca1⟩ := pa_qm31_mul_eq_x1 acc base ha hb
        have ea1 : absKQ a1 = absKQ acc * absKQ base := by
          obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.qm31_mul_refines (trQM31 acc) (trQM31 base)
            (canonQM31_tr acc ha) (canonQM31_tr base hb)
          have htr : trQM31 a1 = zx := Result.ok_injective (ha1_x1.symm.trans hzx)
          rw [absKQ_eq_absQM31_tr a1, htr, ezx, ← absKQ_eq_absQM31_tr acc, ← absKQ_eq_absQM31_tr base]
        obtain ⟨res, hres, cres, eres⟩ := ih (U64.wrapping_shr exp 1#u32) b2 a1 (by omega) cb2 ca1
        refine ⟨res, ?_, cres, ?_⟩
        · unfold ProverAspis.aspis_core.field.QM31.pow_loop at hres ⊢
          rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.aspis_core.field.QM31.pow_loop.body; dsimp only
          rw [ite_eq_left hpos]; simp only [Aeneas.Std.lift, bind_ok]
          rw [ite_eq_left hodd, ha1_pa, bind_ok, hb2_pa, bind_ok, bind_ok]
          exact hres
        · rw [eres, ea1, eb2, ← sq, ← pow_mul, mul_assoc, ← pow_succ', hshr]
          congr 2; omega
      · have hmod0 : exp.val % 2 = 0 := by
          have hne : (exp &&& 1#u64).val ≠ 1 := fun h => hodd (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨res, hres, cres, eres⟩ := ih (U64.wrapping_shr exp 1#u32) b2 acc (by omega) cb2 ha
        refine ⟨res, ?_, cres, ?_⟩
        · unfold ProverAspis.aspis_core.field.QM31.pow_loop at hres ⊢
          rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.aspis_core.field.QM31.pow_loop.body; dsimp only
          rw [ite_eq_left hpos]; simp only [Aeneas.Std.lift, bind_ok]
          rw [ite_eq_right hodd, bind_ok, hb2_pa, bind_ok, bind_ok]
          exact hres
        · rw [eres, eb2, ← sq, ← pow_mul, hshr]
          congr 2; omega
    · have hexp0 : exp.val = 0 := by change ¬ 0 < exp.val at hpos; omega
      refine ⟨acc, ?_, ha, by simp [hexp0]⟩
      unfold ProverAspis.aspis_core.field.QM31.pow_loop
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.aspis_core.field.QM31.pow_loop.body; dsimp only
      rw [ite_eq_right hpos, bind_ok]

private theorem pa_qm31_pow_refines (base : ProverAspis.aspis_core.field.QM31)
    (hb : PVQM31.CanonQM31 base) (exp : U64) :
    ∃ res : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.pow base exp = ok res ∧
      PVQM31.CanonQM31 res ∧
      absKQ res = (absKQ base) ^ exp.val := by
  obtain ⟨res, hres, cres, eres⟩ := pa_qm31_pow_loop_refines (exp.val + 1) exp base
    ProverAspis.aspis_core.field.QM31.ONE (by omega) hb pa_qm31_one_canon
  rw [pa_qm31_one_abs, one_mul] at eres
  exact ⟨res, hres, cres, eres⟩

private theorem tau_le_4 (d : Nat) (hd : d < 5) : [3, 4, 2, 0, 1][d]'hd ≤ 4 := by
  rcases d with _ | _ | _ | _ | _ | d'
  · exact Nat.le_succ _
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_succ 3))
  · exact Nat.zero_le _
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_succ 3))))
  · omega

private theorem pa_variant_row_s2 (idx : Usize) (hidx : idx.val < 1024) :
    ProverAspis.transport.Variant.row ProverAspis.transport.Variant.S2 idx =
      ok (mkUsize ((AspisR1.row ⟨idx.val, hidx⟩).val) (by have := (AspisR1.row ⟨idx.val, hidx⟩).isLt; omega)) := by
  unfold ProverAspis.transport.Variant.row
  rw [pa_variant_s2_ne_d, bind_ok, ite_eq_right (by decide)]
  -- Unroll the 5-step loop d = 0, 1, 2, 3, 4
  have hstep : ∀ (d : Nat) (hd : d < 5) (out : Usize),
      out.val < 1024 →
      ProverAspis.transport.Variant.row_loop.body idx
        { start := mkUsize d (by omega), «end» := 5#usize } out =
        ok (.cont ({ start := mkUsize (d + 1) (by omega), «end» := 5#usize },
          out ||| mkUsize (((idx.val / 4 ^ d) % 4) * 4 ^ ([3, 4, 2, 0, 1][d]'hd)) (by
            have h1 : (idx.val / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
            have h2 : [3, 4, 2, 0, 1][d]'hd ≤ 4 := tau_le_4 d hd
            have h3 : 4 ^ ([3, 4, 2, 0, 1][d]'hd) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 4) h2
            have h4 : ((idx.val / 4 ^ d) % 4) * 4 ^ ([3, 4, 2, 0, 1][d]'hd) ≤ 3 * 256 := Nat.mul_le_mul (by omega) h3
            omega))) := by
    intro d hd out hout
    let du := mkUsize d (by omega)
    let d1 := mkUsize (d + 1) (by omega)
    let tau_d : Nat := [3, 4, 2, 0, 1][d]'hd
    let bit_d := ((idx.val / 4 ^ d) % 4) * 4 ^ tau_d
    unfold ProverAspis.transport.Variant.row_loop.body
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := du, «end» := 5#usize } = ok (some du, { start := d1, «end» := 5#usize }) := by
      have h := range_next_some du 5#usize (by simp [du]; omega) (by decide)
      simpa [du, d1] using h
    have htau : Array.index_usize ProverAspis.transport.TAU du =
        ok (mkUsize (tau_d) (by
          have : tau_d ≤ 4 := tau_le_4 d hd
          omega)) := by
      have hdu_lt : du.val < (5#usize : Usize).val := by simp [du]; omega
      rw [array_index_usize_ok ProverAspis.transport.TAU du hdu_lt]
      congr 1; apply UScalar.eq_of_val_eq
      have hdu_val : du.val = d := mkUsize_val d (by omega)
      have hfin : (⟨du.val, hdu_lt⟩ : Fin (5#usize : Usize).val) = ⟨d, hd⟩ := Fin.ext hdu_val
      rw [hfin, mkUsize_val]
      rcases d with _ | _ | _ | _ | _ | d'
      · simp [tau_d, arrayAt, ProverAspis.transport.TAU]
      · simp [tau_d, arrayAt, ProverAspis.transport.TAU]
      · simp [tau_d, arrayAt, ProverAspis.transport.TAU]
      · simp [tau_d, arrayAt, ProverAspis.transport.TAU]
      · simp [tau_d, arrayAt, ProverAspis.transport.TAU]
      · omega
    rw [hnext, bind_ok]
    simp! only [Aeneas.Std.lift, htau, bind_ok]
    congr 1; congr 1; congr 1; congr 1
    apply UScalar.eq_of_val_eq
    have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
      have := PlatformWord.uscalar_usize_max_ge
      simp only [UScalar.size_def, UScalar.max_def] at *; omega
    have hdu : du.val = d := mkUsize_val d (by omega)
    have hm1 : (Usize.wrapping_mul 2#usize du).val = 2 * d := by
      rw [Usize.wrapping_mul_val_eq, hdu, show (2#usize : Usize).val = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hc1 : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize du)).val = 2 * d := by
      simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      change (Usize.wrapping_mul 2#usize du).val % 2 ^ 32 = 2 * d
      rw [hm1, Nat.mod_eq_of_lt (by omega)]
    have hshr : (Usize.wrapping_shr idx (UScalar.cast .U32 (Usize.wrapping_mul 2#usize du))).val = idx.val / 4 ^ d := by
      rw [usize_wrapping_shr_val _ _ (by omega), hc1, show (4 : Nat) ^ d = 2 ^ (2 * d) by
        rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]]
    have hand : (Usize.wrapping_shr idx (UScalar.cast .U32 (Usize.wrapping_mul 2#usize du)) &&& 3#usize).val =
        (idx.val / 4 ^ d) % 4 := by
      simp only [UScalar.val, BitVec.toNat_and]
      change (Usize.wrapping_shr idx (UScalar.cast .U32 (Usize.wrapping_mul 2#usize du))).val &&& 3 = _
      rw [hshr, show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      rfl
    have htd : tau_d ≤ 4 := tau_le_4 d hd
    have hm2 : (Usize.wrapping_mul 2#usize (mkUsize (tau_d) (by omega))).val = 2 * tau_d := by
      rw [Usize.wrapping_mul_val_eq, mkUsize_val, show (2#usize : Usize).val = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hc2 : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize (mkUsize (tau_d) (by omega)))).val = 2 * tau_d := by
      simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      change (Usize.wrapping_mul 2#usize (mkUsize tau_d (by omega))).val % 2 ^ 32 = 2 * tau_d
      rw [hm2, Nat.mod_eq_of_lt (by omega)]
    have hlt4 : (idx.val / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hpow : 4 ^ tau_d ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 4) htd
    have h2pow : (2 : Nat) ^ (2 * tau_d) = 4 ^ tau_d := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have hmul_lt : (idx.val / 4 ^ d) % 4 * 4 ^ tau_d < 2 ^ 32 := by
      have : (idx.val / 4 ^ d) % 4 * 4 ^ tau_d ≤ 3 * 256 := Nat.mul_le_mul (by omega) hpow
      omega
    have hshl : (Usize.wrapping_shl
        (Usize.wrapping_shr idx (UScalar.cast .U32 (Usize.wrapping_mul 2#usize du)) &&& 3#usize)
        (UScalar.cast .U32 (Usize.wrapping_mul 2#usize (mkUsize (tau_d) (by omega))))).val = bit_d := by
      rw [usize_wrapping_shl_val _ _ (by omega) (by rw [hand, hc2, h2pow]; exact hmul_lt), hand, hc2, h2pow]
    rw [hshl, mkUsize_val]
  have hend : ∀ out : Usize,
      ProverAspis.transport.Variant.row_loop.body idx { start := 5#usize, «end» := 5#usize } out = ok (.done out) := by
    intro out
    unfold ProverAspis.transport.Variant.row_loop.body
    have hnext := range_next_none 5#usize 5#usize (by decide)
    rw [hnext, bind_ok]; rfl
  -- Unroll the 5 steps directly
  have hrun : ∀ out : Usize, out.val < 1024 →
      ProverAspis.transport.Variant.row_loop { start := 0#usize, «end» := 5#usize } idx out =
      ok (out ||| mkUsize (((idx.val / 4 ^ 0) % 4 * 4 ^ 3)) (by omega)
              ||| mkUsize (((idx.val / 4 ^ 1) % 4 * 4 ^ 4)) (by omega)
              ||| mkUsize (((idx.val / 4 ^ 2) % 4 * 4 ^ 2)) (by omega)
              ||| mkUsize (((idx.val / 4 ^ 3) % 4 * 4 ^ 0)) (by omega)
              ||| mkUsize (((idx.val / 4 ^ 4) % 4 * 4 ^ 1)) (by omega)) := by
    intro out hout
    have hb_or : ∀ (a b : Usize), a.val < 1024 → b.val < 1024 → (a ||| b).val < 1024 := by
      intro a b ha hb
      change (a.bv ||| b.bv).toNat < 2 ^ 10
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (n := 10) ha hb
    have hlt0 : (mkUsize ((idx.val / 4 ^ 0) % 4 * 4 ^ 3) (by omega)).val < 1024 := by rw [mkUsize_val]; omega
    have hlt1 : (mkUsize ((idx.val / 4 ^ 1) % 4 * 4 ^ 4) (by omega)).val < 1024 := by rw [mkUsize_val]; omega
    have hlt2 : (mkUsize ((idx.val / 4 ^ 2) % 4 * 4 ^ 2) (by omega)).val < 1024 := by rw [mkUsize_val]; omega
    have hlt3 : (mkUsize ((idx.val / 4 ^ 3) % 4 * 4 ^ 0) (by omega)).val < 1024 := by rw [mkUsize_val]; omega
    have hstep' : ∀ (d : Nat) (hd : d < 5) (t : Nat) (ht : [3, 4, 2, 0, 1][d]'hd = t) (ht4 : t ≤ 4) (out : Usize),
        out.val < 1024 →
        ProverAspis.transport.Variant.row_loop.body idx
          { start := mkUsize d (by omega), «end» := 5#usize } out =
          ok (.cont ({ start := mkUsize (d + 1) (by omega), «end» := 5#usize },
            out ||| mkUsize (((idx.val / 4 ^ d) % 4) * 4 ^ t) (by
              have h1 : (idx.val / 4 ^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
              have h3 : 4 ^ t ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 4) ht4
              have h4 : (idx.val / 4 ^ d) % 4 * 4 ^ t ≤ 3 * 256 := Nat.mul_le_mul (by omega) h3
              omega))) := by
      intro d hd t ht ht4 out hout
      rw [hstep d hd out hout]; congr 1; congr 1; congr 1; congr 1; apply UScalar.eq_of_val_eq
      simp only [mkUsize_val, ht]
    have h0 := hstep' 0 (by decide) 3 rfl (by decide) out hout
    have h1 := hstep' 1 (by decide) 4 rfl (by decide) _ (hb_or _ _ hout hlt0)
    have h2 := hstep' 2 (by decide) 2 rfl (by decide) _ (hb_or _ _ (hb_or _ _ hout hlt0) hlt1)
    have h3 := hstep' 3 (by decide) 0 rfl (by decide) _ (hb_or _ _ (hb_or _ _ (hb_or _ _ hout hlt0) hlt1) hlt2)
    have h4 := hstep' 4 (by decide) 1 rfl (by decide) _ (hb_or _ _ (hb_or _ _ (hb_or _ _ (hb_or _ _ hout hlt0) hlt1) hlt2) hlt3)
    unfold ProverAspis.transport.Variant.row_loop
    rw [loop.eq_1]; dsimp only
    rw [show (0#usize : Usize) = mkUsize 0 (by decide) from UScalar.eq_of_val_eq (by simp)]
    rw [h0, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [h1, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [h2, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [h3, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [h4, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only
    rw [show mkUsize 5 (by decide) = 5#usize from UScalar.eq_of_val_eq (by simp), hend, bind_ok]
  have hrun0 := hrun 0#usize (by decide)
  rw [hrun0]
  congr 1
  apply UScalar.eq_of_val_eq
  have hor_val : ∀ a b : Usize, (a ||| b).val = a.val ||| b.val := fun a b => by
    change (a.bv ||| b.bv).toNat = _; rw [BitVec.toNat_or]; rfl
  simp only [hor_val, mkUsize_val, show (0#usize : Usize).val = 0 from rfl, Nat.zero_or]
  norm_num only
  simp only [Nat.div_one, Nat.mul_one]
  have hdisj1 : ∀ (a0 a1 : Fin 4), (a0.val * 64 ||| a1.val * 256) = a1.val * 256 + a0.val * 64 := by decide
  have hdisj2 : ∀ (u : Fin 16) (a2 : Fin 4), (u.val * 64 ||| a2.val * 16) = u.val * 64 + a2.val * 16 := by decide
  have hdisj3 : ∀ (v : Fin 64) (a3 : Fin 4), (v.val * 16 ||| a3.val) = v.val * 16 + a3.val := by decide
  have hdisj4 : ∀ (w : Fin 64) (a3 a4 : Fin 4), ((w.val * 16 + a3.val) ||| a4.val * 4) = w.val * 16 + a4.val * 4 + a3.val := by decide
  have hdisj : ∀ (a0 a1 a2 a3 a4 : Nat), a0 < 4 → a1 < 4 → a2 < 4 → a3 < 4 → a4 < 4 →
      ((((a0 * 64 ||| a1 * 256) ||| a2 * 16) ||| a3) ||| a4 * 4) =
      a1 * 256 + a0 * 64 + a2 * 16 + a4 * 4 + a3 := by
    intro a0 a1 a2 a3 a4 h0 h1 h2 h3 h4
    have e1 := hdisj1 ⟨a0, h0⟩ ⟨a1, h1⟩
    have e2 := hdisj2 ⟨a1 * 4 + a0, by omega⟩ ⟨a2, h2⟩
    have e3 := hdisj3 ⟨a1 * 16 + a0 * 4 + a2, by omega⟩ ⟨a3, h3⟩
    have e4 := hdisj4 ⟨a1 * 16 + a0 * 4 + a2, by omega⟩ ⟨a3, h3⟩ ⟨a4, h4⟩
    dsimp only at e1 e2 e3 e4
    rw [e1, show a1 * 256 + a0 * 64 = (a1 * 4 + a0) * 64 by omega, e2,
      show (a1 * 4 + a0) * 64 + a2 * 16 = (a1 * 16 + a0 * 4 + a2) * 16 by omega, e3, e4]
  rw [hdisj _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  unfold AspisR1.row AspisR1.rowNat
  dsimp only; omega

private theorem pa_copy_active_mask_eq (i : Fin 64) :
    ((ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val]'(by simp [ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS])).val) =
      R0P.copyActiveRowMasks i := by
  fin_cases i <;> simp [ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS, R0P.copyActiveRowMasks]

private theorem pa_row_bit_eq (i : Fin 16) :
    ((ProverAspis.aspis_core.r0.opening.ROW_BIT.val[i.val]'(by simp [ProverAspis.aspis_core.r0.opening.ROW_BIT])).val) =
      2 ^ i.val := by
  fin_cases i <;> simp [ProverAspis.aspis_core.r0.opening.ROW_BIT]

private theorem pa_opening_inactive_eq (r : Usize) (hr : r.val < 1024) :
    ProverAspis.aspis_core.r0.opening.inactive r =
      ok (.Ok (!(R0P.copyActiveRowMasks ⟨r.val / 16, by omega⟩).testBit (r.val % 16))) := by
  unfold ProverAspis.aspis_core.r0.opening.inactive
  rw [ite_eq_right (by change ¬ (r.val ≥ 1024); omega)]
  have hdiv : r / 16#usize = ok (mkUsize (r.val / 16) (by omega)) :=
    usize_div_ok r 16#usize (by omega) (by decide)
  have hmod : r % 16#usize = ok (mkUsize (r.val % 16) (by omega)) :=
    usize_rem_ok r 16#usize (by omega) (by decide)
  rw [hdiv, bind_ok]
  have hidx1 : Array.index_usize ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
      (mkUsize (r.val / 16) (by omega)) =
      ok (ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r.val / 16]'(by
        simp [ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS]; omega)) := by
    have h := array_index_usize_ok ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
      (mkUsize (r.val / 16) (by omega)) (by rw [mkUsize_val]; change _ < 64; omega)
    simpa [arrayAt, mkUsize_val] using h
  rw [hidx1, bind_ok, hmod, bind_ok]
  have hidx2 : Array.index_usize ProverAspis.aspis_core.r0.opening.ROW_BIT
      (mkUsize (r.val % 16) (by omega)) =
      ok (ProverAspis.aspis_core.r0.opening.ROW_BIT.val[r.val % 16]'(by
        simp [ProverAspis.aspis_core.r0.opening.ROW_BIT]; omega)) := by
    have h := array_index_usize_ok ProverAspis.aspis_core.r0.opening.ROW_BIT
      (mkUsize (r.val % 16) (by omega)) (by rw [mkUsize_val]; change _ < 16; omega)
    simpa [arrayAt, mkUsize_val] using h
  rw [hidx2, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok]
  congr 1; congr 1
  have hm := pa_copy_active_mask_eq ⟨r.val / 16, by omega⟩
  have hb := pa_row_bit_eq ⟨r.val % 16, by omega⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, Bool.not_eq_true']
  have htb_iff : ∀ (m b : Nat), (m &&& 2 ^ b = 0) ↔ (m.testBit b = false) := by
    intro m b
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    constructor
    · intro h heq
      have hbit := congrArg (fun x => x.testBit b) h
      simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true] at hbit
      rw [Nat.testBit_eq_decide_div_mod_eq, heq] at hbit; simp at hbit
    · intro hne
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : b = i
      · subst hi
        have hfb : m.testBit b = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; exact hne
        simp [hfb]
      · simp [hi]
  have hand_eq : ((ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r.val / 16]'(by
      simp [ProverAspis.aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS]; omega) &&&
    ProverAspis.aspis_core.r0.opening.ROW_BIT.val[r.val % 16]'(by
      simp [ProverAspis.aspis_core.r0.opening.ROW_BIT]; omega)) = 0#u16) ↔
    (R0P.copyActiveRowMasks ⟨r.val / 16, by omega⟩ &&& 2 ^ (r.val % 16) = 0) := by
    have hval_and : ∀ (x y : U16), (x &&& y).val = x.val &&& y.val := fun x y => by
      change (x.bv &&& y.bv).toNat = _; rw [BitVec.toNat_and]; rfl
    constructor
    · intro h
      have hv := congrArg UScalar.val h
      rw [hval_and, hm, hb] at hv; exact hv
    · intro h
      apply UScalar.eq_of_val_eq
      rw [hval_and, hm, hb]; exact h
  rw [hand_eq, htb_iff]

private theorem pa_raw_factor_product_refines
    (factors : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 5#usize)
    (hf : ∀ (d : Fin 5) (m : Fin 4), PVQM31.CanonQM31 (arrayAt (arrayAt factors d) m))
    (idx : Usize) (hidx : idx.val < 1024) :
    ∃ q : ProverAspis.aspis_core.field.QM31,
      ProverAspis.weights.raw_factor_product factors idx = ok q ∧
      PVQM31.CanonQM31 q ∧
      absKQ q = ∏ d : Fin 5, absKQ (arrayAt (arrayAt factors d) ⟨(idx.val / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩) := by
  have hloop : ∀ (rem : Nat) (d : Usize) (sh : U32) (acc : ProverAspis.aspis_core.field.QM31),
      d.val + rem = 5 → sh.val = 2 * d.val → PVQM31.CanonQM31 acc →
      ∃ q : ProverAspis.aspis_core.field.QM31,
        ProverAspis.weights.raw_factor_product_loop factors idx acc d sh = ok q ∧
        PVQM31.CanonQM31 q ∧
        absKQ q = absKQ acc * ∏ k ∈ Finset.Ico d.val 5,
          if hk : k < 5 then absKQ (arrayAt (arrayAt factors ⟨k, hk⟩) ⟨(idx.val / 4 ^ k) % 4, Nat.mod_lt _ (by decide)⟩) else 1 := by
    intro rem
    induction rem with
    | zero =>
      intro d sh acc hsum hsh ha
      have hd5 : d.val = 5 := by omega
      refine ⟨acc, ?_, ha, by rw [hd5]; simp⟩
      unfold ProverAspis.weights.raw_factor_product_loop
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.weights.raw_factor_product_loop.body; dsimp only
      rw [ite_eq_right (by change ¬ d.val < 5; omega), bind_ok]
    | succ r ih =>
      intro d sh acc hsum hsh ha
      have hd5 : d.val < 5 := by omega
      have hnb : sh.val < System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      have hdig : (Usize.wrapping_shr idx sh &&& 3#usize).val = (idx.val / 4 ^ d.val) % 4 := by
        have hval_and : ∀ (x y : Usize), (x &&& y).val = x.val &&& y.val := fun x y => by
          change (x.bv &&& y.bv).toNat = _; rw [BitVec.toNat_and]; rfl
        rw [hval_and, show (3#usize : Usize).val = 3 from rfl, usize_wrapping_shr_val idx sh (by omega), hsh,
          show (2 : Nat) ^ (2 * d.val) = 4 ^ d.val by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul],
          show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      have hdig4 : (Usize.wrapping_shr idx sh &&& 3#usize).val < 4 := by rw [hdig]; exact Nat.mod_lt _ (by decide)
      let f_d := arrayAt factors ⟨d.val, hd5⟩
      let q_d := arrayAt f_d ⟨(idx.val / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hidx_d : Array.index_usize factors d = ok f_d := array_index_usize_ok factors d hd5
      have hidx_m : Array.index_usize f_d (Usize.wrapping_shr idx sh &&& 3#usize) = ok q_d := by
        rw [array_index_usize_ok f_d _ hdig4]; congr 1; unfold q_d arrayAt; simp [hdig]
      have cq_d : PVQM31.CanonQM31 q_d := hf ⟨d.val, hd5⟩ ⟨(idx.val / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨v1, hv1_pa, hv1_x1, cv1⟩ := pa_qm31_mul_eq_x1 acc q_d ha cq_d
      have ev1 : absKQ v1 = absKQ acc * absKQ q_d := by
        obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.qm31_mul_refines (trQM31 acc) (trQM31 q_d)
          (canonQM31_tr acc ha) (canonQM31_tr q_d cq_d)
        have htr : trQM31 v1 = zx := Result.ok_injective (hv1_x1.symm.trans hzx)
        rw [absKQ_eq_absQM31_tr v1, htr, ezx, ← absKQ_eq_absQM31_tr acc, ← absKQ_eq_absQM31_tr q_d]
      have hd1 : (Usize.wrapping_add d 1#usize).val = d.val + 1 := usize_add1_val d (by omega)
      have hsh1 : (U32.wrapping_add sh 2#u32).val = 2 * (d.val + 1) := by
        rw [U32.wrapping_add_val_eq, hsh, show (2#u32 : U32).val = 2 from rfl,
          Nat.mod_eq_of_lt (by simp [UScalar.size_def, UScalar.max_def]; omega)]
        omega
      obtain ⟨q, hq, cq, eq⟩ := ih (Usize.wrapping_add d 1#usize) (U32.wrapping_add sh 2#u32) v1
        (by omega) (by omega) cv1
      refine ⟨q, ?_, cq, ?_⟩
      · unfold ProverAspis.weights.raw_factor_product_loop at hq ⊢
        rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.weights.raw_factor_product_loop.body; dsimp only
        rw [ite_eq_left (by change d.val < 5; omega)]
        simp only [Aeneas.Std.lift, bind_ok, hidx_d, hidx_m, hv1_pa]
        exact hq
      · rw [eq, ev1, hd1, mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase (Finset.Ico d.val 5) _ (Finset.left_mem_Ico.mpr hd5)]
        simp only [dite_eq_left hd5]
        congr 1
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  obtain ⟨q, hq, cq, eq⟩ := hloop 5 0#usize 0#u32 ProverAspis.aspis_core.field.QM31.ONE rfl rfl pa_qm31_one_canon
  refine ⟨q, hq, cq, ?_⟩
  rw [eq, pa_qm31_one_abs, one_mul, show (0#usize : Usize).val = 0 from rfl, Nat.Ico_zero_eq_range,
    ← Fin.prod_univ_eq_prod_range (n := 5)]
  apply Finset.prod_congr rfl; intro k _
  simp only [k.isLt, _root_.dite_true, Fin.eta]

/-- Refinement of `ProverAspis.weights.Weights.raw` on `S2` for all `kind < 7` and `idx < 1024`. -/
private theorem pa_weights_raw_refines
    (w : ProverAspis.weights.Weights) (hv : w.variant = ProverAspis.transport.Variant.S2)
    (hf : weightsFactorCanon (trWeights w).factors)
    (hx : ∀ k : Fin 2, AspisRefine.CanonQM31 (arrayAt (trWeights w).extra k))
    (kind : Fin 7) (idx : Usize) (hidx : idx.val < 1024) :
    ∃ q : ProverAspis.aspis_core.field.QM31,
      ProverAspis.weights.Weights.raw w (mkUsize kind.val (by omega)) idx = ok q ∧
      PVQM31.CanonQM31 q ∧
      absKQ q =
        match kind with
        | ⟨0, _⟩ => if AspisWeightsInactive.inactiveAt ⟨idx.val / 16, by omega⟩ ⟨idx.val % 16, Nat.mod_lt _ (by decide)⟩ then 1 else 0
        | ⟨4, _⟩ => if h56 : idx.val < 56 then (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨idx.val / 28, by change _ < 2; omega⟩)) ^ (idx.val % 28) else 0
        | ⟨k, hk⟩ =>
          let k' : Fin 5 := ⟨if k < 4 then k - 1 else k - 2, by split_ifs <;> omega⟩
          ∏ d : Fin 5, weightsFactorAbs (trWeights w).factors k' d ⟨(idx.val / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩ := by
  have hzero_c := pa_qm31_zero_canon
  have hone_c := pa_qm31_one_canon
  have hzero_abs := pa_qm31_zero_abs
  have hone_abs := pa_qm31_one_abs
  have hne : ∀ (a b : Usize), a.val ≠ b.val → a ≠ b := fun a b h heq => h (congrArg UScalar.val heq)
  fin_cases kind <;> dsimp only
  · -- kind = 0 (inactive)
    rw [show mkUsize 0 (by omega) = 0#usize from UScalar.eq_of_val_eq (by simp)]
    unfold ProverAspis.weights.Weights.raw
    change ∃ q, (do let i ← w.variant.row idx; let r ← ProverAspis.aspis_core.r0.opening.inactive i; let b ← core.result.Result.unwrap ProverAspis.aspis_core.r0.Error.Insts.CoreFmtDebug r; if b = true then ok ProverAspis.aspis_core.field.QM31.ONE else ok ProverAspis.aspis_core.field.QM31.ZERO) = ok q ∧ _
    rw [hv, pa_variant_row_s2 idx hidx, bind_ok]
    have hlt_r : (AspisR1.row ⟨idx.val, hidx⟩).val < 1024 := (AspisR1.row ⟨idx.val, hidx⟩).isLt
    rw [pa_opening_inactive_eq _ (by simpa [mkUsize_val] using hlt_r), bind_ok]
    simp only [core.result.Result.unwrap, bind_ok, mkUsize_val]
    have hci : AspisWeightsInactive.coefficientIndex ⟨idx.val / 16, by omega⟩ ⟨idx.val % 16, Nat.mod_lt _ (by decide)⟩ = ⟨idx.val, hidx⟩ := by
      apply Fin.ext; simp [AspisWeightsInactive.coefficientIndex]; omega
    have hinact : AspisWeightsInactive.inactiveAt ⟨idx.val / 16, by omega⟩ ⟨idx.val % 16, Nat.mod_lt _ (by decide)⟩ =
        !(R0P.copyActiveRowMasks ⟨(AspisR1.row ⟨idx.val, hidx⟩).val / 16, by omega⟩).testBit
          ((AspisR1.row ⟨idx.val, hidx⟩).val % 16) := by
      unfold AspisWeightsInactive.inactiveAt; simp only [hci]
    rw [hinact]
    cases hb : !(R0P.copyActiveRowMasks ⟨(AspisR1.row ⟨idx.val, hidx⟩).val / 16, by omega⟩).testBit
        ((AspisR1.row ⟨idx.val, hidx⟩).val % 16)
    · exact ⟨ProverAspis.aspis_core.field.QM31.ZERO, rfl, hzero_c, hzero_abs⟩
    · exact ⟨ProverAspis.aspis_core.field.QM31.ONE, rfl, hone_c, hone_abs⟩
  · -- kind = 1 (factor 0)
    have h1 : mkUsize 1 (by omega) = 1#usize := UScalar.eq_of_val_eq (by simp)
    rw [h1]; unfold ProverAspis.weights.Weights.raw; simp only [show (1#usize : Usize).val = 1 from rfl]
    rw [ite_eq_left (by simp [UScalar.le_equiv]),
      ite_eq_left (by simp [UScalar.le_equiv]), hv, pa_variant_s2_ne_d, bind_ok]
    rw [ite_eq_right (by decide), ite_eq_left (by simp [UScalar.lt_equiv])]
    have hsub : Usize.wrapping_sub 1#usize 1#usize = 0#usize := UScalar.eq_of_val_eq (by rw [usize_sub_val _ _ (by decide)]; decide)
    rw [hsub]; simp only [Aeneas.Std.lift, bind_ok]
    have hidx0 : Array.index_usize w.factors 0#usize = ok (arrayAt w.factors ⟨0, by decide⟩) :=
      array_index_usize_ok w.factors 0#usize (by decide)
    rw [hidx0, bind_ok]
    obtain ⟨q, hq, cq, eq⟩ := pa_raw_factor_product_refines (arrayAt w.factors ⟨0, by decide⟩)
      (fun d m => by have h := hf ⟨0, by decide⟩ d m; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray] at h; exact h) idx hidx
    refine ⟨q, hq, cq, ?_⟩
    rw [eq]; apply Finset.prod_congr rfl; intro d _
    unfold weightsFactorAbs; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray, absKQ_eq_absQM31_tr]; rfl
  · -- kind = 2 (factor 1)
    have h2 : mkUsize 2 (by omega) = 2#usize := UScalar.eq_of_val_eq (by simp)
    rw [h2]; unfold ProverAspis.weights.Weights.raw; simp only [show (2#usize : Usize).val = 2 from rfl]
    rw [ite_eq_left (by simp [UScalar.le_equiv]),
      ite_eq_left (by simp [UScalar.le_equiv]), hv, pa_variant_s2_ne_d, bind_ok]
    rw [ite_eq_right (by decide), ite_eq_left (by simp [UScalar.lt_equiv])]
    have hsub : Usize.wrapping_sub 2#usize 1#usize = 1#usize := UScalar.eq_of_val_eq (by rw [usize_sub_val _ _ (by decide)]; decide)
    rw [hsub]; simp only [Aeneas.Std.lift, bind_ok]
    have hidx1 : Array.index_usize w.factors 1#usize = ok (arrayAt w.factors ⟨1, by decide⟩) :=
      array_index_usize_ok w.factors 1#usize (by decide)
    rw [hidx1, bind_ok]
    obtain ⟨q, hq, cq, eq⟩ := pa_raw_factor_product_refines (arrayAt w.factors ⟨1, by decide⟩)
      (fun d m => by have h := hf ⟨1, by decide⟩ d m; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray] at h; exact h) idx hidx
    refine ⟨q, hq, cq, ?_⟩
    rw [eq]; apply Finset.prod_congr rfl; intro d _
    unfold weightsFactorAbs; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray, absKQ_eq_absQM31_tr]; rfl
  · -- kind = 3 (factor 2)
    have h3 : mkUsize 3 (by omega) = 3#usize := UScalar.eq_of_val_eq (by simp)
    rw [h3]; unfold ProverAspis.weights.Weights.raw; simp only [show (3#usize : Usize).val = 3 from rfl]
    rw [ite_eq_left (by simp [UScalar.le_equiv]),
      ite_eq_left (by simp [UScalar.le_equiv]), hv, pa_variant_s2_ne_d, bind_ok]
    rw [ite_eq_right (by decide), ite_eq_left (by simp [UScalar.lt_equiv])]
    have hsub : Usize.wrapping_sub 3#usize 1#usize = 2#usize := UScalar.eq_of_val_eq (by rw [usize_sub_val _ _ (by decide)]; decide)
    rw [hsub]; simp only [Aeneas.Std.lift, bind_ok]
    have hidx2 : Array.index_usize w.factors 2#usize = ok (arrayAt w.factors ⟨2, by decide⟩) :=
      array_index_usize_ok w.factors 2#usize (by decide)
    rw [hidx2, bind_ok]
    obtain ⟨q, hq, cq, eq⟩ := pa_raw_factor_product_refines (arrayAt w.factors ⟨2, by decide⟩)
      (fun d m => by have h := hf ⟨2, by decide⟩ d m; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray] at h; exact h) idx hidx
    refine ⟨q, hq, cq, ?_⟩
    rw [eq]; apply Finset.prod_congr rfl; intro d _
    unfold weightsFactorAbs; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray, absKQ_eq_absQM31_tr]; rfl
  · -- kind = 4 (Libra)
    have h4 : mkUsize 4 (by omega) = 4#usize := UScalar.eq_of_val_eq (by simp)
    rw [h4]; unfold ProverAspis.weights.Weights.raw; simp only [show (4#usize : Usize).val = 4 from rfl]
    by_cases h56 : idx.val < 56
    · rw [ite_eq_left (by change idx.val < 56; omega)]
      have hdiv : idx / 28#usize = ok (mkUsize (idx.val / 28) (by omega)) :=
        usize_div_ok idx 28#usize (by omega) (by decide)
      have hmod : idx % 28#usize = ok (mkUsize (idx.val % 28) (by omega)) :=
        usize_rem_ok idx 28#usize (by omega) (by decide)
      have hidx_e : Array.index_usize w.extra (mkUsize (idx.val / 28) (by omega)) =
          ok (arrayAt w.extra ⟨idx.val / 28, by change _ < 2; omega⟩) := by
        rw [array_index_usize_ok w.extra (mkUsize (idx.val / 28) (by omega)) (by rw [mkUsize_val]; change _ < 2; omega)]
        exact congrArg ok (congrArg (arrayAt w.extra) (Fin.ext (mkUsize_val (idx.val / 28) (by omega))))
      have ce : PVQM31.CanonQM31 (arrayAt w.extra ⟨idx.val / 28, by change _ < 2; omega⟩) := by
        have h := hx ⟨idx.val / 28, by change _ < 2; omega⟩
        rw [show (trWeights w).extra = mapArray trQM31 w.extra from rfl, arrayAt_mapArray] at h
        exact h
      have hcast_val : (UScalar.cast .U64 (mkUsize (idx.val % 28) (by omega))).val = idx.val % 28 := by
        simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
        change (mkUsize (idx.val % 28) (by omega)).val % 2 ^ 64 = idx.val % 28
        rw [mkUsize_val]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨res, hres, cres, eres⟩ := pa_qm31_pow_refines (arrayAt w.extra ⟨idx.val / 28, by change _ < 2; omega⟩) ce
        (UScalar.cast .U64 (mkUsize (idx.val % 28) (by omega)))
      refine ⟨res, ?_, cres, ?_⟩
      · rw [hdiv, bind_ok, hidx_e, bind_ok, hmod, bind_ok]
        simp only [Aeneas.Std.lift, bind_ok]
        exact hres
      · rw [dite_eq_left h56, eres, hcast_val, show (trWeights w).extra = mapArray trQM31 w.extra from rfl, arrayAt_mapArray, absKQ_eq_absQM31_tr]
    · rw [ite_eq_right (by change ¬ idx.val < 56; omega)]
      exact ⟨ProverAspis.aspis_core.field.QM31.ZERO, rfl, hzero_c, by rw [dite_eq_right h56, hzero_abs]⟩
  · -- kind = 5 (factor 3)
    have h5 : mkUsize 5 (by omega) = 5#usize := UScalar.eq_of_val_eq (by simp)
    rw [h5]; unfold ProverAspis.weights.Weights.raw; simp only [show (5#usize : Usize).val = 5 from rfl]
    rw [ite_eq_left (by simp [UScalar.le_equiv]),
      ite_eq_right (by simp [UScalar.le_equiv]),
      ite_eq_right (by simp [UScalar.lt_equiv])]
    have hsub : Usize.wrapping_sub 5#usize 2#usize = 3#usize := UScalar.eq_of_val_eq (by rw [usize_sub_val _ _ (by decide)]; decide)
    rw [hsub]; simp only [Aeneas.Std.lift, bind_ok]
    have hidx3 : Array.index_usize w.factors 3#usize = ok (arrayAt w.factors ⟨3, by decide⟩) :=
      array_index_usize_ok w.factors 3#usize (by decide)
    rw [hidx3, bind_ok]
    obtain ⟨q, hq, cq, eq⟩ := pa_raw_factor_product_refines (arrayAt w.factors ⟨3, by decide⟩)
      (fun d m => by have h := hf ⟨3, by decide⟩ d m; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray] at h; exact h) idx hidx
    refine ⟨q, hq, cq, ?_⟩
    rw [eq]; apply Finset.prod_congr rfl; intro d _
    unfold weightsFactorAbs; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray, absKQ_eq_absQM31_tr]; rfl
  · -- kind = 6 (factor 4)
    have h6 : mkUsize 6 (by omega) = 6#usize := UScalar.eq_of_val_eq (by simp)
    rw [h6]; unfold ProverAspis.weights.Weights.raw; simp only [show (6#usize : Usize).val = 6 from rfl]
    rw [ite_eq_left (by simp [UScalar.le_equiv]),
      ite_eq_right (by simp [UScalar.le_equiv]),
      ite_eq_right (by simp [UScalar.lt_equiv])]
    have hsub : Usize.wrapping_sub 6#usize 2#usize = 4#usize := UScalar.eq_of_val_eq (by rw [usize_sub_val _ _ (by decide)]; decide)
    rw [hsub]; simp only [Aeneas.Std.lift, bind_ok]
    have hidx4 : Array.index_usize w.factors 4#usize = ok (arrayAt w.factors ⟨4, by decide⟩) :=
      array_index_usize_ok w.factors 4#usize (by decide)
    rw [hidx4, bind_ok]
    obtain ⟨q, hq, cq, eq⟩ := pa_raw_factor_product_refines (arrayAt w.factors ⟨4, by decide⟩)
      (fun d m => by have h := hf ⟨4, by decide⟩ d m; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray] at h; exact h) idx hidx
    refine ⟨q, hq, cq, ?_⟩
    rw [eq]; apply Finset.prod_congr rfl; intro d _
    unfold weightsFactorAbs; rw [show (trWeights w).factors = mapArray (mapArray (mapArray trQM31)) w.factors from rfl, arrayAt_mapArray, arrayAt_mapArray, arrayAt_mapArray, absKQ_eq_absQM31_tr]; rfl

private theorem pa_weights_powers_refines (N : Usize) (hN : N.val ≤ 8)
    (a : ProverAspis.aspis_core.field.wide_exact.WideExact) (ha : CanonWide a) :
    ∃ p : Array ProverAspis.aspis_core.field.wide_exact.WideExact N,
      ProverAspis.weights.powers N a = ok p ∧
      (∀ k : Fin N.val, CanonWide (arrayAt p k)) ∧
      (∀ k : Fin N.val, absEW (arrayAt p k) = (absEW a) ^ k.val) := by
  obtain ⟨px, hpx, cpx⟩ := AspisRefine.Relation.powers_refines N (by scalar_tac) (trWideExact a) (canonE_trWideExact a ha)
  obtain ⟨p, hpa, htr, _⟩ := pa_weights_powers_rev N a ha px hpx
  refine ⟨p, hpa, fun k => ?_, fun k => ?_⟩
  · have htr_k : trWideExact (arrayAt p k) = arrayAt px k := by
      rw [← htr]; exact (arrayAt_mapArray trWideExact p k).symm
    exact canonWide_of_tr _ (htr_k ▸ (cpx k).1)
  · have htr_k : trWideExact (arrayAt p k) = arrayAt px k := by
      rw [← htr]; exact (arrayAt_mapArray trWideExact p k).symm
    rw [← absE_trWideExact, htr_k, (cpx k).2, absE_trWideExact]

-- expensive: unfolding the dual-raw loop step (whnf and simp over the translated loop body)
set_option maxHeartbeats 400000 in
private theorem pa_dual_raw_loop0_refines
    (w : ProverAspis.weights.Weights) (hv : w.variant = ProverAspis.transport.Variant.S2)
    (hf : weightsFactorCanon (trWeights w).factors)
    (hx : ∀ k : Fin 2, AspisRefine.CanonQM31 (arrayAt (trWeights w).extra k))
    (kind : Fin 7) (j : Fin 64)
    (p0 p1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize)
    (a0 a1 : AspisWideTower.WideExact)
    (hp0 : ∀ k : Fin 4, CanonWide (arrayAt p0 k) ∧ absEW (arrayAt p0 k) = a0 ^ k.val)
    (hp1 : ∀ k : Fin 4, CanonWide (arrayAt p1 k) ∧ absEW (arrayAt p1 k) = a1 ^ k.val) :
    let ku := mkUsize (kind.val) (by omega)
    let ju := mkUsize (j.val) (by omega)
    ∃ sum : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.weights.Weights.dual_raw_loop0 { start := 0#usize, «end» := 16#usize }
        w ku ju p0 p1 16#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO = ok sum ∧
      CanonWide sum ∧
      absEW sum = ∑ s : Fin 16,
        a0 ^ ((4 - s.val % 4) % 4) * a1 ^ ((4 - s.val / 4) % 4) *
        algebraMap QM31Exact AspisWideTower.WideExact
          (match kind with
          | ⟨0, _⟩ => if AspisWeightsInactive.inactiveAt j s then 1 else 0
          | ⟨4, _⟩ => if h56 : 16 * j.val + s.val < 56 then
              (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨(16 * j.val + s.val) / 28, by change _ < 2; omega⟩)) ^ ((16 * j.val + s.val) % 28) else 0
          | ⟨k, hk⟩ =>
            let k' : Fin 5 := ⟨if k < 4 then k - 1 else k - 2, by split_ifs <;> omega⟩
            ∏ d : Fin 5, weightsFactorAbs (trWeights w).factors k' d ⟨((16 * j.val + s.val) / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩) := by
  intro ku ju
  have hperm : ∀ m : Fin 4,
      (ProverAspis.weights.PERM.val[m.val]'(by simp [ProverAspis.weights.PERM])).val = (4 - m.val) % 4 := by
    intro m; fin_cases m <;> dsimp only <;> simp [ProverAspis.weights.PERM]
  have aux : ∀ (rem : Nat) (s : Usize) (acc : ProverAspis.aspis_core.field.wide_exact.WideExact),
      s.val + rem = 16 → CanonWide acc →
      ∃ sum : ProverAspis.aspis_core.field.wide_exact.WideExact,
        ProverAspis.weights.Weights.dual_raw_loop0 { start := s, «end» := 16#usize }
          w ku ju p0 p1 16#usize acc = ok sum ∧
        CanonWide sum ∧
        absEW sum = absEW acc + ∑ t ∈ Finset.Ico s.val 16,
          if ht : t < 16 then
            a0 ^ ((4 - t % 4) % 4) * a1 ^ ((4 - t / 4) % 4) *
            algebraMap QM31Exact AspisWideTower.WideExact
              (match kind with
              | ⟨0, _⟩ => if AspisWeightsInactive.inactiveAt j ⟨t, ht⟩ then 1 else 0
              | ⟨4, _⟩ => if h56 : 16 * j.val + t < 56 then
                  (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨(16 * j.val + t) / 28, by change _ < 2; omega⟩)) ^ ((16 * j.val + t) % 28) else 0
              | ⟨k, hk⟩ =>
                let k' : Fin 5 := ⟨if k < 4 then k - 1 else k - 2, by split_ifs <;> omega⟩
                ∏ d : Fin 5, weightsFactorAbs (trWeights w).factors k' d ⟨((16 * j.val + t) / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩)
          else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro s acc hsum hacc
      have hs16 : s.val = 16 := by omega
      refine ⟨acc, ?_, hacc, by simp [hs16]⟩
      unfold ProverAspis.weights.Weights.dual_raw_loop0
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.weights.Weights.dual_raw_loop0.body; dsimp only
      have hnext := range_next_none s 16#usize (by rw [hs16, show (16#usize : Usize).val = 16 from rfl]; omega)
      rw [hnext, bind_ok]; exact bind_ok _ _
    | succ r ih =>
      intro s acc hsum hacc
      have hs16 : s.val < 16 := by omega
      let s1 := mkUsize ((s.val + 1)) (by omega)
      have hnext := range_next_some s 16#usize hs16 (by decide)
      have hmod4 : s % 4#usize = ok (mkUsize (s.val % 4) (by omega)) :=
        usize_rem_ok s 4#usize (by omega) (by decide)
      have hdiv4 : s / 4#usize = ok (mkUsize (s.val / 4) (by omega)) :=
        usize_div_ok s 4#usize (by omega) (by decide)
      have hi1 : Array.index_usize ProverAspis.weights.PERM (mkUsize (s.val % 4) (by omega)) =
          ok (ProverAspis.weights.PERM.val[s.val % 4]'(by simp [ProverAspis.weights.PERM]; omega)) := by
        have h := array_index_usize_ok ProverAspis.weights.PERM (mkUsize (s.val % 4) (by omega)) (by rw [mkUsize_val]; change _ < 4; omega)
        rw [h]; rfl
      have hi3 : Array.index_usize ProverAspis.weights.PERM (mkUsize (s.val / 4) (by omega)) =
          ok (ProverAspis.weights.PERM.val[s.val / 4]'(by simp [ProverAspis.weights.PERM]; omega)) := by
        have h := array_index_usize_ok ProverAspis.weights.PERM (mkUsize (s.val / 4) (by omega)) (by rw [mkUsize_val]; change _ < 4; omega)
        rw [h]; rfl
      have hp0_idx : Array.index_usize p0 (ProverAspis.weights.PERM.val[s.val % 4]'(by simp [ProverAspis.weights.PERM]; omega)) =
          ok (arrayAt p0 ⟨(4 - s.val % 4) % 4, Nat.mod_lt _ (by decide)⟩) := by
        have hpm := hperm ⟨s.val % 4, Nat.mod_lt _ (by decide)⟩
        have h := array_index_usize_ok p0 (ProverAspis.weights.PERM.val[s.val % 4]'(by simp [ProverAspis.weights.PERM]; omega)) (by rw [hpm]; change _ < 4; exact Nat.mod_lt _ (by decide))
        rw [h]; congr 1; exact congrArg (arrayAt p0) (Fin.ext hpm)
      have hp1_idx : Array.index_usize p1 (ProverAspis.weights.PERM.val[s.val / 4]'(by simp [ProverAspis.weights.PERM]; omega)) =
          ok (arrayAt p1 ⟨(4 - s.val / 4) % 4, Nat.mod_lt _ (by decide)⟩) := by
        have hpm := hperm ⟨s.val / 4, by omega⟩
        have h := array_index_usize_ok p1 (ProverAspis.weights.PERM.val[s.val / 4]'(by simp [ProverAspis.weights.PERM]; omega)) (by rw [hpm]; change _ < 4; exact Nat.mod_lt _ (by decide))
        rw [h]; congr 1; exact congrArg (arrayAt p1) (Fin.ext hpm)
      let w0 := arrayAt p0 ⟨(4 - s.val % 4) % 4, Nat.mod_lt _ (by decide)⟩
      let w1 := arrayAt p1 ⟨(4 - s.val / 4) % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨pp, hpp_pa, hpp_x1, cpp⟩ := pa_wide_mul_eq_x1 w0 w1 (hp0 _).1 (hp1 _).1
      have epp : absEW pp = a0 ^ ((4 - s.val % 4) % 4) * a1 ^ ((4 - s.val / 4) % 4) := by
        obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.wide_mul_refines (trWideExact w0) (trWideExact w1)
          (canonE_trWideExact w0 (hp0 _).1) (canonE_trWideExact w1 (hp1 _).1)
        have htr : trWideExact pp = zx := Result.ok_injective (hpp_x1.symm.trans hzx)
        rw [← absE_trWideExact pp, htr, ezx, absE_trWideExact, absE_trWideExact, (hp0 _).2, (hp1 _).2]
      have hidx_val : (Usize.wrapping_add (Usize.wrapping_mul 16#usize ju) s).val = 16 * j.val + s.val := by
        have hj64 : j.val < 64 := j.isLt
        have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
          have := PlatformWord.uscalar_usize_max_ge
          simp only [UScalar.size_def, UScalar.max_def] at *; omega
        rw [Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq,
          show (16#usize : Usize).val = 16 from rfl,
          show ju.val = j.val from mkUsize_val _ _,
          Nat.mod_eq_of_lt (by omega : 16 * j.val < UScalar.size .Usize),
          Nat.mod_eq_of_lt (by omega : 16 * j.val + s.val < UScalar.size .Usize)]
      have hidx_lt : (Usize.wrapping_add (Usize.wrapping_mul 16#usize ju) s).val < 1024 := by omega
      obtain ⟨q, hq, cq, eq⟩ := pa_weights_raw_refines w hv hf hx kind
        (Usize.wrapping_add (Usize.wrapping_mul 16#usize ju) s) hidx_lt
      obtain ⟨mq, hmq_pa, hmq_x1, cmq⟩ := pa_wide_mul_qm31_eq_x1 pp q cpp cq
      have emq : absEW mq = absEW pp * algebraMap QM31Exact AspisWideTower.WideExact (absKQ q) := by
        obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.wide_mul_qm31_refines (trWideExact pp) (trQM31 q)
          (canonE_trWideExact pp cpp)
        have htr : trWideExact mq = zx := Result.ok_injective (hmq_x1.symm.trans hzx)
        rw [← absE_trWideExact mq, htr, ezx, absE_trWideExact, ← absKQ_eq_absQM31_tr]
      obtain ⟨zx_add, hzx_add, czx_add, ezx_add⟩ := AspisRefine.wide_add_refines (trWideExact acc) (trWideExact mq)
        (canonE_trWideExact acc hacc) (canonE_trWideExact mq cmq)
      rw [pa_wide_add_eq_x1 acc mq] at hzx_add
      cases hadd : ProverAspis.aspis_core.field.wide_exact.WideExact.add acc mq with
      | vis e k => rw [hadd] at hzx_add; simp [mapRes] at hzx_add
      | div => rw [hadd] at hzx_add; simp [mapRes] at hzx_add
      | ret sum1 =>
        rw [hadd, mapRes_ok] at hzx_add
        have htr_sum1 : trWideExact sum1 = zx_add := Result.ok_injective hzx_add
        have csum1 : CanonWide sum1 := canonWide_of_tr sum1 (htr_sum1 ▸ czx_add)
        have esum1 : absEW sum1 = absEW acc + absEW mq := by
          rw [← absE_trWideExact sum1, htr_sum1, ezx_add, absE_trWideExact, absE_trWideExact]
        obtain ⟨sum, hsum_ok, csum, esum⟩ := ih s1 sum1 (by dsimp only [s1]; rw [mkUsize_val]; omega) csum1
        refine ⟨sum, ?_, csum, ?_⟩
        · have hbody : ProverAspis.weights.Weights.dual_raw_loop0.body w ku ju p0 p1 16#usize
              { start := s, «end» := 16#usize } acc =
              ok (ControlFlow.cont (({ start := s1, «end» := 16#usize } : core.ops.range.Range Usize), sum1)) := by
            unfold ProverAspis.weights.Weights.dual_raw_loop0.body
            rw [hnext, bind_ok]
            simp! only [hmod4, hi1, hp0_idx, hdiv4, hi3, hp1_idx, Aeneas.Std.lift, bind_ok]
            dsimp only [w0, w1] at hpp_pa
            dsimp only [ku, s1]
            rw [hpp_pa, bind_ok, hq, bind_ok, hmq_pa, bind_ok, hadd, bind_ok]
          unfold ProverAspis.weights.Weights.dual_raw_loop0 at hsum_ok ⊢
          rw [loop.eq_1]; dsimp only
          rw [hbody, bind_ok]; dsimp only
          exact hsum_ok
        · rw [esum, esum1, emq, epp, eq, add_assoc]
          congr 1
          rw [← Finset.add_sum_erase (Finset.Ico s.val 16) _ (Finset.left_mem_Ico.mpr hs16)]
          simp only [dite_eq_left hs16, hidx_val]
          have hdiv16 : (16 * j.val + s.val) / 16 = j.val := by omega
          have hmod16 : (16 * j.val + s.val) % 16 = s.val := by omega
          congr 1
          · congr 1; congr 1
            fin_cases kind <;> dsimp only
            · have hin : AspisWeightsInactive.inactiveAt ⟨(16 * j.val + s.val) / 16, by omega⟩ ⟨(16 * j.val + s.val) % 16, Nat.mod_lt _ (by decide)⟩ =
                  AspisWeightsInactive.inactiveAt j ⟨s.val, hs16⟩ := by
                congr 1
                · exact Fin.ext hdiv16
                · exact Fin.ext hmod16
              rw [hin]
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t; simp only [Finset.mem_erase, Finset.mem_Ico, s1, mkUsize_val]; omega
  have hzero_c := pa_wide_zero_canon
  have hzero_abs := pa_wide_zero_abs
  obtain ⟨sum, hsum, csum, esum⟩ := aux 16 0#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO rfl hzero_c
  refine ⟨sum, hsum, csum, ?_⟩
  rw [esum, hzero_abs, zero_add]
  rw [show (0#usize : Usize).val = 0 from rfl, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro s _
  simp only [s.isLt, _root_.dite_true]
  apply congrArg (fun x : QM31Exact =>
    a0 ^ ((4 - s.val % 4) % 4) * a1 ^ ((4 - s.val / 4) % 4) *
      algebraMap QM31Exact AspisWideTower.WideExact x)
  fin_cases kind <;> rfl

private theorem pa_dual_raw_loop1_two (a0 a1 : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (sum : ProverAspis.aspis_core.field.wide_exact.WideExact) (csum : CanonWide sum) :
    let al := Array.to_slice (Array.make 2#usize [a0, a1])
    ∃ out : ProverAspis.aspis_core.field.wide_exact.WideExact,
      (do let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter al
          ProverAspis.weights.Weights.dual_raw_loop1 iter sum) = ok out ∧
      CanonWide out ∧
      absEW out = (AspisR1.RoundPairing.quarter : AspisWideTower.WideExact) * AspisR1.RoundPairing.quarter * absEW sum := by
  intro al
  have hq_abs : AspisRefine.absM31 AspisX1.aspis_r1_cost_probe.weights.QUARTER = (4 : M31Exact)⁻¹ := by
    have h4 : (4 : M31Exact) * AspisRefine.absM31 AspisX1.aspis_r1_cost_probe.weights.QUARTER = 1 := by
      unfold AspisRefine.absM31 AspisX1.aspis_r1_cost_probe.weights.QUARTER
      decide
    exact eq_inv_of_mul_eq_one_right h4
  have hmul1 : ∀ x : ProverAspis.aspis_core.field.wide_exact.WideExact, CanonWide x →
      ∃ y, ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31 x ProverAspis.weights.QUARTER = ok y ∧
        CanonWide y ∧ absEW y = (AspisR1.RoundPairing.quarter : AspisWideTower.WideExact) * absEW x := by
    intro x hx
    obtain ⟨yx, hyx, cyx, eyx⟩ := AspisRefine.wide_mul_m31_refines (trWideExact x)
      AspisX1.aspis_r1_cost_probe.weights.QUARTER (canonE_trWideExact x hx)
    rw [← pa_weights_QUARTER_eq_x1, pa_wide_mul_m31_eq_x1] at hyx
    cases hpa : ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31 x ProverAspis.weights.QUARTER with
    | vis e k => rw [hpa] at hyx; simp [mapRes] at hyx
    | div => rw [hpa] at hyx; simp [mapRes] at hyx
    | ret y =>
      rw [hpa, mapRes_ok] at hyx
      have htr : trWideExact y = yx := Result.ok_injective hyx
      refine ⟨y, rfl, canonWide_of_tr y (htr ▸ cyx), ?_⟩
      rw [← absE_trWideExact y, htr, eyx, absE_trWideExact, mul_comm]
      congr 1
      exact AspisRefine.weights_quarter_map ((algebraMap QM31Exact AspisWideTower.WideExact).comp ((algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)))
  obtain ⟨y1, hy1, cy1, ey1⟩ := hmul1 sum csum
  obtain ⟨y2, hy2, cy2, ey2⟩ := hmul1 y1 cy1
  refine ⟨y2, ?_, cy2, by rw [ey2, ey1]; ring⟩
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    ProverAspis.weights.Weights.dual_raw_loop1
  simp only [al, Array.to_slice, bind_ok]
  have hlen2 : al.len.val = 2 := by simp [Slice.len, al, Array.to_slice, Array.make]
  have hstep0 : ProverAspis.weights.Weights.dual_raw_loop1.body { slice := al, i := 0 } sum =
      ok (.cont ({ slice := al, i := 1 }, y1)) := by
    unfold ProverAspis.weights.Weights.dual_raw_loop1.body core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (by simp [hlen2] : 0 < al.len.val)]
    simp only [bind_ok, hy1]; rfl
  have hstep1 : ProverAspis.weights.Weights.dual_raw_loop1.body { slice := al, i := 1 } y1 =
      ok (.cont ({ slice := al, i := 2 }, y2)) := by
    unfold ProverAspis.weights.Weights.dual_raw_loop1.body core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (by simp [hlen2] : 1 < al.len.val)]
    simp only [bind_ok, hy2]; rfl
  have hstep2 : ProverAspis.weights.Weights.dual_raw_loop1.body { slice := al, i := 2 } y2 =
      ok (.done y2) := by
    unfold ProverAspis.weights.Weights.dual_raw_loop1.body core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_right (by simp [hlen2] : ¬ 2 < al.len.val)]
    simp only [bind_ok]; rfl
  change loop (fun x => ProverAspis.weights.Weights.dual_raw_loop1.body x.1 x.2) ({ slice := al, i := 0 }, sum) = ok y2
  rw [loop.eq_1]; dsimp only; rw [hstep0, bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [hstep1, bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [hstep2, bind_ok]

/-- Key algebraic identity: for every `kind : Fin 7` and `j : Fin 64`, `ProverAspis.weights.Weights.dual_raw`
computes the EXACT `weightsComputedParts` value at the Boolean basis point `boolArr6 j`! -/
private theorem weightsRowsTail_eval (f : Fin 5 → AspisWideTower.WideExact) (z : Fin 7 → AspisWideTower.WideExact) :
    weightsRowsTail f 5 0 z ⟨1, by decide⟩ = f ⟨0, by decide⟩ ∧
    weightsRowsTail f 5 0 z ⟨2, by decide⟩ = f ⟨1, by decide⟩ ∧
    weightsRowsTail f 5 0 z ⟨3, by decide⟩ = f ⟨2, by decide⟩ ∧
    weightsRowsTail f 5 0 z ⟨5, by decide⟩ = f ⟨3, by decide⟩ ∧
    weightsRowsTail f 5 0 z ⟨6, by decide⟩ = f ⟨4, by decide⟩ := by
  unfold weightsRowsTail; dsimp only
  unfold weightsRowsTail; dsimp only
  unfold weightsRowsTail; dsimp only
  unfold weightsRowsTail; dsimp only
  unfold weightsRowsTail; dsimp only
  simp only [weightsRowsTail, Function.update, weightsKind, ↓reduceDIte]
  exact ⟨by simp, by simp, by simp, by simp, by simp⟩

-- expensive: whnf and simp while unfolding the dual-raw vectors against weightsComputedParts
set_option maxHeartbeats 1200000 in
theorem pa_dual_raw_eq_weightsComputedParts
    (w : ProverAspis.weights.Weights) (hv : w.variant = ProverAspis.transport.Variant.S2)
    (hf : weightsFactorCanon (trWeights w).factors)
    (hx : ∀ k : Fin 2, AspisRefine.CanonQM31 (arrayAt (trWeights w).extra k))
    (a0 a1 : ProverAspis.aspis_core.field.wide_exact.WideExact) (ha0 : CanonWide a0) (ha1 : CanonWide a1)
    (kind : Fin 7) (j : Fin 64)
    (eq : FinalEqTable) (digits : Array (Array AspisX1.aspis_core.field.QM31 4#usize) 3#usize)
    (heq : ∀ k : Fin 64, AspisRefine.absQM31 (finalEqAt eq k.val) =
      eqw (RingHom.id QM31Exact) ((boolArr6 j).val.map AspisRefine.absQM31) k.val)
    (hdig : ∀ (d : Fin 3) (m : Fin 4),
      AspisRefine.absQM31 ((digits.val[d.val]'(by simp)).val[m.val]'(by simp)) =
      eqw (RingHom.id QM31Exact)
        [AspisRefine.absQM31 (finalChallengeAt (boolArr6 j) (2 * d.val)),
         AspisRefine.absQM31 (finalChallengeAt (boolArr6 j) (2 * d.val + 1))] m.val) :
    let ku := mkUsize (kind.val) (by omega)
    let ju := mkUsize (j.val) (by omega)
    let al := Array.to_slice (Array.make 2#usize [a0, a1])
    ∃ val : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.weights.Weights.dual_raw w ku ju al = ok val ∧
      CanonWide val ∧
      absEW val = weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits kind := by
  intro ku ju al
  obtain ⟨p0, hp0, cp0, ep0⟩ := pa_weights_powers_refines 4#usize (by decide) a0 ha0
  obtain ⟨p1, hp1, cp1, ep1⟩ := pa_weights_powers_refines 4#usize (by decide) a1 ha1
  obtain ⟨sum, hsum, csum, esum⟩ := pa_dual_raw_loop0_refines w hv hf hx kind j p0 p1 (absEW a0) (absEW a1)
    (fun k => ⟨cp0 k, ep0 k⟩) (fun k => ⟨cp1 k, ep1 k⟩)
  obtain ⟨out, hout_bind, cout, eout⟩ := pa_dual_raw_loop1_two a0 a1 sum csum
  have hdual_ok : ProverAspis.weights.Weights.dual_raw w ku ju al = ok out := by
    unfold ProverAspis.weights.Weights.dual_raw
    have hi0 : Slice.index_usize al 0#usize = ok a0 := by simp [Slice.index_usize, al, Array.to_slice]
    have hi1 : Slice.index_usize al 1#usize = ok a1 := by simp [Slice.index_usize, al, Array.to_slice]
    have hlen : Slice.len al = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, al, Array.to_slice]
    have hw16 : Usize.wrapping_shl 1#usize (UScalar.cast .U32 (Usize.wrapping_mul 2#usize 2#usize)) = 16#usize := by
      apply UScalar.eq_of_val_eq
      have hsz : 2 ^ 32 ≤ UScalar.size .Usize := by
        have := PlatformWord.uscalar_usize_max_ge
        simp only [UScalar.size_def, UScalar.max_def] at *; omega
      have hmul : (Usize.wrapping_mul 2#usize 2#usize).val = 4 := by
        rw [Usize.wrapping_mul_val_eq, show (2#usize : Usize).val = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hc : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize 2#usize)).val = 4 := by
        simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
        change (Usize.wrapping_mul 2#usize 2#usize).val % 2 ^ 32 = 4; rw [hmul]
      rw [usize_wrapping_shl_val 1#usize _ (by omega) (by rw [hc]; decide), hc]; decide
    simp only [hi0, hp0, hlen, ↓reduceIte, hi1, hp1, Aeneas.Std.lift, bind_ok, hw16]
    rw [show ku = mkUsize kind.val (by omega) from rfl, show ju = mkUsize j.val (by omega) from rfl, hsum, bind_ok]
    simpa [al] using hout_bind
  refine ⟨out, hdual_ok, cout, ?_⟩
  rw [eout, esum]
  have heq_delta : ∀ k : Fin 64, AspisRefine.absQM31 (arrayAt eq k) = if k = j then 1 else 0 := by
    intro k
    have h1 : arrayAt eq k = finalEqAt eq k.val := by
      unfold arrayAt finalEqAt
      have hlt : k.val < eq.val.length := by simp [k.isLt]
      simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [h1, heq k, eqw_boolArr6 j k]
  have hdig_delta : ∀ (d : Fin 3) (m : Fin 4),
      AspisRefine.absQM31 (arrayAt (arrayAt digits d) m) =
      if m.val = (j.val / 4 ^ d.val) % 4 then 1 else 0 := by
    intro d m
    have h1 : arrayAt (arrayAt digits d) m = (digits.val[d.val]'(by simp)).val[m.val]'(by simp) := rfl
    rw [h1, hdig d m, eqw_boolArr6_digit j d m]
  -- Helper to split `∑ s : Fin 16` into `∑ b : Fin 4, ∑ a : Fin 4` via `s = 4*b + a`
  have hsum16 : ∀ f : Fin 16 → AspisWideTower.WideExact,
      ∑ s : Fin 16, f s = ∑ b : Fin 4, ∑ a : Fin 4, f ⟨4 * b.val + a.val, by omega⟩ := by
    intro f
    have heq4 : (∑ s : Fin 16, f s) = ∑ p : Fin 4 × Fin 4, f ⟨4 * p.1.val + p.2.val, by omega⟩ := by
      let e : Equiv (Fin 16) (Fin 4 × Fin 4) :=
        { toFun := fun s => (⟨s.val / 4, by omega⟩, ⟨s.val % 4, Nat.mod_lt _ (by decide)⟩)
          invFun := fun p => ⟨4 * p.1.val + p.2.val, by omega⟩
          left_inv := fun s => Fin.ext (by dsimp; omega)
          right_inv := fun p => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
      exact Fintype.sum_equiv e _ _ (fun s => congrArg f (Fin.ext (by dsimp [e]; omega)))
    rw [heq4, Fintype.sum_prod_type]
  -- Case split on kind : Fin 7
  have hpart_factor : ∀ (k' : Fin 5),
      AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter *
        ∑ s : Fin 16,
          absEW a0 ^ ((4 - s.val % 4) % 4) * absEW a1 ^ ((4 - s.val / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact
            (∏ d : Fin 5, weightsFactorAbs (trWeights w).factors k' d ⟨((16 * j.val + s.val) / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩) =
      weightsRowContraction (trWeights w) (absEW a0) (absEW a1) digits k' := by
    intro k'
    unfold weightsRowContraction AspisWeightsFactors.scalarFactor
    have hprod3 :
        (∏ d : Fin 3, ∑ m : Fin 4,
          AspisRefine.absQM31 (arrayAt (arrayAt digits d) m) * weightsFactorAbs (trWeights w).factors k' ⟨d.val + 2, by omega⟩ m) =
        weightsFactorAbs (trWeights w).factors k' ⟨2, by decide⟩ ⟨(j.val / 1) % 4, Nat.mod_lt _ (by decide)⟩ *
        weightsFactorAbs (trWeights w).factors k' ⟨3, by decide⟩ ⟨(j.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ *
        weightsFactorAbs (trWeights w).factors k' ⟨4, by decide⟩ ⟨(j.val / 16) % 4, Nat.mod_lt _ (by decide)⟩ := by
      have hterm : ∀ d : Fin 3,
          (∑ m : Fin 4, AspisRefine.absQM31 (arrayAt (arrayAt digits d) m) *
            weightsFactorAbs (trWeights w).factors k' ⟨d.val + 2, by omega⟩ m) =
          weightsFactorAbs (trWeights w).factors k' ⟨d.val + 2, by omega⟩ ⟨(j.val / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩ := by
        intro d
        simp_rw [hdig_delta d, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single ⟨(j.val / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩]
        · simp
        · intro m _ hne; rw [ite_eq_right (fun h => hne (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      rw [Fin.prod_univ_three]; rfl
    rw [hprod3, hsum16]
    have hinner : ∀ (b a : Fin 4),
        (∏ d : Fin 5, weightsFactorAbs (trWeights w).factors k' d
          ⟨((16 * j.val + (4 * b.val + a.val)) / 4 ^ d.val) % 4, Nat.mod_lt _ (by decide)⟩) =
        weightsFactorAbs (trWeights w).factors k' ⟨0, by decide⟩ a *
        weightsFactorAbs (trWeights w).factors k' ⟨1, by decide⟩ b *
        (weightsFactorAbs (trWeights w).factors k' ⟨2, by decide⟩ ⟨(j.val / 1) % 4, Nat.mod_lt _ (by decide)⟩ *
         weightsFactorAbs (trWeights w).factors k' ⟨3, by decide⟩ ⟨(j.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ *
         weightsFactorAbs (trWeights w).factors k' ⟨4, by decide⟩ ⟨(j.val / 16) % 4, Nat.mod_lt _ (by decide)⟩) := by
      intro b a
      rw [Fin.prod_univ_five]
      have hd0 : (16 * j.val + (4 * b.val + a.val)) % 4 = a.val := by omega
      have hd1 : ((16 * j.val + (4 * b.val + a.val)) / 4) % 4 = b.val := by omega
      have hd2 : ((16 * j.val + (4 * b.val + a.val)) / 16) % 4 = (j.val / 1) % 4 := by omega
      have hd3 : ((16 * j.val + (4 * b.val + a.val)) / 64) % 4 = (j.val / 4) % 4 := by omega
      have hd4 : ((16 * j.val + (4 * b.val + a.val)) / 256) % 4 = (j.val / 16) % 4 := by omega
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        pow_zero, Nat.div_one, pow_one,
        show (4 : Nat) ^ 2 = 16 by decide, show (4 : Nat) ^ 3 = 64 by decide, show (4 : Nat) ^ 4 = 256 by decide]
      have hf0 : (⟨(16 * j.val + (4 * b.val + a.val)) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = a := Fin.ext hd0
      have hf1 : (⟨(16 * j.val + (4 * b.val + a.val)) / 4 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = b := Fin.ext hd1
      have hf2 : (⟨(16 * j.val + (4 * b.val + a.val)) / 16 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simp only [Nat.div_one] at hd2; exact hd2)
      have hf3 : (⟨(16 * j.val + (4 * b.val + a.val)) / 64 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨(j.val / 4) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext hd3
      have hf4 : (⟨(16 * j.val + (4 * b.val + a.val)) / 256 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨(j.val / 16) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext hd4
      have h0_5 : (0 : Fin 5) = ⟨0, by decide⟩ := rfl
      have h1_5 : (1 : Fin 5) = ⟨1, by decide⟩ := rfl
      have h2_5 : (2 : Fin 5) = ⟨2, by decide⟩ := rfl
      have h3_5 : (3 : Fin 5) = ⟨3, by decide⟩ := rfl
      have h4_5 : (4 : Fin 5) = ⟨4, by decide⟩ := rfl
      rw [hf0, hf1, hf2, hf3, hf4, h0_5, h1_5, h2_5, h3_5, h4_5]; ring
    simp_rw [hinner, map_mul, show ∀ b a : Fin 4, (4 * b.val + a.val) % 4 = a.val by intro b a; omega,
      show ∀ b a : Fin 4, (4 * b.val + a.val) / 4 = b.val by intro b a; omega]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    change _ = _
    have h0_eq : (⟨0, by decide⟩ : Fin 5) = (0 : Fin 5) := rfl
    have h1_eq : (⟨1, by decide⟩ : Fin 5) = (1 : Fin 5) := rfl
    rw [h0_eq, h1_eq]
    generalize algebraMap QM31Exact AspisWideTower.WideExact (weightsFactorAbs (trWeights w).factors k' 0 a) = fa
    generalize algebraMap QM31Exact AspisWideTower.WideExact (weightsFactorAbs (trWeights w).factors k' 1 b) = fb
    generalize algebraMap QM31Exact AspisWideTower.WideExact (weightsFactorAbs (trWeights w).factors k' ⟨2, by decide⟩ ⟨(j.val / 1) % 4, Nat.mod_lt _ (by decide)⟩) = fc2
    generalize algebraMap QM31Exact AspisWideTower.WideExact (weightsFactorAbs (trWeights w).factors k' ⟨3, by decide⟩ ⟨(j.val / 4) % 4, Nat.mod_lt _ (by decide)⟩) = fc3
    generalize algebraMap QM31Exact AspisWideTower.WideExact (weightsFactorAbs (trWeights w).factors k' ⟨4, by decide⟩ ⟨(j.val / 16) % 4, Nat.mod_lt _ (by decide)⟩) = fc4
    generalize (AspisR1.RoundPairing.quarter : AspisWideTower.WideExact) = q
    generalize (absEW a0) ^ ((4 - a.val) % 4) = pa
    generalize (absEW a1) ^ ((4 - b.val) % 4) = pb
    ring
  fin_cases kind <;> dsimp only
  · -- kind = 0 (inactive)
    simp only [weightsComputedParts, Function.update_of_ne (by decide : (0 : Fin 7) ≠ 4), Function.update_self]
    unfold AspisWeightsInactive.groupedInactiveTensor AspisWeightsComponents.inactiveTensor
    rw [hsum16]
    apply congrArg (fun x : AspisWideTower.WideExact => AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter * x)
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have hm1 : (4 * b.val + a.val) % 4 = a.val := by omega
    have hd1 : (4 * b.val + a.val) / 4 = b.val := by omega
    rw [hm1, hd1]
    have hmc : AspisWeightsInactive.maskColumn
        (AspisWeightsInactive.groupSum (fun k : Fin 64 => algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt eq k))))
        ⟨4 * b.val + a.val, by omega⟩ =
        if AspisWeightsInactive.inactiveAt j ⟨4 * b.val + a.val, by omega⟩ then (1 : AspisWideTower.WideExact) else 0 := by
      have hgs : ∀ g : Fin 12,
          AspisWeightsInactive.groupSum (fun k : Fin 64 => algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt eq k))) g =
          if AspisWeightsInactive.group j = g then (1 : AspisWideTower.WideExact) else 0 := by
        intro g
        unfold AspisWeightsInactive.groupSum
        simp_rw [heq_delta, apply_ite (algebraMap QM31Exact AspisWideTower.WideExact), map_one, map_zero]
        rw [Finset.sum_eq_single j]
        · simp [eq_comm]
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold AspisWeightsInactive.maskColumn
      simp_rw [hgs]
      rw [Finset.sum_eq_single (AspisWeightsInactive.group j)]
      · simp only [↓reduceIte, AspisWeightsInactive.table j ⟨4 * b.val + a.val, by omega⟩]
      · intro g _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only; rw [hmc]
    split_ifs <;> simp <;> ring
  · -- kind = 1 (factor 0)
    have hrhs : weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits ⟨1, by decide⟩ =
        weightsRowContraction (trWeights w) (absEW a0) (absEW a1) digits ⟨0, by decide⟩ := by
      unfold weightsComputedParts
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact (weightsRowsTail_eval _ _).1
    rw [hrhs, ← hpart_factor ⟨0, by decide⟩]
    apply congrArg (fun f : Fin 16 → QM31Exact =>
      AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter *
        ∑ s : Fin 16, absEW a0 ^ ((4 - s.val % 4) % 4) * absEW a1 ^ ((4 - s.val / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact (f s))
    funext s; rfl
  · -- kind = 2 (factor 1)
    have hrhs : weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits ⟨2, by decide⟩ =
        weightsRowContraction (trWeights w) (absEW a0) (absEW a1) digits ⟨1, by decide⟩ := by
      unfold weightsComputedParts
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact (weightsRowsTail_eval _ _).2.1
    rw [hrhs, ← hpart_factor ⟨1, by decide⟩]
    apply congrArg (fun f : Fin 16 → QM31Exact =>
      AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter *
        ∑ s : Fin 16, absEW a0 ^ ((4 - s.val % 4) % 4) * absEW a1 ^ ((4 - s.val / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact (f s))
    funext s; rfl
  · -- kind = 3 (factor 2)
    have hrhs : weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits ⟨3, by decide⟩ =
        weightsRowContraction (trWeights w) (absEW a0) (absEW a1) digits ⟨2, by decide⟩ := by
      unfold weightsComputedParts
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact (weightsRowsTail_eval _ _).2.2.1
    rw [hrhs, ← hpart_factor ⟨2, by decide⟩]
    apply congrArg (fun f : Fin 16 → QM31Exact =>
      AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter *
        ∑ s : Fin 16, absEW a0 ^ ((4 - s.val % 4) % 4) * absEW a1 ^ ((4 - s.val / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact (f s))
    funext s; rfl
  · -- kind = 4 (Libra)
    have hrhs4 : weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits ⟨4, by decide⟩ =
        weightsLibraSum (trWeights w).extra (absEW a0) (absEW a1) eq := by
      unfold weightsComputedParts; simp [Function.update]
    rw [hrhs4]
    unfold weightsLibraSum
    by_cases hj4 : j.val < 4
    · have hsum_libra :
          (∑ k : Fin 4, algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt eq ⟨k.val, by change k.val < 64; omega⟩)) *
            AspisWeightsLibra.factored (absEW a0) (absEW a1)
              (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨0, by decide⟩)))
              (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨1, by decide⟩))) k) =
          AspisWeightsLibra.factored (absEW a0) (absEW a1)
            (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨0, by decide⟩)))
            (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨1, by decide⟩))) ⟨j.val, hj4⟩ := by
        rw [Finset.sum_eq_single ⟨j.val, hj4⟩]
        · have he : (⟨j.val, by omega⟩ : Fin 64) = j := Fin.ext rfl
          simp [heq_delta ⟨j.val, by omega⟩, he]
        · intro k _ hne
          have hne64 : (⟨k.val, by change k.val < 64; omega⟩ : Fin 64) ≠ j := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
          simp [heq_delta ⟨k.val, by omega⟩, hne64]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_libra]
      let alpha10 : Fin 10 → AspisWideTower.WideExact := fun i =>
        if i.val = 8 then algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨0, by decide⟩))
        else if i.val = 9 then algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨1, by decide⟩))
        else 0
      have hlib := AspisWeightsLibra.libraBlock_eq_factored alpha10 (absEW a0) (absEW a1) ⟨j.val, hj4⟩
      simp only [alpha10, show (⟨8, by decide⟩ : Fin 10).val = 8 from rfl, show (⟨9, by decide⟩ : Fin 10).val = 9 from rfl, show (8 : Fin 10).val = 8 from rfl, show (9 : Fin 10).val = 9 from rfl, ↓reduceIte, show (9 : Nat) ≠ 8 by decide] at hlib
      rw [← hlib]
      rw [AspisWeightsComponents.libraBlock, AspisWeightsTensor.dualFold_twice, hsum16]
      apply congrArg (fun x : AspisWideTower.WideExact => AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter * x)
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      have hm1 : (4 * b.val + a.val) % 4 = a.val := by omega
      have hd1 : (4 * b.val + a.val) / 4 = b.val := by omega
      have hch : (AspisR1.childIndex (AspisR1.childIndex (⟨j.val, j.isLt⟩ : Fin 64) b) a).val = 16 * j.val + (4 * b.val + a.val) := by
        simp [AspisR1.childIndex]; omega
      have hmatch_pos :
          absEW a0 ^ ((4 - (4 * b.val + a.val) % 4) % 4) * absEW a1 ^ ((4 - (4 * b.val + a.val) / 4) % 4) *
            algebraMap QM31Exact AspisWideTower.WideExact
              (if h56 : 16 * j.val + (4 * b.val + a.val) < 56 then
                (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨(16 * j.val + (4 * b.val + a.val)) / 28, by change _ < 2; omega⟩)) ^
                  ((16 * j.val + (4 * b.val + a.val)) % 28) else 0) =
          R0P.SemSource.libraWeight alpha10 (AspisR1.childIndex (AspisR1.childIndex (⟨j.val, j.isLt⟩ : Fin 64) b) a) *
            absEW a1 ^ ((4 - b.val) % 4) * absEW a0 ^ ((4 - a.val) % 4) := by
        unfold R0P.SemSource.libraWeight
        rw [hch, hm1, hd1]
        by_cases h56 : 16 * j.val + (4 * b.val + a.val) < 56
        · rw [dite_eq_left h56, ite_eq_left h56, map_pow]
          by_cases h28 : 16 * j.val + (4 * b.val + a.val) < 28
          · have hd0 : (16 * j.val + (4 * b.val + a.val)) / 28 = 0 := by omega
            have hm0 : (16 * j.val + (4 * b.val + a.val)) % 28 = 16 * j.val + (4 * b.val + a.val) := by omega
            have hidx0 : (⟨(16 * j.val + (4 * b.val + a.val)) / 28, by change _ < 2; omega⟩ : Fin 2) = ⟨0, by decide⟩ := Fin.ext hd0
            have ha8 : alpha10 8 = algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨0, by decide⟩)) := by
              simp only [alpha10, show (8 : Fin 10).val = 8 from rfl, ↓reduceIte]
            rw [ite_eq_left h28, hidx0, hm0, ha8]
            generalize (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨0, by decide⟩))) ^ (16 * j.val + (4 * b.val + a.val)) = lx
            generalize absEW a0 ^ ((4 - a.val) % 4) = pa
            generalize absEW a1 ^ ((4 - b.val) % 4) = pb
            ring
          · have hd1' : (16 * j.val + (4 * b.val + a.val)) / 28 = 1 := by omega
            have hm1' : (16 * j.val + (4 * b.val + a.val)) % 28 = 16 * j.val + (4 * b.val + a.val) - 28 := by omega
            have hidx1 : (⟨(16 * j.val + (4 * b.val + a.val)) / 28, by change _ < 2; omega⟩ : Fin 2) = ⟨1, by decide⟩ := Fin.ext hd1'
            have ha9 : alpha10 9 = algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨1, by decide⟩)) := by
              simp only [alpha10, show (9 : Fin 10).val = 9 from rfl, show (9 : Nat) ≠ 8 by decide, ↓reduceIte]
            rw [ite_eq_right h28, hidx1, hm1', ha9]
            generalize (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨1, by decide⟩))) ^ (16 * j.val + (4 * b.val + a.val) - 28) = lx
            generalize absEW a0 ^ ((4 - a.val) % 4) = pa
            generalize absEW a1 ^ ((4 - b.val) % 4) = pb
            ring
        · rw [dite_eq_right h56, ite_eq_right (by omega : ¬ (16 * j.val + (4 * b.val + a.val) < 28)), ite_eq_right h56, map_zero, mul_zero, zero_mul, zero_mul]
      rw [← hmatch_pos]
      apply congrArg (fun x : QM31Exact =>
        absEW a0 ^ ((4 - (4 * b.val + a.val) % 4) % 4) * absEW a1 ^ ((4 - (4 * b.val + a.val) / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact x)
      rfl
    · have hzero_r :
          (∑ k : Fin 4, algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt eq ⟨k.val, by change k.val < 64; omega⟩)) *
            AspisWeightsLibra.factored (absEW a0) (absEW a1)
              (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨0, by decide⟩)))
              (algebraMap QM31Exact AspisWideTower.WideExact (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨1, by decide⟩))) k) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hne64 : (⟨k.val, by change k.val < 64; omega⟩ : Fin 64) ≠ j := fun h => hj4 (by have hv := congrArg Fin.val h; change k.val = j.val at hv; have hk4 : k.val < 4 := k.isLt; omega)
        simp [heq_delta ⟨k.val, by omega⟩, hne64]
      rw [hzero_r]
      have hzero_l : ∀ s : Fin 16, ¬ (16 * j.val + s.val < 56) := fun s => by omega
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro s _
      apply mul_eq_zero_of_right
      rw [← map_zero (algebraMap QM31Exact AspisWideTower.WideExact)]
      apply congrArg (algebraMap QM31Exact AspisWideTower.WideExact)
      change (if h56 : 16 * j.val + s.val < 56 then
        (AspisRefine.absQM31 (arrayAt (trWeights w).extra ⟨(16 * j.val + s.val) / 28, by change _ < 2; omega⟩)) ^
          ((16 * j.val + s.val) % 28) else 0) = 0
      exact dite_eq_right (hzero_l s)
  · -- kind = 5 (factor 3)
    have hrhs : weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits ⟨5, by decide⟩ =
        weightsRowContraction (trWeights w) (absEW a0) (absEW a1) digits ⟨3, by decide⟩ := by
      unfold weightsComputedParts
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact (weightsRowsTail_eval _ _).2.2.2.1
    rw [hrhs, ← hpart_factor ⟨3, by decide⟩]
    apply congrArg (fun f : Fin 16 → QM31Exact =>
      AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter *
        ∑ s : Fin 16, absEW a0 ^ ((4 - s.val % 4) % 4) * absEW a1 ^ ((4 - s.val / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact (f s))
    funext s; rfl
  · -- kind = 6 (factor 4)
    have hrhs : weightsComputedParts (trWeights w) (absEW a0) (absEW a1) eq digits ⟨6, by decide⟩ =
        weightsRowContraction (trWeights w) (absEW a0) (absEW a1) digits ⟨4, by decide⟩ := by
      unfold weightsComputedParts
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact (weightsRowsTail_eval _ _).2.2.2.2
    rw [hrhs, ← hpart_factor ⟨4, by decide⟩]
    apply congrArg (fun f : Fin 16 → QM31Exact =>
      AspisR1.RoundPairing.quarter * AspisR1.RoundPairing.quarter *
        ∑ s : Fin 16, absEW a0 ^ ((4 - s.val % 4) % 4) * absEW a1 ^ ((4 - s.val / 4) % 4) *
          algebraMap QM31Exact AspisWideTower.WideExact (f s))
    funext s; rfl

private theorem pa_loop1_inner_refines
    (a : Array ProverAspis.aspis_core.field.wide_exact.WideExact 2#usize)
    (ha0 : CanonWide (arrayAt a ⟨0, by decide⟩)) (ha1 : CanonWide (arrayAt a ⟨1, by decide⟩))
    (w : ProverAspis.weights.Weights) (hv : w.variant = ProverAspis.transport.Variant.S2)
    (hf : weightsFactorCanon (trWeights w).factors)
    (hx : ∀ k : Fin 2, AspisRefine.CanonQM31 (arrayAt (trWeights w).extra k))
    (kp : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize)
    (kappa : AspisWideTower.WideExact)
    (hkp : ∀ k : Fin 7, CanonWide (arrayAt kp k) ∧ absEW (arrayAt kp k) = kappa ^ k.val)
    (j : Fin 64)
    (eq : FinalEqTable) (digits : Array (Array AspisX1.aspis_core.field.QM31 4#usize) 3#usize)
    (heq : ∀ k : Fin 64, AspisRefine.absQM31 (finalEqAt eq k.val) =
      eqw (RingHom.id QM31Exact) ((boolArr6 j).val.map AspisRefine.absQM31) k.val)
    (hdig : ∀ (d : Fin 3) (m : Fin 4),
      AspisRefine.absQM31 ((digits.val[d.val]'(by simp)).val[m.val]'(by simp)) =
      eqw (RingHom.id QM31Exact)
        [AspisRefine.absQM31 (finalChallengeAt (boolArr6 j) (2 * d.val)),
         AspisRefine.absQM31 (finalChallengeAt (boolArr6 j) (2 * d.val + 1))] m.val) :
    let ju := mkUsize (j.val) (by omega)
    ∃ res : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0 a w kp ju
        ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO 0#usize = ok res ∧
      CanonWide res ∧
      absEW res = ∑ kind : Fin 7, kappa ^ kind.val *
        weightsComputedParts (trWeights w) (absEW (arrayAt a ⟨0, by decide⟩))
          (absEW (arrayAt a ⟨1, by decide⟩)) eq digits kind := by
  intro ju
  have hal_slice : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice ProverAspis.aspis_core.field.wide_exact.WideExact))
      a { «end» := 2#usize } = ok (Array.to_slice (Array.make 2#usize [arrayAt a ⟨0, by decide⟩, arrayAt a ⟨1, by decide⟩])) := by
    have hspec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := 2#usize } (Array.to_slice a) (by simp [Array.to_slice])
    unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
    dsimp only
    cases hr : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 2#usize } (Array.to_slice a) with
    | vis e k => rw [hr] at hspec; exact ((Aeneas.Std.WP.spec_vis e _).mp hspec).elim
    | div => rw [hr] at hspec; exact (Aeneas.Std.WP.spec_div.mp hspec).elim
    | ret s =>
      rw [hr] at hspec
      have hs := (Aeneas.Std.WP.spec_ok s).mp hspec
      congr 1; apply Slice.ext
      rw [hs.1, Array.to_slice]
      rcases a with ⟨l⟩
      cases l with
      | cons x0 l1 =>
        cases l1 with
        | cons x1 l2 =>
          cases l2 with
          | nil => rfl
  have aux : ∀ (rem : Nat) (k : Usize) (acc : ProverAspis.aspis_core.field.wide_exact.WideExact),
      k.val + rem = 7 → CanonWide acc →
      ∃ res : ProverAspis.aspis_core.field.wide_exact.WideExact,
        ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0 a w kp ju acc k = ok res ∧
        CanonWide res ∧
        absEW res = absEW acc + ∑ t ∈ Finset.Ico k.val 7,
          if ht : t < 7 then kappa ^ t *
            weightsComputedParts (trWeights w) (absEW (arrayAt a ⟨0, by decide⟩))
              (absEW (arrayAt a ⟨1, by decide⟩)) eq digits ⟨t, ht⟩ else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro k acc hsum hacc
      have hk7 : k.val = 7 := by omega
      refine ⟨acc, ?_, hacc, by simp [hk7]⟩
      unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0
      rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0.body; dsimp only
      rw [ite_eq_right (by change ¬ k.val < 7; omega), bind_ok]
    | succ r ih =>
      intro k acc hsum hacc
      have hk7 : k.val < 7 := by omega
      have hidx_k : Array.index_usize kp k = ok (arrayAt kp ⟨k.val, hk7⟩) :=
        array_index_usize_ok kp k hk7
      have hk_eq : k = mkUsize (k.val) (by omega) :=
        UScalar.eq_of_val_eq (by simp)
      obtain ⟨dr, hdr, cdr, edr⟩ := pa_dual_raw_eq_weightsComputedParts w hv hf hx
        (arrayAt a ⟨0, by decide⟩) (arrayAt a ⟨1, by decide⟩) ha0 ha1 ⟨k.val, hk7⟩ j eq digits heq hdig
      rw [← hk_eq] at hdr
      obtain ⟨pr, hpr_pa, hpr_x1, cpr⟩ := pa_wide_mul_eq_x1 (arrayAt kp ⟨k.val, hk7⟩) dr (hkp ⟨k.val, hk7⟩).1 cdr
      have epr : absEW pr = kappa ^ k.val * absEW dr := by
        obtain ⟨zx, hzx, _, ezx⟩ := AspisRefine.wide_mul_refines (trWideExact (arrayAt kp ⟨k.val, hk7⟩))
          (trWideExact dr) (canonE_trWideExact _ (hkp _).1) (canonE_trWideExact _ cdr)
        have htr : trWideExact pr = zx := Result.ok_injective (hpr_x1.symm.trans hzx)
        rw [← absE_trWideExact pr, htr, ezx, absE_trWideExact, absE_trWideExact, (hkp _).2]
      obtain ⟨zx_add, hzx_add, czx_add, ezx_add⟩ := AspisRefine.wide_add_refines (trWideExact acc) (trWideExact pr)
        (canonE_trWideExact acc hacc) (canonE_trWideExact pr cpr)
      rw [pa_wide_add_eq_x1 acc pr] at hzx_add
      cases hadd : ProverAspis.aspis_core.field.wide_exact.WideExact.add acc pr with
      | vis e k => rw [hadd] at hzx_add; simp [mapRes] at hzx_add
      | div => rw [hadd] at hzx_add; simp [mapRes] at hzx_add
      | ret acc1 =>
        rw [hadd, mapRes_ok] at hzx_add
        have htr_acc1 : trWideExact acc1 = zx_add := Result.ok_injective hzx_add
        have cacc1 : CanonWide acc1 := canonWide_of_tr acc1 (htr_acc1 ▸ czx_add)
        have eacc1 : absEW acc1 = absEW acc + absEW pr := by
          rw [← absE_trWideExact acc1, htr_acc1, ezx_add, absE_trWideExact, absE_trWideExact]
        have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add1_val k (by omega)
        obtain ⟨res, hres, cres, eres⟩ := ih (Usize.wrapping_add k 1#usize) acc1 (by omega) cacc1
        refine ⟨res, ?_, cres, ?_⟩
        · unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0
          rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0.body; dsimp only
          rw [ite_eq_left (by change k.val < 7; omega), hidx_k, bind_ok, hal_slice, bind_ok, hdr, bind_ok,
            hpr_pa, bind_ok, hadd, bind_ok]
          simp only [Aeneas.Std.lift, bind_ok]
          exact hres
        · rw [eres, eacc1, epr, edr, add_assoc]
          congr 1
          rw [← Finset.add_sum_erase (Finset.Ico k.val 7) _ (Finset.left_mem_Ico.mpr hk7)]
          simp only [dite_eq_left hk7, hk1]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  have hzero_c := pa_wide_zero_canon
  have hzero_abs := pa_wide_zero_abs
  obtain ⟨res, hres, cres, eres⟩ := aux 7 0#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO rfl hzero_c
  refine ⟨res, hres, cres, ?_⟩
  rw [eres, hzero_abs, zero_add, show (0#usize : Usize).val = 0 from rfl, Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro k _; simp [k.isLt]

/-- **Stage 24 `relation` vector**: given `Join.WeightsEndpoint (trPrepared p) d` and canonical
prepared fields, `weights.Weights.new`, `weights.powers 7`, and `final_sumcheck_vectors_loop1`
ALL succeed and return a 64-element canonical `Vec WideExact` equal pointwise to `natVec (relW d)`! -/
theorem pa_final_sumcheck_vectors_loop1_refines
    (p : ProverAspis.verifier.Prepared) (d : Relation.ModelData)
    (hvar : p.variant = ProverAspis.transport.Variant.S2)
    (csem : ∀ k, AspisRefine.CanonQM31 (arrayAt (trPrepared p).semantic_alpha k))
    (cz : ∀ k, AspisRefine.CanonQM31 (arrayAt (trPrepared p).z k).x ∧
      AspisRefine.CanonQM31 (arrayAt (trPrepared p).z k).y)
    (ca : ∀ k, AspisRefine.CanonE (arrayAt (trPrepared p).alpha k))
    (ck : AspisRefine.CanonE (trPrepared p).kappa)
    (hwts : AspisRefine.Join.WeightsEndpoint (trPrepared p) d) :
    ∃ (w : ProverAspis.weights.Weights)
      (kp : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize)
      (rel : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact),
      ProverAspis.weights.Weights.new p.variant p.semantic_alpha p.z = ok (.Ok w) ∧
      ProverAspis.weights.powers 7#usize p.kappa = ok kp ∧
      ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1 p.alpha w kp
        (alloc.vec.Vec.with_capacity ProverAspis.aspis_core.field.wide_exact.WideExact 64#usize) 0#usize = ok rel ∧
      rel.val.length = 64 ∧
      AllCanonWide rel.val ∧
      ∀ j : Fin 64, absWideSlice (alloc.vec.Vec.deref rel) j.val =
        AspisAcceptance.natVec (AspisAcceptance.relW d) j.val := by
  -- 1. `Weights.new` on X1, transported back to PA via `pa_weights_new_lift`
  obtain ⟨wx, hwx, hwx_var, hwx_f, hwx_x, _, _, _, _⟩ :=
    AspisRefine.weights_new_refines (trPrepared p).variant (trPrepared p).semantic_alpha csem (trPrepared p).z cz
  have hvar_x1 : (trPrepared p).variant = AspisX1.aspis_r1_cost_probe.transport.Variant.S2 := by
    simp [trPrepared, hvar, trVariant]
  have hsem_c : HasCanon.canon p.semantic_alpha := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < (10#usize : Usize).val := by simpa using hk
    have h := csem ⟨k, hk'⟩
    have heq : arrayAt (trPrepared p).semantic_alpha ⟨k, hk'⟩ = trQM31 (arrayAt p.semantic_alpha ⟨k, hk'⟩) :=
      arrayAt_mapArray trQM31 p.semantic_alpha ⟨k, hk'⟩
    rw [heq] at h
    have ha : arrayAt p.semantic_alpha ⟨k, hk'⟩ = p.semantic_alpha.val[k]'hk := by
      unfold arrayAt; simp [List.getD, List.getElem?_eq_getElem hk]
    rw [ha] at h; exact h
  have hz_c : HasCanon.canon p.z := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < (2#usize : Usize).val := by simpa using hk
    have h := cz ⟨k, hk'⟩
    have heq : arrayAt (trPrepared p).z ⟨k, hk'⟩ = trSecureCirclePoint (arrayAt p.z ⟨k, hk'⟩) :=
      arrayAt_mapArray trSecureCirclePoint p.z ⟨k, hk'⟩
    rw [heq] at h
    have ha : arrayAt p.z ⟨k, hk'⟩ = p.z.val[k]'hk := by
      unfold arrayAt; simp [List.getD, List.getElem?_eq_getElem hk]
    rw [ha] at h; exact h
  have hwx' : AspisX1.aspis_r1_cost_probe.weights.Weights.new (HasTr.tr p.variant)
      (HasTr.tr p.semantic_alpha) (HasTr.tr p.z) = ok (.Ok wx) := hwx
  obtain ⟨rw_pa, hnew_pa, htr_rw, _⟩ := pa_weights_new_rev p.variant p.semantic_alpha hsem_c p.z hz_c (.Ok wx) hwx'
  rcases rw_pa with w | e
  · have htr_w_eq : trWeights w = wx := by
      simpa [HasTr.tr, mapCoreResult] using htr_rw
    have hw_var : w.variant = ProverAspis.transport.Variant.S2 := by
      have : trVariant w.variant = AspisX1.aspis_r1_cost_probe.transport.Variant.S2 := by
        have := congrArg (fun z => z.variant) htr_w_eq
        simpa [trWeights, hwx_var, hvar_x1] using this
      cases h : w.variant <;> simp [h, trVariant] at this ⊢
    -- 2. `weights.powers 7 p.kappa`
    have ck_pa : CanonWide p.kappa := canonWide_of_tr p.kappa ck
    obtain ⟨kp, hkp_ok, ckp, ekp⟩ := pa_weights_powers_refines 7#usize (by decide) p.kappa ck_pa
    -- 3. Canonicality of `p.alpha[0], p.alpha[1]`
    have ha0_tr : arrayAt (trPrepared p).alpha ⟨0, by decide⟩ = trWideExact (arrayAt p.alpha ⟨0, by decide⟩) :=
      arrayAt_mapArray trWideExact p.alpha ⟨0, by decide⟩
    have ha1_tr : arrayAt (trPrepared p).alpha ⟨1, by decide⟩ = trWideExact (arrayAt p.alpha ⟨1, by decide⟩) :=
      arrayAt_mapArray trWideExact p.alpha ⟨1, by decide⟩
    have ha0 : CanonWide (arrayAt p.alpha ⟨0, by decide⟩) :=
      canonWide_of_tr _ (ha0_tr ▸ ca ⟨0, by decide⟩)
    have ha1 : CanonWide (arrayAt p.alpha ⟨1, by decide⟩) :=
      canonWide_of_tr _ (ha1_tr ▸ ca ⟨1, by decide⟩)
    -- 4. For each `j : Fin 64`, inner loop computes `natVec (relW d) j`
    have hpoint : ∀ j : Fin 64,
        let ju := mkUsize (j.val) (by omega)
        ∃ val : ProverAspis.aspis_core.field.wide_exact.WideExact,
          ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1_loop0 p.alpha w kp ju
            ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO 0#usize = ok val ∧
          CanonWide val ∧
          absEW val = AspisAcceptance.natVec (AspisAcceptance.relW d) j.val := by
      intro j ju
      obtain ⟨eq, digits, heq_ok, ceq, cdig⟩ :=
        AspisRefine.final_equality_tables_refines (boolArr6 j) (boolArr6_canon j)
      obtain ⟨val, hval, cval, eval⟩ := pa_loop1_inner_refines p.alpha ha0 ha1 w hw_var
        (htr_w_eq.symm ▸ hwx_f) (htr_w_eq.symm ▸ hwx_x) kp (absEW p.kappa)
        (fun k => ⟨ckp k, ekp k⟩) j eq digits (fun k => (ceq k).2) (fun d m => (cdig d m).2)
      -- Evaluate `WeightsEndpoint (trPrepared p) d` at `boolArr6 j`!
      obtain ⟨wv, hwv, _, ewv0⟩ := AspisRefine.weights_mle_at_refines wx (hwx_var.trans hvar_x1) hwx_f hwx_x
        (arrayAt (trPrepared p).alpha ⟨0, by decide⟩)
        (arrayAt (trPrepared p).alpha ⟨1, by decide⟩) (trPrepared p).kappa
        (ca _) (ca _) ck eq
        (fun k => by simpa [finalEqAt, arrayAt, List.getD, k.isLt] using (ceq k).1)
        digits (fun d m => (cdig d m).1)
      have hal_x1 := AspisRefine.weights_alpha_prefix (trPrepared p).alpha
      have hwv' : AspisX1.aspis_r1_cost_probe.weights.Weights.mle_at wx
          (Array.to_slice (trPrepared p).alpha) (trPrepared p).kappa eq digits = ok (.Ok wv) := by
        conv_lhs => rw [AspisRefine.weights_array_two_eta (trPrepared p).alpha]
        exact hwv
      have ewts := (hwts (boolArr6 j) eq digits wx (Array.to_slice (trPrepared p).alpha) wv
        (boolArr6_mem_canon j) heq_ok hwx hal_x1 hwv').2
      rw [foldAll_boolArr6 j] at ewts
      refine ⟨val, hval, cval, ?_⟩
      rw [eval, htr_w_eq, ← ewts, ewv0]
      have ha0_eq : absEW (arrayAt p.alpha ⟨0, by decide⟩) = AspisRefine.absE (arrayAt (trPrepared p).alpha ⟨0, by decide⟩) := by
        rw [← absE_trWideExact, ← ha0_tr]
      have ha1_eq : absEW (arrayAt p.alpha ⟨1, by decide⟩) = AspisRefine.absE (arrayAt (trPrepared p).alpha ⟨1, by decide⟩) := by
        rw [← absE_trWideExact, ← ha1_tr]
      have hk_eq : absEW p.kappa = AspisRefine.absE (trPrepared p).kappa := by
        rw [← absE_trWideExact]; rfl
      rw [ha0_eq, ha1_eq, hk_eq]
    -- 5. Induction for `final_sumcheck_vectors_loop1` over `j = 0..63`
    have houter : ∀ (rem : Nat) (acc : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact) (j : Usize)
        (hsum : j.val + rem = 64) (hlen : acc.val.length = j.val),
        (∀ i (hi : i < j.val), CanonWide (acc.val[i]'(by omega)) ∧
          absEW (acc.val[i]'(by omega)) = AspisAcceptance.natVec (AspisAcceptance.relW d) i) →
        ∃ rel : alloc.vec.Vec ProverAspis.aspis_core.field.wide_exact.WideExact,
          ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1 p.alpha w kp acc j = ok rel ∧
          ∃ hrl : rel.val.length = 64,
          (∀ i (hi : i < 64), CanonWide (rel.val[i]'(by omega)) ∧
            absEW (rel.val[i]'(by omega)) = AspisAcceptance.natVec (AspisAcceptance.relW d) i) := by
      intro rem
      induction rem with
      | zero =>
        intro acc j hsum hlen hinv
        refine ⟨acc, ?_, by omega, fun i hi => hinv i (by omega)⟩
        unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1
        rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1.body; dsimp only
        rw [ite_eq_right (by change ¬ j.val < 64; omega), bind_ok]
      | succ r ih =>
        intro acc j hsum hlen hinv
        have hjlt : j.val < 64 := by omega
        have hj_eq : j = mkUsize (j.val) (by omega) :=
          UScalar.eq_of_val_eq (by simp [UScalar.ofNatCore_val_eq])
        obtain ⟨val, hval, cval, eval⟩ := hpoint ⟨j.val, hjlt⟩
        rw [← hj_eq] at hval
        obtain ⟨acc1, hpush_ok, hacc1_val⟩ := vec_push_ok acc val (by omega)
        have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := usize_add1_val j hjlt
        have hinv1 : ∀ i (hi : i < (Usize.wrapping_add j 1#usize).val),
            CanonWide (acc1.val[i]'(by rw [hacc1_val, List.length_append, List.length_singleton, hlen]; omega)) ∧
            absEW (acc1.val[i]'(by rw [hacc1_val, List.length_append, List.length_singleton, hlen]; omega)) = AspisAcceptance.natVec (AspisAcceptance.relW d) i := by
          intro i hi
          by_cases hilt : i < j.val
          · have hget : acc1.val[i]'(by rw [hacc1_val, List.length_append, List.length_singleton, hlen]; omega) = acc.val[i]'(by omega) := by
              simp only [hacc1_val, List.getElem_append_left (by omega : i < acc.val.length)]
            rw [hget]; exact hinv i hilt
          · have hij : i = j.val := by omega
            subst hij
            have hget : acc1.val[j.val]'(by rw [hacc1_val, List.length_append, List.length_singleton, hlen]; omega) = val := by
              simp only [hacc1_val, List.getElem_append_right (by omega : acc.val.length ≤ j.val), hlen,
                Nat.sub_self, List.getElem_cons_zero]
            rw [hget]; exact ⟨cval, eval⟩
        obtain ⟨rel, hrel, hlen_rel, hinv_rel⟩ := ih acc1 (Usize.wrapping_add j 1#usize) (by omega)
          (by rw [hacc1_val, List.length_append, List.length_singleton, hlen, hj1]) hinv1
        refine ⟨rel, ?_, hlen_rel, hinv_rel⟩
        unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1
        rw [loop.eq_1]; conv_lhs => arg 1; unfold ProverAspis.verifier.candidate.one_tx.final_sumcheck_vectors_loop1.body; dsimp only
        rw [ite_eq_left (by change j.val < 64; omega), hval, bind_ok, hpush_ok, bind_ok]
        simp only [Aeneas.Std.lift, bind_ok]
        exact hrel
    obtain ⟨rel, hrel, hlen_rel, hinv_rel⟩ := houter 64
      (alloc.vec.Vec.with_capacity ProverAspis.aspis_core.field.wide_exact.WideExact 64#usize) 0#usize
      (by decide) (by simp [alloc.vec.Vec.with_capacity]) (fun i hi => by simp at hi)
    refine ⟨w, kp, rel, hnew_pa, hkp_ok, hrel, hlen_rel, ?_, ?_⟩
    · intro i hi; exact (hinv_rel i (by omega)).1
    · intro j
      unfold absWideSlice
      simp only [alloc.vec.Vec.deref, Slice.from_val, dite_eq_left (by omega : j.val < rel.val.length)]
      exact (hinv_rel j.val j.isLt).2
  · simp [HasTr.tr, mapCoreResult] at htr_rw

#print axioms pa_final_sumcheck_vectors_loop0_refines
#print axioms pa_dual_raw_eq_weightsComputedParts
#print axioms pa_final_sumcheck_vectors_loop1_refines

end CpAlign
end
