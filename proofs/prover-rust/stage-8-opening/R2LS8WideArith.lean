import R2LS8Interface
import R2LFacts4Folded
import QuickPin3RecordBridge
import PlatformWord

/-!
# Stage 8 `WideExact` Field Arithmetic, Encoding, and `weights.powers` (`R2LS8WideArith`)

Proves value-level field homomorphisms and byte-encoding equalities for `ProverAspis`'s
`WideExact` operations against `FieldInstance54.WideE` / `PVSim.Causal.E5` (`encodeE23`):
1. `CanonWide` and exact characterization of `qm31EqQ4` / `wideExactEqE5` via `absQM31` / `absWide`.
2. Exact canonicality and `absWide` homomorphisms for:
   - `WideExact.ZERO`, `WideExact.ONE`, `WideExact.from_qm31`,
   - `WideExact.add`, `WideExact.sub`, `WideExact.mul`,
   - `WideExact.mul_m31`, `WideExact.mul_qm31`.
3. Byte-encoding equalities:
   - `wide_to_le_bytes_eq_encodeE23` (1 element),
   - `encoded_slice_eq_encodeE23` (arbitrary length slice `≤ 1024`).
4. `weights_powers_spec`: `weights.powers N x = ok gp` implies `CanonWide gp[i]` and
   `absWide gp[i] = (absWide x) ^ i`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. Canonicality and `WideExact` ↔ `WideE` / `E5` -/

/-- Canonicality of a `WideExact` value: both `QM31` halves have all limbs `< P`. -/
def CanonWide (w : aspis_core.field.wide_exact.WideExact) : Prop :=
  CanonQM31 w.c0 ∧ CanonQM31 w.c1

theorem canonQM31_of_qm31EqQ4 {q : aspis_core.field.QM31} {m : Q4}
    (h : qm31EqQ4 q m) : CanonQM31 q := by
  have hc := qm31_canonical_of_eqQ4 h
  exact ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2⟩⟩

theorem canonWide_of_wideExactEqE5 {w : aspis_core.field.wide_exact.WideExact} {e : E5}
    (h : wideExactEqE5 w e) : CanonWide w := by
  have hlim : ∀ k : Fin 8, (wideExactLimb w k).val < 2147483647 := fun k => by
    rw [h k]; exact (e k).isLt
  exact ⟨⟨⟨hlim 0, hlim 1⟩, ⟨hlim 2, hlim 3⟩⟩, ⟨⟨hlim 4, hlim 5⟩, ⟨hlim 6, hlim 7⟩⟩⟩

/-! ## 2. Basic `WideExact` Homomorphisms -/

theorem canonWide_zero : CanonWide aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold CanonWide aspis_core.field.wide_exact.WideExact.ZERO
  exact ⟨PVQM31.qm31_zero_canon, PVQM31.qm31_zero_canon⟩

theorem canonWide_one : CanonWide aspis_core.field.wide_exact.WideExact.ONE := by
  unfold CanonWide aspis_core.field.wide_exact.WideExact.ONE
  exact ⟨PVQM31.qm31_one_canon, PVQM31.qm31_zero_canon⟩

private theorem absQ_zero : absQ aspis_core.field.QM31.ZERO = 0 := by
  unfold absQ
  exact PVQM31.absQM31_zero

private theorem absQ_one : absQ aspis_core.field.QM31.ONE = 1 := by
  unfold absQ
  exact PVQM31.absQM31_one

theorem absWide_zero : absWide aspis_core.field.wide_exact.WideExact.ZERO = 0 := by
  unfold absWide aspis_core.field.wide_exact.WideExact.ZERO
  rw [absQ_zero]
  rfl

theorem absWide_one : absWide aspis_core.field.wide_exact.WideExact.ONE = 1 := by
  unfold absWide aspis_core.field.wide_exact.WideExact.ONE
  rw [absQ_one, absQ_zero]
  rfl

theorem wide_from_qm31_spec (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 q = ok w ∧
      CanonWide w ∧
      absWide w = algebraMap FieldInstance54.QM31 FieldInstance54.WideE (absQ q) := by
  have hrem : ∀ x : U32, x.val < 2147483647 → x % aspis_core.field.P = ok x := by
    intro x hx
    have hP : aspis_core.field.P.val = 2147483647 := by
      unfold aspis_core.field.P; decide
    have hne : (aspis_core.field.P.val != 0) = true := by rw [hP]; decide
    simp only [HMod.hMod, UScalar.rem, hne, ↓reduceIte, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    show x.val % aspis_core.field.P.val = x.val
    rw [hP]
    exact Nat.mod_eq_of_lt hx
  refine ⟨⟨q, aspis_core.field.QM31.ZERO⟩, ?_, ⟨hq, PVQM31.qm31_zero_canon⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.from_qm31
      aspis_core.field.wide_exact.canonical_qm31
      aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    simp only [hrem q.c0.a hq.1.1, hrem q.c0.b hq.1.2, hrem q.c1.a hq.2.1, hrem q.c1.b hq.2.2,
      bind_ok]
  · unfold absWide
    rw [absQ_zero]
    rfl

theorem wide_add_spec (a b : aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c, aspis_core.field.wide_exact.WideExact.add a b = ok c ∧
      CanonWide c ∧ absWide c = absWide a + absWide b := by
  obtain ⟨c0, hc0, cc0, ec0⟩ := qm31_add_refines a.c0 b.c0 ha.1 hb.1
  obtain ⟨c1, hc1, cc1, ec1⟩ := qm31_add_refines a.c1 b.c1 ha.2 hb.2
  refine ⟨⟨c0, c1⟩, ?_, ⟨cc0, cc1⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.add
    rw [hc0, bind_ok, hc1, bind_ok]
  · apply QuadraticAlgebra.ext
    · change absQ c0 = absQ a.c0 + absQ b.c0
      unfold absQ; exact ec0
    · change absQ c1 = absQ a.c1 + absQ b.c1
      unfold absQ; exact ec1

theorem wide_sub_spec (a b : aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c, aspis_core.field.wide_exact.WideExact.sub a b = ok c ∧
      CanonWide c ∧ absWide c = absWide a - absWide b := by
  obtain ⟨c0, hc0, cc0, ec0⟩ := qm31_sub_refines a.c0 b.c0 ha.1 hb.1
  obtain ⟨c1, hc1, cc1, ec1⟩ := qm31_sub_refines a.c1 b.c1 ha.2 hb.2
  refine ⟨⟨c0, c1⟩, ?_, ⟨cc0, cc1⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.sub
    rw [hc0, bind_ok, hc1, bind_ok]
  · apply QuadraticAlgebra.ext
    · change absQ c0 = absQ a.c0 - absQ b.c0
      unfold absQ; exact ec0
    · change absQ c1 = absQ a.c1 - absQ b.c1
      unfold absQ; exact ec1

theorem wide_mul_u_spec (a : aspis_core.field.QM31) (ha : CanonQM31 a) :
    ∃ y, aspis_core.field.wide_exact.mul_u a = ok y ∧
      CanonQM31 y ∧
      absQ y = FieldInstance54.wideU * absQ a := by
  obtain ⟨m, hm, cm, em⟩ := m31_add_refines a.c1.a a.c1.a ha.2.1 ha.2.1
  obtain ⟨m1, hm1, cm1, em1⟩ := m31_sub_refines m a.c1.b cm ha.2.2
  obtain ⟨m2, hm2, cm2, em2⟩ := m31_add_refines a.c1.b a.c1.b ha.2.2 ha.2.2
  obtain ⟨m3, hm3, cm3, em3⟩ := m31_add_refines a.c1.a m2 ha.2.1 cm2
  refine ⟨⟨⟨m1, m3⟩, a.c0⟩, ?_, ⟨⟨cm1, cm3⟩, ha.1⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.mul_u aspis_core.field.mul_by_r aspis_core.field.M31.double
    simp only [hm, hm1, hm2, hm3, bind_ok]
  · -- mul_u (c0 + u * c1) = r * c1 + u * c0 where r = 2 + i in CM31
    apply QuadraticAlgebra.ext
    · apply QuadraticAlgebra.ext
      · simp [absQ, absQM31, absCM31, wideU, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          FieldInstance54.qm31R, em1, em]
        ring
      · simp [absQ, absQM31, absCM31, wideU, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          FieldInstance54.qm31R, em3, em2]
        ring
    · apply QuadraticAlgebra.ext
      · simp only [absQ, absQM31, absCM31, wideU, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          FieldInstance54.qm31R]
        ring
      · simp only [absQ, absQM31, absCM31, wideU, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          FieldInstance54.qm31R]
        ring

theorem wide_mul_spec (a b : aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c, aspis_core.field.wide_exact.WideExact.mul a b = ok c ∧
      CanonWide c ∧ absWide c = absWide a * absWide b := by
  obtain ⟨ac, hac, cac, eac⟩ := qm31_mul_refines a.c0 b.c0 ha.1 hb.1
  obtain ⟨bd, hbd, cbd, ebd⟩ := qm31_mul_refines a.c1 b.c1 ha.2 hb.2
  obtain ⟨s1, hs1, cs1, es1⟩ := qm31_add_refines a.c0 a.c1 ha.1 ha.2
  obtain ⟨s2, hs2, cs2, es2⟩ := qm31_add_refines b.c0 b.c1 hb.1 hb.2
  obtain ⟨cr, hcr, ccr, ecr⟩ := qm31_mul_refines s1 s2 cs1 cs2
  obtain ⟨mu, hmu, cmu, emu⟩ := wide_mul_u_spec bd cbd
  obtain ⟨r0, hr0, cr0, er0⟩ := qm31_add_refines ac mu cac cmu
  obtain ⟨t1, ht1, ct1, et1⟩ := qm31_sub_refines cr ac ccr cac
  obtain ⟨r1, hr1, cr1, er1⟩ := qm31_sub_refines t1 bd ct1 cbd
  refine ⟨⟨r0, r1⟩, ?_, ⟨cr0, cr1⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.mul
    simp only [hac, hbd, hs1, hs2, hcr, hmu, hr0, ht1, hr1, bind_ok]
  · apply QuadraticAlgebra.ext
    · simp only [absWide, QuadraticAlgebra.re_mul]
      have h1 : absQ r0 = absQ ac + absQ mu := er0
      have h2 : absQ ac = absQ a.c0 * absQ b.c0 := eac
      have h3 : absQ bd = absQ a.c1 * absQ b.c1 := ebd
      rw [h1, emu, h2, h3]; ring
    · simp only [absWide, QuadraticAlgebra.im_mul]
      have h1 : absQ r1 = absQ t1 - absQ bd := er1
      have h2 : absQ t1 = absQ cr - absQ ac := et1
      have h3 : absQ cr = absQ s1 * absQ s2 := ecr
      have h4 : absQ s1 = absQ a.c0 + absQ a.c1 := es1
      have h5 : absQ s2 = absQ b.c0 + absQ b.c1 := es2
      have h6 : absQ ac = absQ a.c0 * absQ b.c0 := eac
      have h7 : absQ bd = absQ a.c1 * absQ b.c1 := ebd
      rw [h1, h2, h3, h4, h5, h6, h7]; ring

/-! ## 3. Byte Encoding (`WideExact.to_le_bytes` and `prover.encoded_slice`) -/

theorem wide_to_le_bytes_eq_encodeE23 (platform : I1.PlatformWord64)
    (w : aspis_core.field.wide_exact.WideExact) (e : E5)
    (heq : wideExactEqE5 w e) :
    ∃ bs : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok bs ∧
      bs.val.map sourceByte = (PTOP.ComposeArithmetic23P.encodeE23 (fun _ : Fin 1 => e)).1 := by
  obtain ⟨bs, hbs, hmap⟩ := wide_exact_to_le_bytes_eq platform w
  refine ⟨bs, hbs, ?_⟩
  rw [hmap]
  have h1 : (PTOP.ComposeArithmetic23P.encodeE23 (fun _ : Fin 1 => e)).1 =
      (List.finRange 8).flatMap (fun k => PVSim.Prelude.le (e k).val 4) := by
    simp only [PTOP.ComposeArithmetic23P.encodeE23, show List.finRange 1 = [0] from rfl,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [h1]
  apply List.flatMap_congr
  intro k _
  rw [heq k]

private theorem vec_extend_u8_ok (out : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : out.val.length + s.val.length ≤ Usize.max) :
    ∃ out1 : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s = ok out1 ∧
      out1.val = out.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  have hfit' : out.length + s.length ≤ Usize.max := hfit
  simp only [hfit', ↓reduceDIte]
  obtain ⟨l, hl, hv, _⟩ := I2.spec_to_ok29
    (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone) (by intro x _; rfl))
  rw [hl, bind_tc_ok]
  exact ⟨_, rfl, by simp [hv]⟩

private theorem encoded_slice_loop_eq_encodeE23 (platform : I1.PlatformWord64)
    {n : Nat} (hn : n ≤ 1024) (s : Slice aspis_core.field.wide_exact.WideExact)
    (hlen : s.val.length = n) (v : Vector5 n)
    (hvals : ∀ i : Fin n, wideExactEqE5 s.val[i.val]! (v i)) :
    ∀ (k : Nat) (out : alloc.vec.Vec U8) (i : Usize),
      i.val + k = n →
      out.val.length = 32 * i.val →
      out.val.map sourceByte =
        ((List.finRange n).take i.val).flatMap (fun j =>
          (List.finRange 8).flatMap (fun l => PVSim.Prelude.le (v j l).val 4)) →
      ∃ out', prover.encoded_slice_loop s out i = ok out' ∧
        out'.val.length = 32 * n ∧
        out'.val.map sourceByte = (PTOP.ComposeArithmetic23P.encodeE23 v).1 := by
  intro k
  induction k with
  | zero =>
    intro out i hik hout_len hout_map
    have hi_eq : i.val = n := by omega
    unfold prover.encoded_slice_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < Slice.len s) := by
      intro hlt; change i.val < s.val.length at hlt; omega
    have hbody : prover.encoded_slice_loop.body s out i = ok (.done out) := by
      unfold prover.encoded_slice_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    refine ⟨out, rfl, by omega, ?_⟩
    rw [hout_map, hi_eq, List.take_of_length_le (by simp)]
    rfl
  | succ k ih =>
    intro out i hik hout_len hout_map
    have hi_lt : i.val < n := by omega
    have hlt : i < Slice.len s := by
      change i.val < s.val.length; omega
    have hidx : Slice.index_usize s i = ok (s.val[i.val]'(by omega)) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem (show i.val < s.val.length by omega)]
    have hget : s.val[i.val]'(by omega) = s.val[i.val]! := (getElem!_pos s.val i.val (by omega)).symm
    obtain ⟨bs, hbs, hbs_map⟩ := wide_to_le_bytes_eq_encodeE23 platform s.val[i.val]!
      (v ⟨i.val, hi_lt⟩) (hvals ⟨i.val, hi_lt⟩)
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
    have h32 : (Array.to_slice bs).val.length = 32 := by
      simpa [Array.to_slice] using bs.property.trans (show (32#usize).val = 32 from rfl)
    have hfit : out.val.length + (Array.to_slice bs).val.length ≤ Usize.max := by
      rw [h32]; omega
    obtain ⟨out1, hout1, hout1_val⟩ := vec_extend_u8_ok out (Array.to_slice bs) hfit
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have htake_succ : (List.finRange n).take (i.val + 1) =
        (List.finRange n).take i.val ++ [⟨i.val, hi_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hi_lt])]
      simp [List.getElem_finRange]
    have hout1_map : out1.val.map sourceByte =
        ((List.finRange n).take (Usize.wrapping_add i 1#usize).val).flatMap (fun j =>
          (List.finRange 8).flatMap (fun l => PVSim.Prelude.le (v j l).val 4)) := by
      rw [hi1_val, htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← hout_map, hout1_val, List.map_append]
      congr 1
      have h1 : (PTOP.ComposeArithmetic23P.encodeE23 (fun _ : Fin 1 => v ⟨i.val, hi_lt⟩)).1 =
          (List.finRange 8).flatMap (fun l => PVSim.Prelude.le (v ⟨i.val, hi_lt⟩ l).val 4) := by
        simp only [PTOP.ComposeArithmetic23P.encodeE23, show List.finRange 1 = [0] from rfl,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simpa [Array.to_slice, h1] using hbs_map
    have hbody : prover.encoded_slice_loop.body s out i =
        ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
      unfold prover.encoded_slice_loop.body
      simp only [hlt, ↓reduceIte, hidx, hget, hbs, hout1, lift, bind_tc_eq, bind_ok]
    unfold prover.encoded_slice_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    exact ih out1 (Usize.wrapping_add i 1#usize) (by omega)
      (by rw [hout1_val, List.length_append, h32, hi1_val]; omega)
      hout1_map

theorem encoded_slice_eq_encodeE23 (platform : I1.PlatformWord64)
    {n : Nat} (hn : n ≤ 1024) (s : Slice aspis_core.field.wide_exact.WideExact)
    (hlen : s.val.length = n) (v : Vector5 n)
    (hvals : ∀ i : Fin n, wideExactEqE5 s.val[i.val]! (v i)) :
    ∃ out, prover.encoded_slice s = ok out ∧
      out.val.length = 32 * n ∧
      out.val.map sourceByte = (PTOP.ComposeArithmetic23P.encodeE23 v).1 := by
  unfold prover.encoded_slice
  simp only [lift, bind_tc_eq, bind_ok]
  have h0v : (0#usize).val = 0 := rfl
  exact encoded_slice_loop_eq_encodeE23 platform hn s hlen v hvals n
    (alloc.vec.Vec.with_capacity U8
      (Usize.wrapping_mul aspis_core.field.wide_exact.WideExact.BYTE_LEN (Slice.len s))) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])

/-! ## 4. `weights.powers` Exact Values -/

private theorem weights_powers_loop_spec (platform : I1.PlatformWord64)
    {N : Usize} (hN : N.val ≤ 1024) (x : aspis_core.field.wide_exact.WideExact)
    (hx : CanonWide x) :
    ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact N)
      (p : aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val + k = N.val →
      CanonWide p →
      absWide p = (absWide x) ^ i.val →
      (∀ j : Nat, j < i.val → CanonWide out.val[j]! ∧ absWide out.val[j]! = (absWide x) ^ j) →
      ∃ out', weights.powers_loop x out p i = ok out' ∧
        ∀ j : Nat, j < N.val → CanonWide out'.val[j]! ∧ absWide out'.val[j]! = (absWide x) ^ j := by
  intro k
  induction k with
  | zero =>
    intro out p i hik _ _ hinv
    have hi_eq : i.val = N.val := by omega
    unfold weights.powers_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < N) := by intro hlt; change i.val < N.val at hlt; omega
    have hbody : weights.powers_loop.body x out p i = ok (.done out) := by
      unfold weights.powers_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    exact ⟨out, rfl, fun j hj => hinv j (by omega)⟩
  | succ k ih =>
    intro out p i hik hp hpeq hinv
    have hi_lt : i.val < N.val := by omega
    have hlt : i < N := hi_lt
    have hset : out.index_mut_usize i = ok (out.val[i.val]!, fun y => out.set i y) := by
      have hsp := Array.index_mut_usize_spec out i (by simpa [Array.length] using hi_lt)
      obtain ⟨⟨old, back⟩, him, hold, hback⟩ := I2.spec_to_ok29 hsp
      have h1 : old = out.val[i.val]! := by
        rw [hold, getElem!_pos out.val i.val (by rw [out.property]; exact hi_lt)]
      rw [him, h1, hback]
    let out1 := out.set i p
    have hout1_inv : ∀ j : Nat, j < i.val + 1 →
        CanonWide out1.val[j]! ∧ absWide out1.val[j]! = (absWide x) ^ j := by
      intro j hj
      have hset_len : out1.val.length = N.val := out1.property
      have hset_val : out1.val = out.val.set i.val p := Array.set_val_eq out i p
      have hout_len : out.val.length = N.val := out.property
      have hsetl : (out.val.set i.val p).length = N.val := by rw [List.length_set, hout_len]
      by_cases hji : j = i.val
      · subst hji
        have heq : out1.val[i.val]! = p := by
          rw [hset_val, getElem!_pos _ _ (by omega), List.getElem_set_self (by omega)]
        rw [heq]; exact ⟨hp, hpeq⟩
      · have hjlt : j < i.val := by omega
        have hne : i.val ≠ j := fun h => hji h.symm
        have heq : out1.val[j]! = out.val[j]! := by
          rw [hset_val, getElem!_pos _ _ (by omega), List.getElem_set_ne hne (by omega),
              ← getElem!_pos out.val j (by omega)]
        rw [heq]; exact hinv j hjlt
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    unfold weights.powers_loop
    rw [loop.eq_def]; dsimp only
    by_cases heqN : Usize.wrapping_add i 1#usize = N
    · have hbody : weights.powers_loop.body x out p i = ok (.done out1) := by
        unfold weights.powers_loop.body
        simp only [hlt, ↓reduceIte, hset, heqN, lift, bind_tc_eq, bind_ok]
        rfl
      rw [hbody, bind_ok]
      have hNv : N.val = i.val + 1 := by rw [← heqN, hi1_val]
      exact ⟨out1, rfl, fun j hj => hout1_inv j (by omega)⟩
    · obtain ⟨p1, hp1, cp1, ep1⟩ := wide_mul_spec p x hp hx
      have hbody : weights.powers_loop.body x out p i =
          ok (.cont (out1, p1, Usize.wrapping_add i 1#usize)) := by
        unfold weights.powers_loop.body
        simp only [hlt, ↓reduceIte, hset, heqN, lift, bind_tc_eq, bind_ok]
        show (do let p2 ← aspis_core.field.wide_exact.WideExact.mul p x
                 ok (ControlFlow.cont (out1, p2, i.wrapping_add 1#usize))) = _
        simp only [hp1, bind_tc_eq, bind_ok]
      rw [hbody, bind_ok]
      exact ih out1 p1 (Usize.wrapping_add i 1#usize) (by omega) cp1
        (by rw [ep1, hpeq, hi1_val, pow_succ])
        (fun j hj => hout1_inv j (by omega))

theorem weights_powers_spec (platform : I1.PlatformWord64)
    {N : Usize} (hN : N.val ≤ 1024) (x : aspis_core.field.wide_exact.WideExact)
    (hx : CanonWide x) :
    ∃ out, weights.powers N x = ok out ∧
      ∀ j : Nat, j < N.val → CanonWide out.val[j]! ∧ absWide out.val[j]! = (absWide x) ^ j := by
  unfold weights.powers
  have h0v : (0#usize).val = 0 := rfl
  exact weights_powers_loop_spec platform hN x hx N.val
    (Array.repeat N aspis_core.field.wide_exact.WideExact.ZERO)
    aspis_core.field.wide_exact.WideExact.ONE 0#usize (by omega)
    canonWide_one (by rw [h0v, pow_zero, absWide_one]) (fun j hj => by omega)

#print axioms wide_from_qm31_spec
#print axioms wide_add_spec
#print axioms wide_sub_spec
#print axioms wide_mul_spec
#print axioms wide_to_le_bytes_eq_encodeE23
#print axioms encoded_slice_eq_encodeE23
#print axioms weights_powers_spec

end PTOP.R2L.S8
end
