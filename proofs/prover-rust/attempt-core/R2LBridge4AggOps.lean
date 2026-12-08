import R2LBridge4Wide
import R2LBridge4Padding
import R2LBridge4SemOps
import R2LAttemptCGuard4Aggregate

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem array_getElem!_eq_of_lt {α : Type*} {n : Usize}
    (i1 i2 : Inhabited α) (a : Aeneas.Std.Array α n) (k : Nat) (hk : k < n.val) :
    @getElem! (Aeneas.Std.Array α n) Nat α (fun a i => i < a.val.length)
      Aeneas.Std.instGetElem?ArrayNatLtLengthVal i1 a k =
    @getElem! (Aeneas.Std.Array α n) Nat α (fun a i => i < a.val.length)
      Aeneas.Std.instGetElem?ArrayNatLtLengthVal i2 a k := by
  have hlen : k < a.val.length := by rw [a.property]; exact hk
  change a.val.getD k i1.default = a.val.getD k i2.default
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

private theorem usize_mul_val (_platform : I1.PlatformWord64)
    (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b h

private theorem usize_add_val (_platform : I1.PlatformWord64)
    (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

private theorem slice_idx_ok {α : Type*} [Inhabited α] (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  simp [Slice.index_usize, Slice.getElem!_Nat_eq, List.getElem?_eq_getElem hi,
    List.getElem!_eq_getElem?_getD]

private theorem usize_div_eq (a b : Usize) (hb : b.val ≠ 0) :
    a / b = ok (Usize.ofNatCore (a.val / b.val) (by
      have := Nat.div_le_self a.val b.val; have := a.hBounds; omega)) := by
  obtain ⟨q, hq, hqv⟩ := usize_div_ok a b hb
  rw [hq]; congr 1; exact UScalar.eq_of_val_eq hqv

private theorem usize_rem_eq (a b : Usize) (hb : b.val ≠ 0) :
    a % b = ok (Usize.ofNatCore (a.val % b.val) (by
      have := Nat.mod_le a.val b.val; have := a.hBounds; omega)) := by
  obtain ⟨r, hr, hrv⟩ := usize_rem_ok a b hb
  rw [hr]; congr 1; exact UScalar.eq_of_val_eq hrv

private theorem array_set_get_eq {α : Type*} [Inhabited α] {n : Usize}
    (a : Aeneas.Std.Array α n) (i : Usize) (v : α) (k : Nat) (hk : k = i.val) (hi : i.val < n.val) :
    (a.set i v)[k]! = v := by
  rw [hk]; exact aeneas_array_set_self a i v hi

/-! ### `WideExact.from_qm31`, `weights.QUARTER`, `weights.PERM`, and `algebraMap` helpers -/

theorem m31_rem_P_of_canon (x : aspis_core.field.M31) (hx : CanonM31 x) :
    x % aspis_core.field.P = ok x := by
  have hPval : (aspis_core.field.P : U32).val = 2147483647 := by
    unfold aspis_core.field.P; rfl
  have hxlt : x.val < (aspis_core.field.P : U32).val := by rw [hPval]; exact hx
  change UScalar.rem x aspis_core.field.P = ok x
  unfold UScalar.rem
  rw [if_pos (by rw [hPval]; decide)]
  congr 1
  apply UScalar.eq_of_val_eq
  change x.val % (aspis_core.field.P : U32).val = x.val
  exact Nat.mod_eq_of_lt hxlt

theorem wide_from_qm31_refines (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    ∃ z, aspis_core.field.wide_exact.WideExact.from_qm31 q = ok z ∧
      CanonWideExact z ∧ absWide z = PTOP.GuardModel.embed (absQ q) := by
  refine ⟨{ c0 := q, c1 := aspis_core.field.QM31.ZERO }, ?_, ⟨hq, qm31_zero_canon⟩, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.from_qm31
      aspis_core.field.wide_exact.canonical_qm31
      aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    simp only [m31_rem_P_of_canon q.c0.a hq.1.1, m31_rem_P_of_canon q.c0.b hq.1.2,
      m31_rem_P_of_canon q.c1.a hq.2.1, m31_rem_P_of_canon q.c1.b hq.2.2, bind_ok]
  · exact QuadraticAlgebra.ext rfl absQM31_zero

theorem m31_quarter_canon : CanonM31 weights.QUARTER := by
  unfold CanonM31 weights.QUARTER; decide

theorem absM31_quarter : absM31 weights.QUARTER = (4 : FieldInstance54.M31)⁻¹ := by
  have h4 : (4 : FieldInstance54.M31) * absM31 weights.QUARTER = 1 := by
    unfold absM31 weights.QUARTER; decide
  exact eq_inv_of_mul_eq_one_right h4

theorem algebraMap_m31_wide_quarter :
    algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 weights.QUARTER) =
      (4 : FieldInstance54.WideE)⁻¹ := by
  rw [absM31_quarter, map_inv₀, map_ofNat]

theorem m31_double_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ z, aspis_core.field.M31.double x = ok z ∧ CanonM31 z ∧
      absM31 z = 2 * absM31 x := by
  have h := m31_add_refines x x hx hx
  rcases h with ⟨z, hz, cz, ez⟩
  refine ⟨z, ?_, cz, ?_⟩
  · unfold aspis_core.field.M31.double; exact hz
  · rw [ez, two_mul]

theorem perm_val (t : Fin 4) :
    (weights.PERM[t.val]!).val = (![0, 3, 2, 1] : Fin 4 → Nat) t := by
  unfold weights.PERM
  fin_cases t <;> rfl

/-! ### Aggregate input-binding hypotheses -/

/-- Explicit binding of the Rust inputs to `prover.guard4.aggregate_rank` against
    the mathematical model `c : PTOP.GuardModel.Public Ch`. -/
structure AggregateInputsMatch {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (w : weights.Weights)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize) : Prop where
  raw_canon : RawTraceCanon raw1
  raw_match : RawTraceMatches c raw1
  queries_lt : ∀ q : Fin 22, (queries[q.val]!).val < 2 ^ 18
  queries_eq : ∀ q : Fin 22, (queries[q.val]!).val = c.queries q
  line_node_eq : ∀ idx : Usize, idx.val < 2 ^ 18 →
    ∃ node, fast_domain.line_node idx = ok node ∧ CanonM31 node ∧
      absM31 node = PTOP.GuardModel.limb (c.node idx.val).re 0
  pubw_len : publicWeights.val.length = 1024
  pubw_canon : ∀ j : Fin 1024, CanonWideExact publicWeights.val[j.val]!
  pubw_eq : ∀ j : Fin 1024, absWide publicWeights.val[j.val]! = PTOP.GuardModel.publicWeightFixed c j
  alpha0_canon : CanonWideExact alpha0
  alpha0_eq : absWide alpha0 = c.alpha0
  alpha1_canon : CanonWideExact alpha1
  alpha1_eq : absWide alpha1 = c.alpha1
  row_order : ∀ j : Fin 1024,
    ∃ row : Usize,
      transport.Variant.row transport.Variant.S2
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok row ∧
      ∃ hlt : row.val < 1024, PTOP.GuardModel.physicalRow ⟨row.val, hlt⟩ = c.order j
  w0_eq : ∀ j : Fin 1024,
    ∃ q, weights.Weights.raw w 0#usize
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok q ∧
      CanonQM31 q ∧ absQ q = PTOP.GuardModel.weightAtFixed c 0 (c.order j)

/-! ### `weights.powers 4#usize` -/

theorem weights_powers_4_abs (platform : I1.PlatformWord64)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) :
    ∃ a : Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 4#usize,
      weights.powers 4#usize x = ok a ∧
      (∀ k : Fin 4, CanonWideExact a[k.val]!) ∧
      (∀ k : Fin 4, absWide a[k.val]! = absWide x ^ k.val) := by
  obtain ⟨p1, hp1, cp1, ep1⟩ := wide_mul_refines aspis_core.field.wide_exact.WideExact.ONE x
    wide_one_canon hx
  obtain ⟨p2, hp2, cp2, ep2⟩ := wide_mul_refines p1 x cp1 hx
  obtain ⟨p3, hp3, cp3, ep3⟩ := wide_mul_refines p2 x cp2 hx
  let z := aspis_core.field.wide_exact.WideExact.ZERO
  let o := aspis_core.field.wide_exact.WideExact.ONE
  let a0 := Aeneas.Std.Array.repeat 4#usize z
  let a1 := a0.set 0#usize o
  let a2 := a1.set 1#usize p1
  let a3 := a2.set 2#usize p2
  let a4 := a3.set 3#usize p3
  have hstep : ∀ (out : Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 4#usize)
      (p : aspis_core.field.wide_exact.WideExact) (i : Usize),
      weights.powers_loop x out p i =
        (weights.powers_loop.body x out p i >>= fun cf =>
          match cf with
          | .cont (out', p', i') => weights.powers_loop x out' p' i'
          | .done res => ok res) := by
    intro out p i
    unfold weights.powers_loop; rw [loop.eq_1]; dsimp only
    congr 1; funext r; cases r <;> rfl
  have hbody_lt : ∀ (out : Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 4#usize)
      (p p' : aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val < 3 → aspis_core.field.wide_exact.WideExact.mul p x = ok p' →
      weights.powers_loop.body x out p i =
        ok (.cont (out.set i p, p', Usize.wrapping_add i 1#usize)) := by
    intro out p p' i hi hmul
    have hlt4 : i < 4#usize := by change i.val < 4; omega
    have hne4 : Usize.wrapping_add i 1#usize ≠ 4#usize := by
      intro heq
      have hv := congrArg UScalar.val heq
      have h1 := indexed_usize_progress platform 4 (by decide) i hlt4
      change (Usize.wrapping_add i 1#usize).val = 4 at hv
      omega
    unfold weights.powers_loop.body
    rw [if_pos hlt4]
    have hmut : Aeneas.Std.Array.index_mut_usize out i = ok (out[i.val]!, fun v => out.set i v) := by
      unfold Aeneas.Std.Array.index_mut_usize
      rw [I2.idx_ok29 out i hlt4, bind_tc_eq, bind_ok]
    rw [hmut, bind_ok]
    change (do
      let i1 ← lift (Usize.wrapping_add i 1#usize)
      if i1 = 4#usize then ok (ControlFlow.done (out.set i p))
      else do
        let p1 ← aspis_core.field.wide_exact.WideExact.mul p x
        ok (ControlFlow.cont (out.set i p, p1, i1))) = _
    rw [lift, bind_tc_eq, bind_ok, if_neg hne4, hmul, bind_tc_eq, bind_ok]
  have hbody_3 : ∀ (out : Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 4#usize)
      (p : aspis_core.field.wide_exact.WideExact),
      weights.powers_loop.body x out p 3#usize = ok (.done (out.set 3#usize p)) := by
    intro out p
    have hlt4 : (3#usize : Usize) < 4#usize := by decide
    have heq4 : Usize.wrapping_add 3#usize 1#usize = 4#usize :=
      UScalar.eq_of_val_eq (by
        have := indexed_usize_progress platform 4 (by decide) 3#usize hlt4
        simpa using this)
    unfold weights.powers_loop.body
    rw [if_pos hlt4]
    have hmut : Aeneas.Std.Array.index_mut_usize out 3#usize =
        ok (out[3]!, fun v => out.set 3#usize v) := by
      unfold Aeneas.Std.Array.index_mut_usize
      rw [I2.idx_ok29 out 3#usize hlt4, bind_tc_eq, bind_ok]; rfl
    rw [hmut, bind_ok]
    change (do
      let i1 ← lift (Usize.wrapping_add 3#usize 1#usize)
      if i1 = 4#usize then ok (ControlFlow.done (out.set 3#usize p))
      else do
        let p1 ← aspis_core.field.wide_exact.WideExact.mul p x
        ok (ControlFlow.cont (out.set 3#usize p, p1, i1))) = _
    rw [lift, bind_tc_eq, bind_ok, if_pos heq4]
  have h01 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
    UScalar.eq_of_val_eq (indexed_usize_progress platform 4 (by decide) 0#usize (by decide))
  have h12 : Usize.wrapping_add 1#usize 1#usize = 2#usize :=
    UScalar.eq_of_val_eq (indexed_usize_progress platform 4 (by decide) 1#usize (by decide))
  have h23 : Usize.wrapping_add 2#usize 1#usize = 3#usize :=
    UScalar.eq_of_val_eq (indexed_usize_progress platform 4 (by decide) 2#usize (by decide))
  refine ⟨a4, ?_, ?_, ?_⟩
  · unfold weights.powers
    dsimp only [a4, a3, a2, a1, a0, z, o]
    rw [hstep, hbody_lt a0 o p1 0#usize (by decide) hp1, bind_tc_eq, bind_ok]; dsimp only; rw [h01]
    rw [hstep, hbody_lt a1 p1 p2 1#usize (by decide) hp2, bind_tc_eq, bind_ok]; dsimp only; rw [h12]
    rw [hstep, hbody_lt a2 p2 p3 2#usize (by decide) hp3, bind_tc_eq, bind_ok]; dsimp only; rw [h23]
    rw [hstep, hbody_3 a3 p3, bind_tc_eq, bind_ok]
  · intro k
    fin_cases k
    · dsimp only [a4, a3, a2, a1]
      rw [aeneas_array_set_ne a3 3#usize p3 0 (by decide) (by decide),
          aeneas_array_set_ne a2 2#usize p2 0 (by decide) (by decide),
          aeneas_array_set_ne a1 1#usize p1 0 (by decide) (by decide),
          array_set_get_eq a0 0#usize o 0 rfl (by decide)]
      exact wide_one_canon
    · dsimp only [a4, a3, a2]
      rw [aeneas_array_set_ne a3 3#usize p3 1 (by decide) (by decide),
          aeneas_array_set_ne a2 2#usize p2 1 (by decide) (by decide),
          array_set_get_eq a1 1#usize p1 1 rfl (by decide)]
      exact cp1
    · dsimp only [a4, a3]
      rw [aeneas_array_set_ne a3 3#usize p3 2 (by decide) (by decide),
          array_set_get_eq a2 2#usize p2 2 rfl (by decide)]
      exact cp2
    · dsimp only [a4]
      rw [array_set_get_eq a3 3#usize p3 3 rfl (by decide)]
      exact cp3
  · intro k
    fin_cases k
    · dsimp only [a4, a3, a2, a1]
      rw [aeneas_array_set_ne a3 3#usize p3 0 (by decide) (by decide),
          aeneas_array_set_ne a2 2#usize p2 0 (by decide) (by decide),
          aeneas_array_set_ne a1 1#usize p1 0 (by decide) (by decide),
          array_set_get_eq a0 0#usize o 0 rfl (by decide)]
      simp [o, absWide_one]
    · dsimp only [a4, a3, a2]
      rw [aeneas_array_set_ne a3 3#usize p3 1 (by decide) (by decide),
          aeneas_array_set_ne a2 2#usize p2 1 (by decide) (by decide),
          array_set_get_eq a1 1#usize p1 1 rfl (by decide)]
      simp [ep1, absWide_one]
    · dsimp only [a4, a3]
      rw [aeneas_array_set_ne a3 3#usize p3 2 (by decide) (by decide),
          array_set_get_eq a2 2#usize p2 2 rfl (by decide)]
      simp [ep2, ep1, absWide_one, pow_two]
    · dsimp only [a4]
      rw [array_set_get_eq a3 3#usize p3 3 rfl (by decide)]
      simp [ep3, ep2, ep1, absWide_one, pow_succ]

/-! ### `prover.fold publicWeights alpha0 true` -/

theorem prover_fold_group_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 : aspis_core.field.wide_exact.WideExact)
    (hlen : publicWeights.val.length = 1024)
    (hpubc : ∀ j : Fin 1024, CanonWideExact publicWeights.val[j.val]!)
    (hpube : ∀ j : Fin 1024, absWide publicWeights.val[j.val]! = PTOP.GuardModel.publicWeightFixed c j)
    (ha0c : CanonWideExact alpha0) (ha0e : absWide alpha0 = c.alpha0)
    (j : Fin 256) :
    ∃ we, prover.fold_group publicWeights
        (Usize.ofNatCore (4 * j.val) (by have := j.isLt; scalar_tac)) alpha0 true = ok we ∧
      CanonWideExact we ∧ absWide we = PTOP.GuardModel.foldedWeightFixed c j := by
  let atU : Usize := Usize.ofNatCore (4 * j.val) (by have := j.isLt; scalar_tac)
  have h0 : atU.val = 4 * j.val := rfl
  have h1 : (Usize.wrapping_add atU 1#usize).val = 4 * j.val + 1 :=
    usize_add_val platform atU 1#usize (by have := j.isLt; change 4 * j.val + 1 < 2 ^ 32; omega)
  have h2 : (Usize.wrapping_add atU 2#usize).val = 4 * j.val + 2 :=
    usize_add_val platform atU 2#usize (by have := j.isLt; change 4 * j.val + 2 < 2 ^ 32; omega)
  have h3 : (Usize.wrapping_add atU 3#usize).val = 4 * j.val + 3 :=
    usize_add_val platform atU 3#usize (by have := j.isLt; change 4 * j.val + 3 < 2 ^ 32; omega)
  let q0 := publicWeights.val[4 * j.val]!
  let q1 := publicWeights.val[4 * j.val + 1]!
  let q2 := publicWeights.val[4 * j.val + 2]!
  let q3 := publicWeights.val[4 * j.val + 3]!
  have cq0 : CanonWideExact q0 := hpubc ⟨4 * j.val, by have := j.isLt; omega⟩
  have cq1 : CanonWideExact q1 := hpubc ⟨4 * j.val + 1, by have := j.isLt; omega⟩
  have cq2 : CanonWideExact q2 := hpubc ⟨4 * j.val + 2, by have := j.isLt; omega⟩
  have cq3 : CanonWideExact q3 := hpubc ⟨4 * j.val + 3, by have := j.isLt; omega⟩
  obtain ⟨we4, hwe4, c4, e4⟩ := wide_mul_refines alpha0 q1 ha0c cq1
  obtain ⟨we5, hwe5, c5, e5⟩ := wide_add_refines q2 we4 cq2 c4
  obtain ⟨we6, hwe6, c6, e6⟩ := wide_mul_refines alpha0 we5 ha0c c5
  obtain ⟨we7, hwe7, c7, e7⟩ := wide_add_refines q3 we6 cq3 c6
  obtain ⟨we8, hwe8, c8, e8⟩ := wide_mul_refines alpha0 we7 ha0c c7
  obtain ⟨we9, hwe9, c9, e9⟩ := wide_add_refines q0 we8 cq0 c8
  obtain ⟨we, hwe, cwe, ewe⟩ := wide_mul_m31_refines we9 weights.QUARTER c9 m31_quarter_canon
  refine ⟨we, ?_, cwe, ?_⟩
  · unfold prover.fold_group
    rw [if_pos rfl,
        slice_idx_ok publicWeights atU (by have := j.isLt; omega), bind_ok,
        lift, bind_ok,
        slice_idx_ok publicWeights (Usize.wrapping_add atU 3#usize) (by have := j.isLt; omega), bind_ok,
        lift, bind_ok,
        slice_idx_ok publicWeights (Usize.wrapping_add atU 2#usize) (by have := j.isLt; omega), bind_ok,
        lift, bind_ok,
        slice_idx_ok publicWeights (Usize.wrapping_add atU 1#usize) (by have := j.isLt; omega), bind_ok]
    rw [h0, h1, h2, h3]
    rw [hwe4, bind_ok, hwe5, bind_ok, hwe6, bind_ok, hwe7, bind_ok,
        hwe8, bind_ok, hwe9, bind_ok, hwe]
  · rw [ewe, algebraMap_m31_wide_quarter, e9, e8, e7, e6, e5, e4, ha0e]
    have eq0 : absWide q0 = PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val, by have := j.isLt; omega⟩ :=
      hpube ⟨4 * j.val, by have := j.isLt; omega⟩
    have eq1 : absWide q1 = PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val + 1, by have := j.isLt; omega⟩ :=
      hpube ⟨4 * j.val + 1, by have := j.isLt; omega⟩
    have eq2 : absWide q2 = PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val + 2, by have := j.isLt; omega⟩ :=
      hpube ⟨4 * j.val + 2, by have := j.isLt; omega⟩
    have eq3 : absWide q3 = PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val + 3, by have := j.isLt; omega⟩ :=
      hpube ⟨4 * j.val + 3, by have := j.isLt; omega⟩
    have h0' : (⟨4 * j.val + (0 : Fin 4).val, by have := j.isLt; omega⟩ : Fin 1024) = ⟨4 * j.val, by have := j.isLt; omega⟩ :=
      Fin.ext (by simp)
    have h1' : (⟨4 * j.val + (1 : Fin 4).val, by have := j.isLt; omega⟩ : Fin 1024) = ⟨4 * j.val + 1, by have := j.isLt; omega⟩ := rfl
    have h2' : (⟨4 * j.val + (2 : Fin 4).val, by have := j.isLt; omega⟩ : Fin 1024) = ⟨4 * j.val + 2, by have := j.isLt; omega⟩ := rfl
    have h3' : (⟨4 * j.val + (3 : Fin 4).val, by have := j.isLt; omega⟩ : Fin 1024) = ⟨4 * j.val + 3, by have := j.isLt; omega⟩ := rfl
    have hp0 : (![0, 3, 2, 1] : Fin 4 → Nat) 0 = 0 := rfl
    have hp1 : (![0, 3, 2, 1] : Fin 4 → Nat) 1 = 3 := rfl
    have hp2 : (![0, 3, 2, 1] : Fin 4 → Nat) 2 = 2 := rfl
    have hp3 : (![0, 3, 2, 1] : Fin 4 → Nat) 3 = 1 := rfl
    rw [eq0, eq1, eq2, eq3]
    unfold PTOP.GuardModel.foldedWeightFixed
    rw [Fin.sum_univ_four, hp0, hp1, hp2, hp3, h0', h1', h2', h3']
    simp only [pow_zero, mul_one, pow_one, div_eq_mul_inv]
    set x0 := PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val, by have := j.isLt; omega⟩
    set x1 := PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val + 1, by have := j.isLt; omega⟩
    set x2 := PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val + 2, by have := j.isLt; omega⟩
    set x3 := PTOP.GuardModel.publicWeightFixed c ⟨4 * j.val + 3, by have := j.isLt; omega⟩
    set a := c.alpha0
    set q : FieldInstance54.WideE := (4 : FieldInstance54.WideE)⁻¹
    have ht3 : a * x3 * q = x3 * a * q := by rw [mul_comm a x3]
    have ht2 : a * (a * x2) * q = x2 * a ^ 2 * q := by
      rw [pow_two, ← mul_assoc a a x2, mul_comm (a * a) x2]
    have ht1 : a * (a * (a * x1)) * q = x1 * a ^ 3 * q := by
      rw [show (3 : Nat) = 2 + 1 from rfl, pow_succ, pow_two,
          ← mul_assoc a a (a * x1), ← mul_assoc (a * a) a x1, mul_comm (a * a * a) x1]
    rw [mul_comm q, add_mul, mul_add, add_mul, mul_add, mul_add, add_mul, ht3, ht2, ht1,
        add_comm (x2 * a ^ 2 * q) (x1 * a ^ 3 * q),
        add_comm (x3 * a * q) (x1 * a ^ 3 * q + x2 * a ^ 2 * q),
        ← add_assoc (x0 * q) (x1 * a ^ 3 * q + x2 * a ^ 2 * q) (x3 * a * q),
        ← add_assoc (x0 * q) (x1 * a ^ 3 * q) (x2 * a ^ 2 * q)]

theorem prover_fold_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 : aspis_core.field.wide_exact.WideExact)
    (hlen : publicWeights.val.length = 1024)
    (hpubc : ∀ j : Fin 1024, CanonWideExact publicWeights.val[j.val]!)
    (hpube : ∀ j : Fin 1024, absWide publicWeights.val[j.val]! = PTOP.GuardModel.publicWeightFixed c j)
    (ha0c : CanonWideExact alpha0) (ha0e : absWide alpha0 = c.alpha0) :
    ∃ w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact,
      prover.fold publicWeights alpha0 true = ok w1 ∧
      w1.val.length = 256 ∧
      (∀ j : Fin 256, CanonWideExact w1.val[j.val]!) ∧
      (∀ j : Fin 256, absWide w1.val[j.val]! = PTOP.GuardModel.foldedWeightFixed c j) := by
  have hstep : ∀ (out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (i : Usize),
      prover.fold_loop publicWeights alpha0 true 256#usize out i =
        (prover.fold_loop.body publicWeights alpha0 true 256#usize out i >>= fun cf =>
          match cf with
          | .cont (out', i') => prover.fold_loop publicWeights alpha0 true 256#usize out' i'
          | .done res => ok res) := by
    intro out i; unfold prover.fold_loop; rw [loop.eq_1]; dsimp only
    congr 1; funext r; cases r <;> rfl
  have hind : ∀ (fuel : Nat) (out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val + fuel = 256 → out.val.length = i.val →
      (∀ k : Fin 256, k.val < i.val → CanonWideExact out.val[k.val]!) →
      (∀ k : Fin 256, k.val < i.val → absWide out.val[k.val]! = PTOP.GuardModel.foldedWeightFixed c k) →
      ∃ w1, prover.fold_loop publicWeights alpha0 true 256#usize out i = ok w1 ∧
        w1.val.length = 256 ∧
        (∀ j : Fin 256, CanonWideExact w1.val[j.val]!) ∧
        (∀ j : Fin 256, absWide w1.val[j.val]! = PTOP.GuardModel.foldedWeightFixed c j) := by
    intro fuel
    induction fuel with
    | zero =>
      intro out i hfuel hout_len hc he
      have hi : i.val = 256 := by omega
      have hnot : ¬i < 256#usize := by change ¬i.val < 256; omega
      refine ⟨out, ?_, by omega, fun j => hc j (by omega), fun j => he j (by omega)⟩
      rw [hstep]; unfold prover.fold_loop.body; rw [if_neg hnot]; simp only [Bind.bind, bind_ok]
    | succ fuel ih =>
      intro out i hfuel hout_len hc he
      have hi : i.val < 256 := by omega
      have hlt : i < 256#usize := hi
      let jf : Fin 256 := ⟨i.val, hi⟩
      have h4i : Usize.wrapping_mul 4#usize i =
          Usize.ofNatCore (4 * jf.val) (by have := jf.isLt; scalar_tac) :=
        UScalar.eq_of_val_eq (usize_mul_val platform 4#usize i (by change 4 * i.val < 2 ^ 32; omega))
      obtain ⟨we, hwe, cwe, ewe⟩ := prover_fold_group_abs platform c publicWeights alpha0
        hlen hpubc hpube ha0c ha0e jf
      have hpush : ∃ out1, alloc.vec.Vec.push out we = ok out1 ∧ out1.val = out.val ++ [we] := by
        unfold alloc.vec.Vec.push
        dsimp only
        have hle : out.val.length + 1 ≤ Usize.max := by
          have : 1000 < Usize.max := by
            have := PlatformWord.usize_max_ge; omega
          omega
        have hcond : (decide (out.val.length + 1 ≤ U32.max) || decide (out.val.length + 1 ≤ Usize.max)) = true := by
          simp [hle]
        simp only [hcond, _root_.dite_true]
        refine ⟨_, rfl, ?_⟩
        simp only [alloc.vec.Vec.from, List.concat_eq_append]
        exact Slice.from_val _ _
      obtain ⟨out1, hpush_eq, hout1_val⟩ := hpush
      have hin : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        indexed_usize_progress platform 256 (by decide) i hi
      have hout1_len : out1.val.length = (Usize.wrapping_add i 1#usize).val := by
        rw [hout1_val, List.length_append, List.length_singleton, hout_len, hin]
      have hc1 : ∀ k : Fin 256, k.val < (Usize.wrapping_add i 1#usize).val →
          CanonWideExact out1.val[k.val]! := by
        intro k hk
        rw [hout1_val]
        by_cases hki : k.val < i.val
        · have hget : (out.val ++ [we])[k.val]! = out.val[k.val]! := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : k.val < out.val.length)]
          rw [hget]; exact hc k hki
        · have hkeq : k.val = i.val := by omega
          have hget : (out.val ++ [we])[k.val]! = we := by
            simp [List.getElem!_eq_getElem?_getD, hkeq, ← hout_len]
          rw [hget]; exact cwe
      have he1 : ∀ k : Fin 256, k.val < (Usize.wrapping_add i 1#usize).val →
          absWide out1.val[k.val]! = PTOP.GuardModel.foldedWeightFixed c k := by
        intro k hk
        rw [hout1_val]
        by_cases hki : k.val < i.val
        · have hget : (out.val ++ [we])[k.val]! = out.val[k.val]! := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : k.val < out.val.length)]
          rw [hget]; exact he k hki
        · have hkeq : k.val = i.val := by omega
          have hkf : k = jf := Fin.ext hkeq
          have hget : (out.val ++ [we])[k.val]! = we := by
            simp [List.getElem!_eq_getElem?_getD, hkeq, ← hout_len]
          rw [hget, hkf]; exact ewe
      obtain ⟨w1, hw1, hw1_len, hw1c, hw1e⟩ := ih out1 (Usize.wrapping_add i 1#usize)
        (by omega) hout1_len hc1 he1
      refine ⟨w1, ?_, hw1_len, hw1c, hw1e⟩
      rw [hstep]
      unfold prover.fold_loop.body
      rw [if_pos hlt, lift, bind_ok, h4i, hwe, bind_ok, hpush_eq, bind_ok, lift, bind_ok]
      simpa only [Bind.bind, bind_ok] using hw1
  unfold prover.fold
  have hlen_u : Slice.len publicWeights = 1024#usize := UScalar.eq_of_val_eq hlen
  have hdiv : (1024#usize : Usize) / 4#usize = ok 256#usize := by
    rw [usize_div_eq 1024#usize 4#usize (by decide)]; rfl
  dsimp only
  rw [hlen_u, hdiv, bind_ok]
  exact hind 256 (alloc.vec.Vec.with_capacity aspis_core.field.wide_exact.WideExact 256#usize)
    0#usize rfl rfl (fun _ h => by simp at h) (fun _ h => by simp at h)

/-! ### `lineBasis` doubling identity and `foldBasesModel` -/

theorem lineBasis_doubling {E : Type*} [Field E] (b : Nat) :
    ∀ (x : E) (k : Nat), k < 2 ^ b →
      PTOP.ProtocolRecords.lineBasis (2 ^ b + k) x =
        PTOP.ProtocolRecords.lineBasis k x * Nat.iterate (fun y => 2 * y * y - 1) b x := by
  have hl0 : ∀ (y : E), PTOP.ProtocolRecords.lineBasis 0 y = 1 := by
    intro y; unfold PTOP.ProtocolRecords.lineBasis; rfl
  induction b with
  | zero =>
    intro x k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : PTOP.ProtocolRecords.lineBasis 1 x = x := by
      conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
      simp [hl0]
    simpa [hl0] using h1
  | succ b ih =>
    intro x k hk
    have hpos : 2 ^ (b + 1) + k ≠ 0 := by positivity
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    rw [if_neg hpos]
    have h2b : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    have hmod : (2 ^ (b + 1) + k) % 2 = k % 2 := by omega
    have hdiv : (2 ^ (b + 1) + k) / 2 = 2 ^ b + k / 2 := by omega
    rw [hmod, hdiv, ih (2 * x * x - 1) (k / 2) (by omega)]
    rw [Function.iterate_succ_apply]
    by_cases hk0 : k = 0
    · subst hk0
      simp [hl0]
    · have hlk : PTOP.ProtocolRecords.lineBasis k x =
          (if k % 2 = 0 then 1 else x) * PTOP.ProtocolRecords.lineBasis (k / 2) (2 * x * x - 1) := by
        conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
        rw [if_neg hk0]
      rw [hlk]
      ring

theorem fold_basis_inner_abs (platform : I1.PlatformWord64)
    (node : aspis_core.field.M31) (hnode : CanonM31 node)
    (n : Usize) (hn : n.val ≤ 128)
    (fuel : Nat) (v : FoldVector) (k : Usize) (hfuel : k.val + fuel = n.val)
    (hvc : ∀ i : Fin 256, CanonM31 v[i.val]!)
    (hlow : ∀ i : Fin 256, i.val < k.val →
      absM31 v[n.val + i.val]! = absM31 v[i.val]! * absM31 node) :
    ∃ v1, indexedModel n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (foldBasisInnerAction node n) fuel v k = ok v1 ∧
      (∀ i : Fin 256, CanonM31 v1[i.val]!) ∧
      (∀ i : Fin 256, i.val < n.val → v1[i.val]! = v[i.val]!) ∧
      (∀ i : Fin 256, i.val < n.val →
        absM31 v1[n.val + i.val]! = absM31 v[i.val]! * absM31 node) := by
  induction fuel generalizing v k with
  | zero =>
    have hkn : k.val = n.val := by omega
    refine ⟨v, rfl, hvc, fun _ _ => rfl, fun i hi => hlow i (by omega)⟩
  | succ fuel ih =>
    have hk : k.val < n.val := by omega
    have hk256 : k.val < 256 := by omega
    have hnk : (Usize.wrapping_add n k).val = n.val + k.val :=
      usize_add_val platform n k (by omega)
    have hnk256 : (Usize.wrapping_add n k) < 256#usize := by
      change (Usize.wrapping_add n k).val < 256; omega
    obtain ⟨m1, hm1, cm1, em1⟩ := m31_mul_refines v[k.val]! node (hvc ⟨k.val, hk256⟩) hnode
    have hact : foldBasisInnerAction node n v k = ok (v.set (Usize.wrapping_add n k) m1) := by
      unfold foldBasisInnerAction
      rw [I2.idx_ok29 v k (by change k.val < 256; omega), bind_ok, hm1, bind_ok,
          guard_update_ok v (Usize.wrapping_add n k) m1 hnk256]
    have hstep : indexedModel n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (foldBasisInnerAction node n) (fuel + 1) v k =
        indexedModel n.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (foldBasisInnerAction node n) fuel (v.set (Usize.wrapping_add n k) m1)
          (Usize.wrapping_add k 1#usize) := by
      dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
    rw [hstep]
    have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      indexed_usize_progress platform n.val (by omega) k hk
    have hvc' : ∀ i : Fin 256, CanonM31 (v.set (Usize.wrapping_add n k) m1)[i.val]! := by
      intro i
      by_cases heq : i.val = (Usize.wrapping_add n k).val
      · rw [heq, aeneas_array_set_self v _ m1 (by omega)]; exact cm1
      · rw [aeneas_array_set_ne v _ m1 i.val heq i.isLt]; exact hvc i
    have hlow' : ∀ i : Fin 256, i.val < (Usize.wrapping_add k 1#usize).val →
        absM31 (v.set (Usize.wrapping_add n k) m1)[n.val + i.val]! =
          absM31 (v.set (Usize.wrapping_add n k) m1)[i.val]! * absM31 node := by
      intro i hi
      have hne_i : i.val ≠ (Usize.wrapping_add n k).val := by omega
      rw [aeneas_array_set_ne v _ m1 i.val hne_i i.isLt]
      by_cases hik : i.val = k.val
      · have heq : n.val + i.val = (Usize.wrapping_add n k).val := by omega
        rw [heq, aeneas_array_set_self v _ m1 (by omega), hik, em1]
      · have hne : n.val + i.val ≠ (Usize.wrapping_add n k).val := by omega
        rw [aeneas_array_set_ne v _ m1 (n.val + i.val) hne (by change n.val + i.val < 256; omega)]
        exact hlow i (by omega)
    obtain ⟨v1, hv1, hv1c, hv1low, hv1hi⟩ := ih (v.set (Usize.wrapping_add n k) m1)
      (Usize.wrapping_add k 1#usize) (by omega) hvc' hlow'
    refine ⟨v1, hv1, hv1c, ?_, ?_⟩
    · intro i hi
      rw [hv1low i hi, aeneas_array_set_ne v _ m1 i.val (by omega) i.isLt]
    · intro i hi
      rw [hv1hi i hi, aeneas_array_set_ne v _ m1 i.val (by omega) i.isLt]

theorem fold_basis_outer_abs (platform : I1.PlatformWord64)
    (node0 : aspis_core.field.M31) (hnode0 : CanonM31 node0) :
    let v0 := (Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO).set 0#usize aspis_core.field.M31.ONE
    ∃ v : FoldVector,
      foldBasisOuterModel 255 node0 v0 1#usize = ok v ∧
      (∀ i : Fin 256, CanonM31 v[i.val]!) ∧
      (∀ i : Fin 256, absM31 v[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absM31 node0)) := by
  have hind : ∀ (b : Nat) (fuel : Nat) (node : aspis_core.field.M31) (v : FoldVector) (n : Usize),
      b ≤ 8 → 8 - b ≤ fuel → n.val = 2 ^ b →
      CanonM31 node →
      absM31 node = Nat.iterate (fun y => 2 * y * y - 1) b (absM31 node0) →
      (∀ i : Fin 256, CanonM31 v[i.val]!) →
      (∀ i : Fin 256, i.val < 2 ^ b → absM31 v[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absM31 node0)) →
      ∃ vOut, foldBasisOuterModel fuel node v n = ok vOut ∧
        (∀ i : Fin 256, CanonM31 vOut[i.val]!) ∧
        (∀ i : Fin 256, absM31 vOut[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absM31 node0)) := by
    intro b
    have hrec : ∀ (rem : Nat) (b : Nat), b + rem = 8 →
        ∀ (fuel : Nat) (node : aspis_core.field.M31) (v : FoldVector) (n : Usize),
        rem ≤ fuel → n.val = 2 ^ b →
        CanonM31 node →
        absM31 node = Nat.iterate (fun y => 2 * y * y - 1) b (absM31 node0) →
        (∀ i : Fin 256, CanonM31 v[i.val]!) →
        (∀ i : Fin 256, i.val < 2 ^ b → absM31 v[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absM31 node0)) →
        ∃ vOut, foldBasisOuterModel fuel node v n = ok vOut ∧
          (∀ i : Fin 256, CanonM31 vOut[i.val]!) ∧
          (∀ i : Fin 256, absM31 vOut[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absM31 node0)) := by
      intro rem
      induction rem with
      | zero =>
        intro b hb fuel node v n _ hn _ _ hvc hve
        have hb8 : b = 8 := by omega
        subst hb8
        have hn256 : n.val = 256 := by simpa using hn
        refine ⟨v, ?_, hvc, fun i => hve i i.isLt⟩
        cases fuel with
        | zero => rfl
        | succ f => simp [foldBasisOuterModel, hn256]
      | succ rem ih =>
        intro b hb fuel node v n hfuel hn hnc hne hvc hve
        obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        have hb7 : b ≤ 7 := by omega
        have hpow_le : 2 ^ b ≤ 128 := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb7
          simpa using this
        have hn256 : n.val < 256 := by omega
        obtain ⟨v1, hv1, hv1c, hv1low, hv1hi⟩ := fold_basis_inner_abs platform node hnc n (by omega)
          n.val v 0#usize (by change 0 + n.val = n.val; omega) hvc (fun _ h => by simp at h)
        obtain ⟨m, hm, cm, em⟩ := m31_mul_refines node node hnc hnc
        obtain ⟨m1, hm1, cm1, em1⟩ := m31_double_refines m cm
        obtain ⟨node1, hnode1, cnode1, enode1⟩ := m31_sub_refines m1 aspis_core.field.M31.ONE cm1 m31_one_canon
        have hact : foldBasisOuterAction node v n = ok (node1, v1) := by
          unfold foldBasisOuterAction
          rw [hv1, bind_ok, hm, bind_ok, hm1, bind_ok, hnode1, bind_ok]
        have hstep : foldBasisOuterModel (fuel' + 1) node v n =
            foldBasisOuterModel fuel' node1 v1 (Usize.wrapping_mul n 2#usize) := by
          dsimp only [foldBasisOuterModel]
          rw [if_pos hn256, hact, bind_ok]; rfl
        rw [hstep]
        have hn2 : (Usize.wrapping_mul n 2#usize).val = 2 ^ (b + 1) := by
          rw [usize_mul_val platform n 2#usize (by change n.val * 2 < 2 ^ 32; omega), hn]
          change 2 ^ b * 2 = 2 ^ (b + 1); ring
        have hne1 : absM31 node1 = Nat.iterate (fun y => 2 * y * y - 1) (b + 1) (absM31 node0) := by
          rw [enode1, em1, em, absM31_one, hne, Function.iterate_succ_apply']; ring
        have hv1e : ∀ i : Fin 256, i.val < 2 ^ (b + 1) →
            absM31 v1[i.val]! = PTOP.ProtocolRecords.lineBasis i.val (absM31 node0) := by
          intro i hi
          by_cases hlt : i.val < 2 ^ b
          · rw [hv1low i (by omega)]; exact hve i hlt
          · have h2b1 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
            have hsub_lt : i.val - 2 ^ b < 2 ^ b := by omega
            have hadd : n.val + (i.val - 2 ^ b) = i.val := by omega
            have h := hv1hi ⟨i.val - 2 ^ b, by omega⟩ (by change i.val - 2 ^ b < n.val; omega)
            rw [hadd] at h
            rw [h, hve ⟨i.val - 2 ^ b, by omega⟩ hsub_lt, hne]
            have hlb := lineBasis_doubling b (absM31 node0) (i.val - 2 ^ b) hsub_lt
            have hadd2 : 2 ^ b + (i.val - 2 ^ b) = i.val := by omega
            rw [hadd2] at hlb; exact hlb.symm
        exact ih (b + 1) (by omega) fuel' node1 v1 (Usize.wrapping_mul n 2#usize)
          (by omega) hn2 cnode1 hne1 hv1c hv1e
    intro fuel node v n hb hfuel hn hnc hne hvc hve
    exact hrec (8 - b) b (by omega) fuel node v n hfuel hn hnc hne hvc hve
  dsimp only
  have hv0c : ∀ i : Fin 256, CanonM31
      ((Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO).set 0#usize aspis_core.field.M31.ONE)[i.val]! := by
    intro i
    by_cases hi : i.val = 0
    · rw [array_set_get_eq _ 0#usize _ i.val hi (by decide)]; exact m31_one_canon
    · rw [aeneas_array_set_ne _ 0#usize _ i.val hi (by change i.val < 256; exact i.isLt),
          aeneas_array_repeat_get _ i.val (by change i.val < 256; exact i.isLt)]; exact m31_zero_canon
  have hv0e : ∀ i : Fin 256, i.val < 2 ^ 0 →
      absM31 ((Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO).set 0#usize aspis_core.field.M31.ONE)[i.val]! =
        PTOP.ProtocolRecords.lineBasis i.val (absM31 node0) := by
    intro i hi
    have hi0 : i.val = 0 := by omega
    rw [array_set_get_eq _ 0#usize _ i.val hi0 (by decide), hi0]
    unfold PTOP.ProtocolRecords.lineBasis; simp [absM31_one]
  exact hind 0 255 node0
    ((Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO).set 0#usize aspis_core.field.M31.ONE)
    1#usize (by decide) (by decide) rfl hnode0 rfl hv0c hv0e

theorem fold_bases_model_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (w : weights.Weights)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize)
    (hagg : AggregateInputsMatch platform c raw1 w publicWeights alpha0 alpha1 queries) :
    ∃ fb : FbTable,
      foldBasesModel platform queries 88
        (Aeneas.Std.Array.repeat 88#usize
          (Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO)) 0#usize true =
        ok (fb, true) ∧
      (∀ (i : Fin 88) (d : Fin 256), CanonM31 (fb[i.val]!)[d.val]!) ∧
      (∀ (q : Fin 22) (s : Fin 4) (d : Fin 256),
        absM31 (fb[4 * q.val + s.val]!)[d.val]! =
          PTOP.ProtocolRecords.lineBasis d.val (PTOP.GuardModel.limb (c.node (4 * (c.queries q / 4) + s.val)).re 0)) := by
  have hfibre : ∀ idx : Usize, idx.val < 2 ^ 18 →
      aspis_core.r0.domain.FibreIndex.new idx = ok (core.result.Result.Ok idx) := by
    intro idx hidx
    unfold aspis_core.r0.domain.FibreIndex.new aspis_core.r0.FIBRE_COUNT
    have hshl : (1#usize : Usize) <<< 18#i32 = ok (Usize.ofNatCore (2 ^ 18) (by scalar_tac)) :=
      PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
        (by decide) (by decide) (by decide) (Usize.ofNatCore (2 ^ 18) (by scalar_tac))
        (by simp [Usize.ofNatCore])
    rw [hshl, bind_ok, if_pos (by change idx.val < 2 ^ 18; exact hidx)]
  have hind : ∀ (fuel : Nat) (out : FbTable) (i : Usize),
      i.val + fuel = 88 →
      (∀ (j : Fin 88), j.val < i.val → ∀ d : Fin 256, CanonM31 (out[j.val]!)[d.val]!) →
      (∀ (j : Fin 88), j.val < i.val → ∀ d : Fin 256,
        absM31 (out[j.val]!)[d.val]! =
          PTOP.ProtocolRecords.lineBasis d.val (PTOP.GuardModel.limb
            (c.node (4 * (c.queries ⟨j.val / 4, by have := j.isLt; omega⟩ / 4) + j.val % 4)).re 0)) →
      ∃ fb : FbTable,
        foldBasesModel platform queries fuel out i true = ok (fb, true) ∧
        (∀ (j : Fin 88) (d : Fin 256), CanonM31 (fb[j.val]!)[d.val]!) ∧
        (∀ (j : Fin 88) (d : Fin 256),
          absM31 (fb[j.val]!)[d.val]! =
            PTOP.ProtocolRecords.lineBasis d.val (PTOP.GuardModel.limb
              (c.node (4 * (c.queries ⟨j.val / 4, by have := j.isLt; omega⟩ / 4) + j.val % 4)).re 0)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro out i hfuel hc he
      have hi : i.val = 88 := by omega
      exact ⟨out, rfl, fun j => hc j (by omega), fun j => he j (by omega)⟩
    | succ fuel ih =>
      intro out i hfuel hc he
      have hi : i.val < 88 := by omega
      let qf : Fin 22 := ⟨i.val / 4, by omega⟩
      have hi1 : i / 4#usize = ok (Usize.ofNatCore qf.val (by have := qf.isLt; scalar_tac)) :=
        usize_div_eq i 4#usize (by decide)
      have hi2 : Aeneas.Std.Array.index_usize queries (Usize.ofNatCore qf.val (by have := qf.isLt; scalar_tac)) =
          ok queries[qf.val]! :=
        I2.idx_ok29 queries _ (by change qf.val < 22; exact qf.isLt)
      let i3 : Usize := UScalar.cast .Usize queries[qf.val]!
      have hi3_val : i3.val = (queries[qf.val]!).val :=
        PlatformWord.cast_u32_to_usize_val queries[qf.val]!
      let i4 : Usize := Usize.ofNatCore (i3.val / 4) (by have := hagg.queries_lt qf; rw [hi3_val]; scalar_tac)
      have hi4 : i3 / 4#usize = ok i4 := usize_div_eq i3 4#usize (by decide)
      let i6 : Usize := Usize.ofNatCore (i.val % 4) (by scalar_tac)
      have hi6 : i % 4#usize = ok i6 := usize_rem_eq i 4#usize (by decide)
      let idxU : Usize := Usize.wrapping_add (Usize.wrapping_mul 4#usize i4) i6
      have hidx_val : idxU.val = 4 * (c.queries qf / 4) + i.val % 4 := by
        have hmul := usize_mul_val platform 4#usize i4 (by
          change 4 * (i3.val / 4) < 2 ^ 32; have := hagg.queries_lt qf; omega)
        have hadd := usize_add_val platform (Usize.wrapping_mul 4#usize i4) i6 (by
          rw [hmul]; change 4 * (i3.val / 4) + i.val % 4 < 2 ^ 32; have := hagg.queries_lt qf; omega)
        rw [hadd, hmul]
        change 4 * (i3.val / 4) + i.val % 4 = _
        rw [hi3_val, hagg.queries_eq qf]
      have hidx_lt : idxU.val < 2 ^ 18 := by
        rw [hidx_val]; have := hagg.queries_lt qf; rw [hagg.queries_eq qf] at this; omega
      obtain ⟨node, hnode, cnode, enode⟩ := hagg.line_node_eq idxU hidx_lt
      obtain ⟨v2, hv2, cv2, ev2⟩ := fold_basis_outer_abs platform node cnode
      have hact : foldBasesAction platform queries out i true = ok (out.set i v2, true) := by
        unfold foldBasesAction
        rw [hi1, bind_ok, hi2, bind_ok, lift, bind_ok, hi4, bind_ok, hi6, bind_ok]
        have hinner_r : (do
            let rf ← aspis_core.r0.domain.FibreIndex.new idxU
            match rf with
            | core.result.Result.Ok v =>
              let node ← fast_domain.line_node v
              let v1 := Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO
              let v2 ← foldBasisOuterModel 255 node (v1.set 0#usize aspis_core.field.M31.ONE) 1#usize
              ok (core.result.Result.Ok v2)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err verifier.Error.Rejected)) =
            ok (core.result.Result.Ok v2) := by
          rw [hfibre idxU hidx_lt, bind_ok]
          change (do
            let node ← fast_domain.line_node idxU
            let v1 := Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO
            let v2 ← foldBasisOuterModel 255 node (v1.set 0#usize aspis_core.field.M31.ONE) 1#usize
            ok (core.result.Result.Ok v2)) = _
          rw [hnode, bind_tc_eq, bind_ok]
          dsimp only
          rw [hv2, bind_tc_eq, bind_ok]
        change (do
          let r ← (do
            let rf ← aspis_core.r0.domain.FibreIndex.new idxU
            match rf with
            | core.result.Result.Ok v =>
              let node ← fast_domain.line_node v
              let v1 := Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO
              let v2 ← foldBasisOuterModel 255 node (v1.set 0#usize aspis_core.field.M31.ONE) 1#usize
              ok (core.result.Result.Ok v2)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err verifier.Error.Rejected))
          match r with
          | core.result.Result.Ok v => ok (out.set i v, true)
          | core.result.Result.Err _ => ok (out, false)) = ok (out.set i v2, true)
        rw [hinner_r, bind_ok]
      have hstep : foldBasesModel platform queries (fuel + 1) out i true =
          foldBasesModel platform queries fuel (out.set i v2) (Usize.wrapping_add i 1#usize) true := by
        simp only [foldBasesModel, hi, and_self, ite_true]
        rw [hact, bind_ok]; rfl
      rw [hstep]
      have hin : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        indexed_usize_progress platform 88 (by decide) i hi
      apply ih (out.set i v2) (Usize.wrapping_add i 1#usize) (by omega)
      · intro j hj d
        by_cases hji : j.val = i.val
        · rw [array_set_get_eq out i v2 j.val hji hi]; exact cv2 d
        · rw [aeneas_array_set_ne out i v2 j.val hji j.isLt]; exact hc j (by omega) d
      · intro j hj d
        by_cases hji : j.val = i.val
        · rw [array_set_get_eq out i v2 j.val hji hi, ev2 d, enode, hidx_val]
          have hqeq : (⟨j.val / 4, by have := j.isLt; omega⟩ : Fin 22) = qf := Fin.ext (by simp [qf, hji])
          rw [hqeq, hji]
        · rw [aeneas_array_set_ne out i v2 j.val hji j.isLt]; exact he j (by omega) d
  obtain ⟨fb, hfb, hfbc, hfbe⟩ := hind 88
    (Aeneas.Std.Array.repeat 88#usize (Aeneas.Std.Array.repeat 256#usize aspis_core.field.M31.ZERO))
    0#usize rfl (fun _ h => by simp at h) (fun _ h => by simp at h)
  refine ⟨fb, hfb, hfbc, fun q s d => ?_⟩
  have hidx_lt : 4 * q.val + s.val < 88 := by have := q.isLt; have := s.isLt; omega
  have h := hfbe ⟨4 * q.val + s.val, hidx_lt⟩ d
  have hdiv : (4 * q.val + s.val) / 4 = q.val := by have := s.isLt; omega
  have hmod : (4 * q.val + s.val) % 4 = s.val := by have := s.isLt; omega
  simpa [hdiv, hmod] using h

/-! ### `tail_column` and `aggregateRank0Action` -/

theorem tail_column0_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw : RawTrace)
    (hcanon : RawTraceCanon raw) (hmatch : RawTraceMatches c raw)
    (row : Usize) (hrow : row.val < 1024)
    (fuel : Nat) (v : TailVector) (k : Usize) (hfuel : k.val + fuel = 6)
    (hvc : ∀ m : Fin 21, CanonWideExact v[m.val]!)
    (hv0 : v[0]! = v[0]!)
    (hlow : ∀ m : Fin 6, m.val < k.val →
      absWide v[1 + m.val]! =
        PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c ⟨1 + m.val, by have := m.isLt; omega⟩
          (PTOP.GuardModel.physicalRow ⟨row.val, hrow⟩))) :
    ∃ v1, indexedModel 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn0Action raw row) fuel v k = ok v1 ∧
      (∀ m : Fin 21, CanonWideExact v1[m.val]!) ∧
      v1[0]! = v[0]! ∧
      (∀ m : Fin 6, absWide v1[1 + m.val]! =
        PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c ⟨1 + m.val, by have := m.isLt; omega⟩
          (PTOP.GuardModel.physicalRow ⟨row.val, hrow⟩))) ∧
      (∀ m : Fin 21, 7 ≤ m.val → v1[m.val]! = v[m.val]!) := by
  induction fuel generalizing v k with
  | zero =>
    have hk : k.val = 6 := by omega
    refine ⟨v, rfl, hvc, rfl, fun m => hlow m (by omega), fun _ _ => rfl⟩
  | succ fuel ih =>
    have hk : k.val < 6 := by omega
    let p : Usize := Usize.wrapping_mul 4#usize k
    have hp : p.val = 4 * k.val := usize_mul_val platform 4#usize k (by change 4 * k.val < 2 ^ 32; omega)
    have hp1 : (Usize.wrapping_add p 1#usize).val = 4 * k.val + 1 := by
      have := usize_add_val platform p 1#usize (by change p.val + 1 < 2 ^ 32; omega); change _ = p.val + 1 at this; omega
    have hp2 : (Usize.wrapping_add p 2#usize).val = 4 * k.val + 2 := by
      have := usize_add_val platform p 2#usize (by change p.val + 2 < 2 ^ 32; omega); change _ = p.val + 2 at this; omega
    have hp3 : (Usize.wrapping_add p 3#usize).val = 4 * k.val + 3 := by
      have := usize_add_val platform p 3#usize (by change p.val + 3 < 2 ^ 32; omega); change _ = p.val + 3 at this; omega
    have hk1 : (Usize.wrapping_add 1#usize k).val = 1 + k.val :=
      usize_add_val platform 1#usize k (by change 1 + k.val < 2 ^ 32; omega)
    let rf : Fin 1024 := ⟨row.val, hrow⟩
    let q : aspis_core.field.QM31 :=
      { c0 := { a := (raw[row.val]!)[4 * k.val]!, b := (raw[row.val]!)[4 * k.val + 1]! },
        c1 := { a := (raw[row.val]!)[4 * k.val + 2]!, b := (raw[row.val]!)[4 * k.val + 3]! } }
    have hqc : CanonQM31 q :=
      ⟨⟨hcanon rf ⟨4 * k.val, by omega⟩, hcanon rf ⟨4 * k.val + 1, by omega⟩⟩,
       ⟨hcanon rf ⟨4 * k.val + 2, by omega⟩, hcanon rf ⟨4 * k.val + 3, by omega⟩⟩⟩
    obtain ⟨we, hwe, cwe, ewe⟩ := wide_from_qm31_refines q hqc
    have hq_eq : absQ q = PTOP.GuardModel.weightAtFixed c ⟨1 + k.val, by omega⟩
        (PTOP.GuardModel.physicalRow rf) := by
      have hne0 : (⟨1 + k.val, by omega⟩ : Fin 7) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [PTOP.GuardModel.weightAtFixed, hne0, ite_false]
      have hl0 := hmatch rf ⟨4 * k.val, by omega⟩
      have hl1 := hmatch rf ⟨4 * k.val + 1, by omega⟩
      have hl2 := hmatch rf ⟨4 * k.val + 2, by omega⟩
      have hl3 := hmatch rf ⟨4 * k.val + 3, by omega⟩
      simp only [PTOP.GuardModel.raw, show 4 * k.val < 24 by omega,
        show 4 * k.val + 1 < 24 by omega, show 4 * k.val + 2 < 24 by omega,
        show 4 * k.val + 3 < 24 by omega, _root_.dite_true, PTOP.GuardModel.rawWeight] at hl0 hl1 hl2 hl3
      have hd0 : (4 * k.val) / 4 = k.val := by omega
      have hd1 : (4 * k.val + 1) / 4 = k.val := by omega
      have hd2 : (4 * k.val + 2) / 4 = k.val := by omega
      have hd3 : (4 * k.val + 3) / 4 = k.val := by omega
      have hm0 : (4 * k.val) % 4 = 0 := by omega
      have hm1 : (4 * k.val + 1) % 4 = 1 := by omega
      have hm2 : (4 * k.val + 2) % 4 = 2 := by omega
      have hm3 : (4 * k.val + 3) % 4 = 3 := by omega
      simp only [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3, PTOP.GuardModel.limb] at hl0 hl1 hl2 hl3
      ext <;> [exact hl0; exact hl1; exact hl2; exact hl3]
    have hact : tailColumn0Action raw row v k = ok (v.set (Usize.wrapping_add 1#usize k) we) := by
      unfold tailColumn0Action
      rw [I2.idx_ok29 raw row (by change row.val < 1024; exact hrow), bind_ok,
          I2.idx_ok29 raw[row.val]! p (by change p.val < 112; omega), bind_ok,
          I2.idx_ok29 raw[row.val]! (Usize.wrapping_add p 1#usize) (by change _ < 112; omega), bind_ok,
          I2.idx_ok29 raw[row.val]! (Usize.wrapping_add p 2#usize) (by change _ < 112; omega), bind_ok,
          I2.idx_ok29 raw[row.val]! (Usize.wrapping_add p 3#usize) (by change _ < 112; omega), bind_ok]
      rw [hp, hp1, hp2, hp3]
      rw [hwe, bind_ok, guard_update_ok v (Usize.wrapping_add 1#usize k) we (by change _ < 21; omega)]
    have hstep : indexedModel 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn0Action raw row) (fuel + 1) v k =
        indexedModel 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailColumn0Action raw row) fuel (v.set (Usize.wrapping_add 1#usize k) we)
          (Usize.wrapping_add k 1#usize) := by
      dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
    rw [hstep]
    have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      indexed_usize_progress platform 6 (by decide) k hk
    have hvc' : ∀ m : Fin 21, CanonWideExact (v.set (Usize.wrapping_add 1#usize k) we)[m.val]! := by
      intro m
      by_cases heq : m.val = (Usize.wrapping_add 1#usize k).val
      · rw [heq, aeneas_array_set_self v _ we (by change (Usize.wrapping_add 1#usize k).val < 21; omega)]; exact cwe
      · rw [aeneas_array_set_ne v _ we m.val heq m.isLt]; exact hvc m
    have hlow' : ∀ m : Fin 6, m.val < (Usize.wrapping_add k 1#usize).val →
        absWide (v.set (Usize.wrapping_add 1#usize k) we)[1 + m.val]! =
          PTOP.GuardModel.embed (PTOP.GuardModel.weightAtFixed c ⟨1 + m.val, by have := m.isLt; omega⟩
            (PTOP.GuardModel.physicalRow rf)) := by
      intro m hm
      by_cases hmk : m.val = k.val
      · have hidx : (v.set (Usize.wrapping_add 1#usize k) we)[1 + m.val]! = we := by
          have heq : 1 + m.val = (Usize.wrapping_add 1#usize k).val := by rw [hk1]; omega
          rw [heq, aeneas_array_set_self v _ we (by change (Usize.wrapping_add 1#usize k).val < 21; rw [hk1]; omega)]
        rw [hidx, ewe, hq_eq]
        congr 2; exact Fin.ext (by change 1 + k.val = 1 + m.val; omega)
      · have hne : 1 + m.val ≠ (Usize.wrapping_add 1#usize k).val := by rw [hk1]; omega
        rw [aeneas_array_set_ne v _ we (1 + m.val) hne (by change 1 + m.val < 21; have := m.isLt; omega)]
        exact hlow m (by omega)
    obtain ⟨v1, hv1, hv1c, hv10, hv1low, hv1hi⟩ := ih (v.set (Usize.wrapping_add 1#usize k) we)
      (Usize.wrapping_add k 1#usize) (by omega) hvc' rfl hlow'
    refine ⟨v1, hv1, hv1c, ?_, hv1low, ?_⟩
    · rw [hv10, aeneas_array_set_ne v _ we 0 (by change 0 ≠ (Usize.wrapping_add 1#usize k).val; rw [hk1]; omega) (by decide)]
    · intro m hm
      rw [hv1hi m hm, aeneas_array_set_ne v _ we m.val (by change m.val ≠ (Usize.wrapping_add 1#usize k).val; rw [hk1]; have := hk; omega) m.isLt]

theorem tail_column1_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (publicWeights w1 : Slice aspis_core.field.wide_exact.WideExact)
    (a0 : Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 4#usize)
    (hpub_len : publicWeights.val.length = 1024)
    (hpubc : ∀ j : Fin 1024, CanonWideExact publicWeights.val[j.val]!)
    (hpube : ∀ j : Fin 1024, absWide publicWeights.val[j.val]! = PTOP.GuardModel.publicWeightFixed c j)
    (hw1_len : w1.val.length = 256)
    (hw1c : ∀ j : Fin 256, CanonWideExact w1.val[j.val]!)
    (hw1e : ∀ j : Fin 256, absWide w1.val[j.val]! = PTOP.GuardModel.foldedWeightFixed c j)
    (ha0c : ∀ k : Fin 4, CanonWideExact a0[k.val]!)
    (ha0e : ∀ k : Fin 4, absWide a0[k.val]! = c.alpha0 ^ k.val)
    (j : Usize) (hj : j.val < 1024)
    (v : TailVector)
    (hvc : ∀ m : Fin 21, CanonWideExact v[m.val]!)
    (hv_hi : ∀ m : Fin 21, 7 ≤ m.val → absWide v[m.val]! = 0) :
    ∃ v1, indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn1Action publicWeights w1 a0 j) 4 v 0#usize = ok v1 ∧
      (∀ m : Fin 21, CanonWideExact v1[m.val]!) ∧
      (∀ m : Fin 21, m.val < 7 → v1[m.val]! = v[m.val]!) ∧
      (∀ m : Fin 21, 7 ≤ m.val → m.val < 14 →
        absWide v1[m.val]! = ∑ t : Fin 4,
          if m.val = 7 + j.val % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) t then
            PTOP.GuardModel.publicWeightFixed c ⟨4 * (j.val / 4) + t.val, by omega⟩ / 4
          else 0) ∧
      (∀ m : Fin 21, 14 ≤ m.val →
        absWide v1[m.val]! = ∑ t : Fin 4,
          if m.val = 14 + (j.val / 4) % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) t then
            PTOP.GuardModel.foldedWeightFixed c ⟨4 * (j.val / 16) + t.val, by omega⟩ *
              c.alpha0 ^ (j.val % 4) / 4
          else 0) := by
  have hperm_inj : ∀ t1 t2 : Fin 4,
      (![0, 3, 2, 1] : Fin 4 → Nat) t1 = (![0, 3, 2, 1] : Fin 4 → Nat) t2 → t1 = t2 := by
    decide
  have hind : ∀ (fuel : Nat) (v : TailVector) (t : Usize),
      t.val + fuel = 4 →
      (∀ m : Fin 21, CanonWideExact v[m.val]!) →
      (∀ m : Fin 21, 7 ≤ m.val → m.val < 14 →
        absWide v[m.val]! = ∑ s : Fin 4,
          if s.val < t.val ∧ m.val = 7 + j.val % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) s then
            PTOP.GuardModel.publicWeightFixed c ⟨4 * (j.val / 4) + s.val, by omega⟩ / 4
          else 0) →
      (∀ m : Fin 21, 14 ≤ m.val →
        absWide v[m.val]! = ∑ s : Fin 4,
          if s.val < t.val ∧ m.val = 14 + (j.val / 4) % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) s then
            PTOP.GuardModel.foldedWeightFixed c ⟨4 * (j.val / 16) + s.val, by omega⟩ *
              c.alpha0 ^ (j.val % 4) / 4
          else 0) →
      ∃ v1, indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailColumn1Action publicWeights w1 a0 j) fuel v t = ok v1 ∧
        (∀ m : Fin 21, CanonWideExact v1[m.val]!) ∧
        (∀ m : Fin 21, m.val < 7 → v1[m.val]! = v[m.val]!) ∧
        (∀ m : Fin 21, 7 ≤ m.val → m.val < 14 →
          absWide v1[m.val]! = ∑ s : Fin 4,
            if m.val = 7 + j.val % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) s then
              PTOP.GuardModel.publicWeightFixed c ⟨4 * (j.val / 4) + s.val, by omega⟩ / 4
            else 0) ∧
        (∀ m : Fin 21, 14 ≤ m.val →
          absWide v1[m.val]! = ∑ s : Fin 4,
            if m.val = 14 + (j.val / 4) % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) s then
              PTOP.GuardModel.foldedWeightFixed c ⟨4 * (j.val / 16) + s.val, by omega⟩ *
                c.alpha0 ^ (j.val % 4) / 4
            else 0) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v t hfuel hvc hmid hhi
      have ht : t.val = 4 := by omega
      refine ⟨v, rfl, hvc, fun _ _ => rfl, ?_, ?_⟩
      · intro m hm1 hm2
        rw [hmid m hm1 hm2]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hs : s.val < t.val := by have := s.isLt; omega
        simp only [hs, true_and]
      · intro m hm
        rw [hhi m hm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hs : s.val < t.val := by have := s.isLt; omega
        simp only [hs, true_and]
    | succ fuel ih =>
      intro v t hfuel hvc hmid hhi
      have ht : t.val < 4 := by omega
      let tf : Fin 4 := ⟨t.val, ht⟩
      let iU : Usize := Usize.ofNatCore (j.val / 4) (by have := j.hBounds; omega)
      have hiU : j / 4#usize = ok iU := usize_div_eq j 4#usize (by decide)
      let i2 : Usize := Usize.wrapping_add (Usize.wrapping_mul 4#usize iU) t
      have hi2_val : i2.val = 4 * (j.val / 4) + t.val := by
        have hm := usize_mul_val platform 4#usize iU (by change 4 * (j.val / 4) < 2 ^ 32; omega)
        have ha := usize_add_val platform (Usize.wrapping_mul 4#usize iU) t (by rw [hm]; change 4 * (j.val / 4) + t.val < 2 ^ 32; omega)
        rw [ha, hm]; rfl
      let i3 : Usize := Usize.ofNatCore (j.val % 4) (by have := j.hBounds; omega)
      have hi3 : j % 4#usize = ok i3 := usize_rem_eq j 4#usize (by decide)
      let i5 : Usize := weights.PERM[t.val]!
      have hi5_val : i5.val = (![0, 3, 2, 1] : Fin 4 → Nat) tf := perm_val tf
      have hperm_le : ∀ x : Fin 4, (![0, 3, 2, 1] : Fin 4 → Nat) x ≤ 3 := by decide
      have hi5_le : i5.val ≤ 3 := by rw [hi5_val]; exact hperm_le tf
      let i6 : Usize := Usize.wrapping_add (Usize.wrapping_add 7#usize i3) i5
      have hi6_val : i6.val = 7 + j.val % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) tf := by
        have h73 := usize_add_val platform 7#usize i3 (by change 7 + j.val % 4 < 2 ^ 32; omega)
        have h735 := usize_add_val platform (Usize.wrapping_add 7#usize i3) i5 (by rw [h73]; change 7 + j.val % 4 + i5.val < 2 ^ 32; omega)
        rw [h735, h73, hi5_val]; rfl
      let i7 : Usize := Usize.ofNatCore (j.val / 16) (by have := j.hBounds; omega)
      have hi7 : j / 16#usize = ok i7 := usize_div_eq j 16#usize (by decide)
      let i9 : Usize := Usize.wrapping_add (Usize.wrapping_mul 4#usize i7) t
      have hi9_val : i9.val = 4 * (j.val / 16) + t.val := by
        have hm := usize_mul_val platform 4#usize i7 (by change 4 * (j.val / 16) < 2 ^ 32; omega)
        have ha := usize_add_val platform (Usize.wrapping_mul 4#usize i7) t (by rw [hm]; change 4 * (j.val / 16) + t.val < 2 ^ 32; omega)
        rw [ha, hm]; rfl
      let i10 : Usize := Usize.ofNatCore ((j.val / 4) % 4) (by have := j.hBounds; omega)
      have hi10 : iU % 4#usize = ok i10 := usize_rem_eq iU 4#usize (by decide)
      let i12 : Usize := Usize.wrapping_add (Usize.wrapping_add 14#usize i10) i5
      have hi12_val : i12.val = 14 + (j.val / 4) % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) tf := by
        have h14 := usize_add_val platform 14#usize i10 (by change 14 + (j.val / 4) % 4 < 2 ^ 32; omega)
        have h145 := usize_add_val platform (Usize.wrapping_add 14#usize i10) i5 (by rw [h14]; change 14 + (j.val / 4) % 4 + i5.val < 2 ^ 32; omega)
        rw [h145, h14, hi5_val]; rfl
      have hi6_bounds : 7 ≤ i6.val ∧ i6.val < 14 := by omega
      have hi12_bounds : 14 ≤ i12.val ∧ i12.val < 21 := by omega
      obtain ⟨we1, hwe1, cwe1, ewe1⟩ := wide_mul_m31_refines
        publicWeights.val[i2.val]! weights.QUARTER
        (by rw [hi2_val]; exact hpubc ⟨4 * (j.val / 4) + t.val, by omega⟩) m31_quarter_canon
      obtain ⟨we4, hwe4, cwe4, ewe4⟩ := wide_mul_refines
        w1.val[i9.val]! a0[i3.val]!
        (by rw [hi9_val]; exact hw1c ⟨4 * (j.val / 16) + t.val, by omega⟩)
        (ha0c ⟨j.val % 4, by omega⟩)
      obtain ⟨we5, hwe5, cwe5, ewe5⟩ := wide_mul_m31_refines we4 weights.QUARTER cwe4 m31_quarter_canon
      let v' := (v.set i6 we1).set i12 we5
      have hact : tailColumn1Action publicWeights w1 a0 j v t = ok v' := by
        unfold tailColumn1Action
        rw [hiU, bind_ok]
        dsimp only
        rw [slice_idx_ok publicWeights i2 (by omega), bind_ok, hwe1, bind_ok,
            hi3, bind_ok,
            guard_update_ok v i6 we1 (by change i6.val < 21; omega), bind_ok,
            hi7, bind_ok,
            slice_idx_ok w1 i9 (by omega), bind_ok,
            I2.idx_ok29 a0 i3 (by change j.val % 4 < 4; omega), bind_ok,
            hwe4, bind_ok, hwe5, bind_ok, hi10, bind_ok]
        rw [guard_update_ok (v.set i6 we1) i12 we5 (by change i12.val < 21; omega)]
      have hstep : indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailColumn1Action publicWeights w1 a0 j) (fuel + 1) v t =
          indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (tailColumn1Action publicWeights w1 a0 j) fuel v' (Usize.wrapping_add t 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos ht, hact, bind_ok]
      rw [hstep]
      have htn : (Usize.wrapping_add t 1#usize).val = t.val + 1 :=
        indexed_usize_progress platform 4 (by decide) t ht
      have hv'c : ∀ m : Fin 21, CanonWideExact v'[m.val]! := by
        intro m
        dsimp only [v']
        by_cases h12 : m.val = i12.val
        · rw [h12, aeneas_array_set_self _ i12 we5 (by change i12.val < 21; omega)]; exact cwe5
        · rw [aeneas_array_set_ne _ i12 we5 m.val h12 (by change m.val < 21; exact m.isLt)]
          by_cases h6 : m.val = i6.val
          · rw [h6, aeneas_array_set_self _ i6 we1 (by change i6.val < 21; omega)]; exact cwe1
          · rw [aeneas_array_set_ne _ i6 we1 m.val h6 (by change m.val < 21; exact m.isLt)]; exact hvc m
      have hv'mid : ∀ m : Fin 21, 7 ≤ m.val → m.val < 14 →
          absWide v'[m.val]! = ∑ s : Fin 4,
            if s.val < (Usize.wrapping_add t 1#usize).val ∧
                m.val = 7 + j.val % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) s then
              PTOP.GuardModel.publicWeightFixed c ⟨4 * (j.val / 4) + s.val, by omega⟩ / 4
            else 0 := by
        intro m hm1 hm2
        dsimp only [v']
        rw [aeneas_array_set_ne _ i12 we5 m.val (by omega) (by change m.val < 21; exact m.isLt)]
        by_cases h6 : m.val = i6.val
        · rw [h6, aeneas_array_set_self _ i6 we1 (by change i6.val < 21; omega), ewe1, algebraMap_m31_wide_quarter]
          have hpw : absWide publicWeights.val[i2.val]! =
              PTOP.GuardModel.publicWeightFixed c ⟨4 * (j.val / 4) + tf.val, by omega⟩ := by
            rw [hi2_val]; exact hpube ⟨4 * (j.val / 4) + t.val, by omega⟩
          rw [hpw, mul_comm, ← div_eq_mul_inv]
          symm
          rw [Finset.sum_eq_single tf]
          · rw [if_pos ⟨by change t.val < _; omega, hi6_val⟩]
          · intro s _ hs
            rw [if_neg]
            rintro ⟨_, hmeq⟩
            exact hs (hperm_inj s tf (by omega))
          · intro h; exact absurd (Finset.mem_univ tf) h
        · rw [aeneas_array_set_ne _ i6 we1 m.val h6 (by change m.val < 21; exact m.isLt), hmid m hm1 hm2]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          by_cases hst : s.val = t.val
          · have hsf : s = tf := Fin.ext hst
            subst hsf
            have hne : m.val ≠ 7 + j.val % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) tf := by omega
            simp only [hne, and_false, ite_false]
          · have hiff : s.val < (Usize.wrapping_add t 1#usize).val ↔ s.val < t.val := by omega
            simp only [hiff]
      have hv'hi : ∀ m : Fin 21, 14 ≤ m.val →
          absWide v'[m.val]! = ∑ s : Fin 4,
            if s.val < (Usize.wrapping_add t 1#usize).val ∧
                m.val = 14 + (j.val / 4) % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) s then
              PTOP.GuardModel.foldedWeightFixed c ⟨4 * (j.val / 16) + s.val, by omega⟩ *
                c.alpha0 ^ (j.val % 4) / 4
            else 0 := by
        intro m hm
        dsimp only [v']
        by_cases h12 : m.val = i12.val
        · rw [h12, aeneas_array_set_self _ i12 we5 (by change i12.val < 21; omega), ewe5, ewe4, algebraMap_m31_wide_quarter]
          have hfw : absWide w1.val[i9.val]! =
              PTOP.GuardModel.foldedWeightFixed c ⟨4 * (j.val / 16) + tf.val, by omega⟩ := by
            rw [hi9_val]; exact hw1e ⟨4 * (j.val / 16) + t.val, by omega⟩
          have ha0' : absWide a0[i3.val]! = c.alpha0 ^ (j.val % 4) := ha0e ⟨j.val % 4, by omega⟩
          rw [hfw, ha0', mul_comm, ← div_eq_mul_inv]
          symm
          rw [Finset.sum_eq_single tf]
          · rw [if_pos ⟨by change t.val < _; omega, hi12_val⟩]
          · intro s _ hs
            rw [if_neg]
            rintro ⟨_, hmeq⟩
            exact hs (hperm_inj s tf (by omega))
          · intro h; exact absurd (Finset.mem_univ tf) h
        · rw [aeneas_array_set_ne _ i12 we5 m.val h12 (by change m.val < 21; exact m.isLt),
              aeneas_array_set_ne _ i6 we1 m.val (by omega) (by change m.val < 21; exact m.isLt), hhi m hm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          by_cases hst : s.val = t.val
          · have hsf : s = tf := Fin.ext hst
            subst hsf
            have hne : m.val ≠ 14 + (j.val / 4) % 4 + (![0, 3, 2, 1] : Fin 4 → Nat) tf := by omega
            simp only [hne, and_false, ite_false]
          · have hiff : s.val < (Usize.wrapping_add t 1#usize).val ↔ s.val < t.val := by omega
            simp only [hiff]
      obtain ⟨v1, hv1, hv1c, hv1low, hv1mid, hv1hi⟩ := ih v' (Usize.wrapping_add t 1#usize)
        (by rw [htn]; omega) hv'c
        (fun m hm1 hm2 => by rw [hv'mid m hm1 hm2])
        (fun m hm => by rw [hv'hi m hm])
      refine ⟨v1, hv1, hv1c, ?_, hv1mid, hv1hi⟩
      intro m hm
      rw [hv1low m hm]
      dsimp only [v']
      rw [aeneas_array_set_ne (v.set i6 we1) i12 we5 m.val (by omega) (by change m.val < 21; exact m.isLt),
          aeneas_array_set_ne v i6 we1 m.val (by omega) (by change m.val < 21; exact m.isLt)]
  exact hind 4 v 0#usize rfl hvc
    (fun m hm1 _ => by rw [hv_hi m hm1]; simp)
    (fun m hm => by rw [hv_hi m (by omega)]; simp)

theorem aggregate_rank0_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (w : weights.Weights)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize)
    (hagg : AggregateInputsMatch platform c raw1 w publicWeights alpha0 alpha1 queries)
    (w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (hw1_len : w1.val.length = 256)
    (hw1c : ∀ j : Fin 256, CanonWideExact w1.val[j.val]!)
    (hw1e : ∀ j : Fin 256, absWide w1.val[j.val]! = PTOP.GuardModel.foldedWeightFixed c j)
    (a0 : Aeneas.Std.Array aspis_core.field.wide_exact.WideExact 4#usize)
    (ha0c : ∀ k : Fin 4, CanonWideExact a0[k.val]!)
    (ha0e : ∀ k : Fin 4, absWide a0[k.val]! = c.alpha0 ^ k.val) :
    ∃ table1 : TailTable,
      indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (aggregateRank0Action raw1 w publicWeights w1 a0) 1024
        (Aeneas.Std.Array.repeat 1024#usize
          (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)) 0#usize =
        ok table1 ∧
      (∀ (j : Fin 1024) (k : Fin 21), CanonWideExact (table1[j.val]!)[k.val]!) ∧
      (∀ (j : Fin 1024) (k : Fin 21),
        absWide (table1[j.val]!)[k.val]! = PTOP.GuardModel.tailColumnFixed c j k) := by
  have hind : ∀ (fuel : Nat) (table : TailTable) (j : Usize),
      j.val + fuel = 1024 →
      (∀ (i : Fin 1024), i.val < j.val → ∀ k : Fin 21, CanonWideExact (table[i.val]!)[k.val]!) →
      (∀ (i : Fin 1024), i.val < j.val → ∀ k : Fin 21,
        absWide (table[i.val]!)[k.val]! = PTOP.GuardModel.tailColumnFixed c i k) →
      ∃ table1 : TailTable,
        indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (aggregateRank0Action raw1 w publicWeights w1 a0) fuel table j = ok table1 ∧
        (∀ (i : Fin 1024) (k : Fin 21), CanonWideExact (table1[i.val]!)[k.val]!) ∧
        (∀ (i : Fin 1024) (k : Fin 21),
          absWide (table1[i.val]!)[k.val]! = PTOP.GuardModel.tailColumnFixed c i k) := by
    intro fuel
    induction fuel with
    | zero =>
      intro table j hfuel hc he
      have hj : j.val = 1024 := by omega
      exact ⟨table, rfl, fun i => hc i (by omega), fun i => he i (by omega)⟩
    | succ fuel ih =>
      intro table j hfuel hc he
      have hj : j.val < 1024 := by omega
      let jf : Fin 1024 := ⟨j.val, hj⟩
      have hj_eq : j = Usize.ofNatCore jf.val (by have := jf.isLt; scalar_tac) :=
        UScalar.eq_of_val_eq rfl
      obtain ⟨row, hrow_eq, hrow_lt, hrow_ord⟩ := hagg.row_order jf
      obtain ⟨q0, hq0_eq, cq0, eq0⟩ := hagg.w0_eq jf
      obtain ⟨we0, hwe0, cwe0, ewe0⟩ := wide_from_qm31_refines q0 cq0
      let v0 := (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO).set 0#usize we0
      have hv0c : ∀ m : Fin 21, CanonWideExact v0[m.val]! := by
        intro m
        dsimp only [v0]
        by_cases hm : m.val = 0
        · rw [array_set_get_eq _ 0#usize _ m.val hm (by decide)]; exact cwe0
        · rw [aeneas_array_set_ne _ 0#usize _ m.val hm (by change m.val < 21; exact m.isLt),
              aeneas_array_repeat_get _ m.val (by change m.val < 21; exact m.isLt)]; exact wide_zero_canon
      obtain ⟨v1, hv1, hv1c, hv10, hv1low, hv1hi⟩ := tail_column0_abs platform c raw1
        hagg.raw_canon hagg.raw_match row hrow_lt 6 v0 0#usize rfl hv0c rfl (fun _ h => by simp at h)
      have hv1_hi0 : ∀ m : Fin 21, 7 ≤ m.val → absWide v1[m.val]! = 0 := by
        intro m hm
        rw [hv1hi m hm]
        dsimp only [v0]
        rw [aeneas_array_set_ne _ 0#usize _ m.val (by change m.val ≠ 0; omega) (by change m.val < 21; exact m.isLt),
            aeneas_array_repeat_get _ m.val (by change m.val < 21; exact m.isLt)]
        exact absWide_zero
      obtain ⟨v2, hv2, hv2c, hv2low, hv2mid, hv2hi⟩ := tail_column1_abs platform c publicWeights
        (alloc.vec.Vec.deref w1) a0 hagg.pubw_len hagg.pubw_canon hagg.pubw_eq
        (by simpa [alloc.vec.Vec.deref] using hw1_len)
        (by simpa [alloc.vec.Vec.deref] using hw1c)
        (by simpa [alloc.vec.Vec.deref] using hw1e) ha0c ha0e j hj v1 hv1c hv1_hi0
      have htc : prover.guard4.tail_column raw1 w publicWeights (alloc.vec.Vec.deref w1) a0 j = ok v2 := by
        rw [guard4_tail_column_spec platform, hj_eq, hrow_eq, bind_ok, hq0_eq, bind_ok,
            hwe0, bind_ok, hv1, bind_ok, ← hj_eq, hv2]
      have hact : aggregateRank0Action raw1 w publicWeights w1 a0 table j = ok (table.set j v2) := by
        unfold aggregateRank0Action
        dsimp only
        rw [htc, bind_ok, guard_update_ok table j v2 hj]
      have hstep : indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (aggregateRank0Action raw1 w publicWeights w1 a0) (fuel + 1) table j =
          indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (aggregateRank0Action raw1 w publicWeights w1 a0) fuel (table.set j v2)
            (Usize.wrapping_add j 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hj, hact, bind_ok]
      rw [hstep]
      have hjn : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        indexed_usize_progress platform 1024 (by decide) j hj
      have hv2_eq : ∀ k : Fin 21, absWide v2[k.val]! = PTOP.GuardModel.tailColumnFixed c jf k := by
        intro k
        unfold PTOP.GuardModel.tailColumnFixed
        dsimp only
        by_cases hk0 : k.val = 0
        · rw [if_pos hk0, hv2low k (by omega), hk0, hv10]
          dsimp only [v0]
          rw [array_set_get_eq _ 0#usize _ 0 rfl (by decide), ewe0, eq0]
        · rw [if_neg hk0]
          by_cases hk7 : k.val < 7
          · rw [dif_pos hk7, hv2low k hk7]
            have h := hv1low ⟨k.val - 1, by omega⟩
            have h1k : 1 + (k.val - 1) = k.val := by omega
            have hidx : v1[k.val]! = v1[1 + (k.val - 1)]! := congrArg (fun n => v1[n]!) h1k.symm
            have hfk : (⟨1 + (k.val - 1), by omega⟩ : Fin 7) = ⟨k.val, hk7⟩ := Fin.ext h1k
            rw [hidx, h, hfk, hrow_ord]
          · rw [dif_neg hk7]
            by_cases hk14 : k.val < 14
            · rw [if_pos hk14, hv2mid k (by omega) hk14]
            · rw [if_neg hk14, hv2hi k (by omega)]
      apply ih (table.set j v2) (Usize.wrapping_add j 1#usize) (by omega)
      · intro i hi k
        by_cases hij : i.val = j.val
        · rw [hij, aeneas_array_set_self table j v2 hj]; exact hv2c k
        · rw [aeneas_array_set_ne table j v2 i.val hij i.isLt]; exact hc i (by omega) k
      · intro i hi k
        by_cases hij : i.val = j.val
        · have hif : i = jf := Fin.ext hij
          rw [hij, aeneas_array_set_self table j v2 hj, hif]; exact hv2_eq k
        · rw [aeneas_array_set_ne table j v2 i.val hij i.isLt]; exact he i (by omega) k
  exact hind 1024
    (Aeneas.Std.Array.repeat 1024#usize
      (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO))
    0#usize rfl (fun _ h => by simp at h) (fun _ h => by simp at h)

/-! ### Vector helper lemmas for `interpolation_column`, `family_tail`, and echelon steps -/

theorem interpolation_column_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (fb : FbTable)
    (queries : Aeneas.Std.Array U32 22#usize)
    (hql : ∀ q : Fin 22, (queries[q.val]!).val < 2 ^ 18)
    (hqe : ∀ q : Fin 22, (queries[q.val]!).val = c.queries q)
    (hfbc : ∀ (i : Fin 88) (d : Fin 256), CanonM31 (fb[i.val]!)[d.val]!)
    (hfbe : ∀ (q : Fin 22) (s : Fin 4) (d : Fin 256),
      absM31 (fb[4 * q.val + s.val]!)[d.val]! =
        PTOP.ProtocolRecords.lineBasis d.val (PTOP.GuardModel.limb (c.node (4 * (c.queries q / 4) + s.val)).re 0))
    (family : Fin 2) (d : Usize) (hd : if family = 0 then d.val < 256 else d.val < 64) :
    let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
    ∃ v : InterpolationColumn,
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationColumnAction fb queries famU d) 22
        (Aeneas.Std.Array.repeat 22#usize aspis_core.field.M31.ZERO) 0#usize = ok v ∧
      (∀ q : Fin 22, CanonM31 v[q.val]!) ∧
      (∀ q : Fin 22, absM31 v[q.val]! = PTOP.GuardModel.interpolation c family d.val q) := by
  dsimp only
  let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
  have hind : ∀ (fuel : Nat) (v : InterpolationColumn) (q : Usize),
      q.val + fuel = 22 →
      (∀ k : Fin 22, k.val < q.val → CanonM31 v[k.val]!) →
      (∀ k : Fin 22, k.val < q.val → absM31 v[k.val]! = PTOP.GuardModel.interpolation c family d.val k) →
      ∃ v1 : InterpolationColumn,
        indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (interpolationColumnAction fb queries famU d) fuel v q = ok v1 ∧
        (∀ k : Fin 22, CanonM31 v1[k.val]!) ∧
        (∀ k : Fin 22, absM31 v1[k.val]! = PTOP.GuardModel.interpolation c family d.val k) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v q hfuel hc he
      have hq : q.val = 22 := by omega
      exact ⟨v, rfl, fun k => hc k (by omega), fun k => he k (by omega)⟩
    | succ fuel ih =>
      intro v q hfuel hc he
      have hq : q.val < 22 := by omega
      let qf : Fin 22 := ⟨q.val, hq⟩
      have h4q : (Usize.wrapping_mul 4#usize q).val = 4 * q.val :=
        usize_mul_val platform 4#usize q (by change 4 * q.val < 2 ^ 32; omega)
      by_cases hf : family = 0
      · have hfu : famU = 0#usize := UScalar.eq_of_val_eq (by simp [famU, hf])
        have hd256 : d.val < 256 := by simpa [hf] using hd
        let i2 : Usize := UScalar.cast .Usize queries[q.val]!
        have hi2_val : i2.val = (queries[qf.val]!).val :=
          PlatformWord.cast_u32_to_usize_val queries[q.val]!
        let i3 : Usize := Usize.ofNatCore (i2.val % 4) (by scalar_tac)
        have hi3 : i2 % 4#usize = ok i3 := usize_rem_eq i2 4#usize (by decide)
        let i4 : Usize := Usize.wrapping_add (Usize.wrapping_mul 4#usize q) i3
        have hi4_val : i4.val = 4 * q.val + c.queries qf % 4 := by
          have ha := usize_add_val platform (Usize.wrapping_mul 4#usize q) i3 (by rw [h4q]; change 4 * q.val + i2.val % 4 < 2 ^ 32; omega)
          rw [ha, h4q]; change 4 * q.val + i2.val % 4 = _; rw [hi2_val, hqe qf]
        have hi4_lt : i4.val < 88 := by omega
        have hact : interpolationColumnAction fb queries famU d v q = ok (v.set q (fb[i4.val]!)[d.val]!) := by
          unfold interpolationColumnAction
          rw [if_pos hfu]
          dsimp only
          rw [lift, bind_ok, hi3, bind_ok,
              I2.idx_ok29 fb i4 hi4_lt, bind_ok,
              I2.idx_ok29 fb[i4.val]! d hd256, bind_ok]
        have hstep : indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (interpolationColumnAction fb queries famU d) (fuel + 1) v q =
            indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
              (interpolationColumnAction fb queries famU d) fuel (v.set q (fb[i4.val]!)[d.val]!)
              (Usize.wrapping_add q 1#usize) := by
          dsimp only [indexedModel]; rw [if_pos hq, hact, bind_ok]
        rw [hstep]
        have hqn : (Usize.wrapping_add q 1#usize).val = q.val + 1 :=
          indexed_usize_progress platform 22 (by decide) q hq
        apply ih (v.set q (fb[i4.val]!)[d.val]!) (Usize.wrapping_add q 1#usize) (by omega)
        · intro k hk
          by_cases hkq : k.val = q.val
          · rw [hkq, aeneas_array_set_self v q _ hq]; exact hfbc ⟨i4.val, hi4_lt⟩ ⟨d.val, hd256⟩
          · rw [aeneas_array_set_ne v q _ k.val hkq k.isLt]; exact hc k (by omega)
        · intro k hk
          by_cases hkq : k.val = q.val
          · have hkf : k = qf := Fin.ext hkq
            rw [hkq, aeneas_array_set_self v q _ hq, hkf, hi4_val]
            have h := hfbe qf ⟨c.queries qf % 4, Nat.mod_lt _ (by decide)⟩ ⟨d.val, hd256⟩
            have hqdiv : 4 * (c.queries qf / 4) + c.queries qf % 4 = c.queries qf := by omega
            simpa [PTOP.GuardModel.interpolation, hf, hqdiv] using h
          · rw [aeneas_array_set_ne v q _ k.val hkq k.isLt]; exact he k (by omega)
      · have hfu : famU ≠ 0#usize := by
          intro heq; apply hf; exact Fin.ext (by have := congrArg UScalar.val heq; simpa [famU] using this)
        have hd64 : d.val < 64 := by simpa [hf] using hd
        have h4d : (Usize.wrapping_mul 4#usize d).val = 4 * d.val :=
          usize_mul_val platform 4#usize d (by change 4 * d.val < 2 ^ 32; omega)
        have hact : interpolationColumnAction fb queries famU d v q =
            ok (v.set q (fb[(Usize.wrapping_mul 4#usize q).val]!)[(Usize.wrapping_mul 4#usize d).val]!) := by
          unfold interpolationColumnAction
          rw [if_neg hfu]
          dsimp only
          rw [I2.idx_ok29 fb (Usize.wrapping_mul 4#usize q) (by change _ < 88; omega), bind_ok,
              I2.idx_ok29 fb[(Usize.wrapping_mul 4#usize q).val]! (Usize.wrapping_mul 4#usize d)
                (by change _ < 256; omega), bind_ok]
        have hstep : indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (interpolationColumnAction fb queries famU d) (fuel + 1) v q =
            indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
              (interpolationColumnAction fb queries famU d) fuel
              (v.set q (fb[(Usize.wrapping_mul 4#usize q).val]!)[(Usize.wrapping_mul 4#usize d).val]!)
              (Usize.wrapping_add q 1#usize) := by
          dsimp only [indexedModel]; rw [if_pos hq, hact, bind_ok]
        rw [hstep]
        have hqn : (Usize.wrapping_add q 1#usize).val = q.val + 1 :=
          indexed_usize_progress platform 22 (by decide) q hq
        apply ih _ (Usize.wrapping_add q 1#usize) (by omega)
        · intro k hk
          by_cases hkq : k.val = q.val
          · rw [hkq, aeneas_array_set_self v q _ hq, h4q, h4d]
            exact hfbc ⟨4 * q.val, by omega⟩ ⟨4 * d.val, by omega⟩
          · rw [aeneas_array_set_ne v q _ k.val hkq k.isLt]; exact hc k (by omega)
        · intro k hk
          by_cases hkq : k.val = q.val
          · have hkf : k = qf := Fin.ext hkq
            rw [hkq, aeneas_array_set_self v q _ hq, hkf, h4q, h4d]
            have h := hfbe qf ⟨0, by decide⟩ ⟨4 * d.val, by omega⟩
            simpa [PTOP.GuardModel.interpolation, hf] using h
          · rw [aeneas_array_set_ne v q _ k.val hkq k.isLt]; exact he k (by omega)
  exact hind 22 (Aeneas.Std.Array.repeat 22#usize aspis_core.field.M31.ZERO) 0#usize rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h)

theorem family_tail_abs {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (table : TailTable)
    (htabc : ∀ (j : Fin 1024) (k : Fin 21), CanonWideExact (table[j.val]!)[k.val]!)
    (htabe : ∀ (j : Fin 1024) (k : Fin 21),
      absWide (table[j.val]!)[k.val]! = PTOP.GuardModel.tailColumnFixed c j k)
    (family : Fin 2) (ch : Fin 3) (d : Usize)
    (hd : if family = 0 then d.val < 256 else d.val < 64)
    (scale : aspis_core.field.wide_exact.WideExact)
    (hscalec : CanonWideExact scale)
    (hscalee : absWide scale = (if family = 0 then c.alpha0 else c.alpha1) ^ (ch.val + 1)) :
    let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
    let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
    let at_ := if famU = 0#usize
      then Usize.wrapping_add (Usize.wrapping_mul 4#usize d) chU
      else Usize.wrapping_add (Usize.wrapping_mul 16#usize d) (Usize.wrapping_mul 4#usize chU)
    let dep := if famU = 0#usize
      then Usize.wrapping_mul 4#usize d
      else Usize.wrapping_mul 16#usize d
    ∃ t : TailVector,
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (familyTailAction table scale at_ dep) 21
        (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize = ok t ∧
      (∀ k : Fin 21, CanonWideExact t[k.val]!) ∧
      (∀ k : Fin 21, absWide t[k.val]! = PTOP.GuardModel.familyTailFixed c family ch d.val k) := by
  dsimp only
  let famU : Usize := Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)
  let chU : Usize := Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)
  let at_ := if famU = 0#usize
    then Usize.wrapping_add (Usize.wrapping_mul 4#usize d) chU
    else Usize.wrapping_add (Usize.wrapping_mul 16#usize d) (Usize.wrapping_mul 4#usize chU)
  let dep := if famU = 0#usize
    then Usize.wrapping_mul 4#usize d
    else Usize.wrapping_mul 16#usize d
  have hat_val : at_.val = if family = 0 then 4 * d.val + (ch.val + 1) else 16 * d.val + 4 * (ch.val + 1) := by
    by_cases hf : family = 0
    · have hfu : famU = 0#usize := UScalar.eq_of_val_eq (by simp [famU, hf])
      have hd256 : d.val < 256 := by simpa [hf] using hd
      simp only [at_, hfu, ite_true, hf]
      have hm := usize_mul_val platform 4#usize d (by change 4 * d.val < 2 ^ 32; omega)
      have ha := usize_add_val platform (Usize.wrapping_mul 4#usize d) chU (by rw [hm]; have := ch.isLt; change 4 * d.val + (ch.val + 1) < 2 ^ 32; omega)
      rw [ha, hm]; rfl
    · have hfu : famU ≠ 0#usize := by
        intro heq; apply hf; exact Fin.ext (by have := congrArg UScalar.val heq; simpa [famU] using this)
      have hd64 : d.val < 64 := by simpa [hf] using hd
      simp only [at_, hfu, ite_false, hf]
      have hm1 := usize_mul_val platform 16#usize d (by change 16 * d.val < 2 ^ 32; omega)
      have hm2 := usize_mul_val platform 4#usize chU (by have := ch.isLt; change 4 * (ch.val + 1) < 2 ^ 32; omega)
      have ha := usize_add_val platform (Usize.wrapping_mul 16#usize d) (Usize.wrapping_mul 4#usize chU)
        (by rw [hm1, hm2]; have := ch.isLt; change 16 * d.val + 4 * (ch.val + 1) < 2 ^ 32; omega)
      rw [ha, hm1, hm2]; rfl
  have hdep_val : dep.val = if family = 0 then 4 * d.val else 16 * d.val := by
    by_cases hf : family = 0
    · have hfu : famU = 0#usize := UScalar.eq_of_val_eq (by simp [famU, hf])
      have hd256 : d.val < 256 := by simpa [hf] using hd
      simp only [dep, hfu, ite_true, hf]
      exact usize_mul_val platform 4#usize d (by change 4 * d.val < 2 ^ 32; omega)
    · have hfu : famU ≠ 0#usize := by
        intro heq; apply hf; exact Fin.ext (by have := congrArg UScalar.val heq; simpa [famU] using this)
      have hd64 : d.val < 64 := by simpa [hf] using hd
      simp only [dep, hfu, ite_false, hf]
      exact usize_mul_val platform 16#usize d (by change 16 * d.val < 2 ^ 32; omega)
  have hat_lt : at_.val < 1024 := by
    rw [hat_val]; by_cases hf : family = 0 <;> simp only [hf, ite_true, ite_false] at hd ⊢ <;>
      (have := ch.isLt; omega)
  have hdep_lt : dep.val < 1024 := by
    rw [hdep_val]; by_cases hf : family = 0 <;> simp only [hf, ite_true, ite_false] at hd ⊢ <;> omega
  have hind : ∀ (fuel : Nat) (v : TailVector) (k : Usize),
      k.val + fuel = 21 →
      (∀ m : Fin 21, m.val < k.val → CanonWideExact v[m.val]!) →
      (∀ m : Fin 21, m.val < k.val → absWide v[m.val]! = PTOP.GuardModel.familyTailFixed c family ch d.val m) →
      ∃ t : TailVector,
        indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (familyTailAction table scale at_ dep) fuel v k = ok t ∧
        (∀ m : Fin 21, CanonWideExact t[m.val]!) ∧
        (∀ m : Fin 21, absWide t[m.val]! = PTOP.GuardModel.familyTailFixed c family ch d.val m) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v k hfuel hc he
      have hk : k.val = 21 := by omega
      exact ⟨v, rfl, fun m => hc m (by omega), fun m => he m (by omega)⟩
    | succ fuel ih =>
      intro v k hfuel hc he
      have hk : k.val < 21 := by omega
      let kf : Fin 21 := ⟨k.val, hk⟩
      obtain ⟨we2, hwe2, c2, e2⟩ := wide_mul_refines scale (table[dep.val]!)[k.val]!
        hscalec (htabc ⟨dep.val, hdep_lt⟩ kf)
      obtain ⟨we3, hwe3, c3, e3⟩ := wide_sub_refines (table[at_.val]!)[k.val]! we2
        (htabc ⟨at_.val, hat_lt⟩ kf) c2
      have hact : familyTailAction table scale at_ dep v k = ok (v.set k we3) := by
        unfold familyTailAction
        rw [I2.idx_ok29 table at_ hat_lt, bind_ok,
            I2.idx_ok29 table dep hdep_lt, bind_ok,
            hwe2, bind_ok, hwe3, bind_ok]
      have hstep : indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (familyTailAction table scale at_ dep) (fuel + 1) v k =
          indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (familyTailAction table scale at_ dep) fuel (v.set k we3) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 21 (by decide) k hk
      apply ih (v.set k we3) (Usize.wrapping_add k 1#usize) (by omega)
      · intro m hm
        by_cases hmk : m.val = k.val
        · rw [hmk, aeneas_array_set_self v k we3 hk]; exact c3
        · rw [aeneas_array_set_ne v k we3 m.val hmk m.isLt]; exact hc m (by omega)
      · intro m hm
        by_cases hmk : m.val = k.val
        · have hmf : m = kf := Fin.ext hmk
          rw [hmk, aeneas_array_set_self v k we3 hk, hmf, e3, e2, hscalee,
              htabe ⟨at_.val, hat_lt⟩ kf, htabe ⟨dep.val, hdep_lt⟩ kf]
          unfold PTOP.GuardModel.familyTailFixed
          have hat_mod : at_.val = (if family = 0 then 4 * d.val + (ch.val + 1)
              else 16 * d.val + 4 * (ch.val + 1)) % 1024 := by
            rw [Nat.mod_eq_of_lt (by rw [← hat_val]; exact hat_lt), hat_val]
          have hdep_mod : dep.val = (if family = 0 then 4 * d.val else 16 * d.val) % 1024 := by
            rw [Nat.mod_eq_of_lt (by rw [← hdep_val]; exact hdep_lt), hdep_val]
          apply congrArg₂ (· - ·)
          · congr 1; exact Fin.ext hat_mod
          · apply congrArg (_ * ·); congr 1; exact Fin.ext hdep_mod
        · rw [aeneas_array_set_ne v k we3 m.val hmk m.isLt]; exact he m (by omega)
  exact hind 21 (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h)

theorem interpolation_reduce_abs (platform : I1.PlatformWord64)
    (b v : InterpolationColumn) (x : aspis_core.field.M31)
    (hb : ∀ k : Fin 22, CanonM31 b[k.val]!)
    (hv : ∀ k : Fin 22, CanonM31 v[k.val]!)
    (hx : CanonM31 x) (start : Usize) (hstart : start.val ≤ 22) :
    ∃ v1, indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationReduceAction b x) (22 - start.val) v start = ok v1 ∧
      (∀ k : Fin 22, CanonM31 v1[k.val]!) ∧
      (∀ k : Fin 22, absM31 v1[k.val]! =
        if start.val ≤ k.val then absM31 v[k.val]! - absM31 x * absM31 b[k.val]!
        else absM31 v[k.val]!) := by
  have hind : ∀ (fuel : Nat) (w : InterpolationColumn) (k : Usize),
      k.val + fuel = 22 → start.val ≤ k.val →
      (∀ j : Fin 22, CanonM31 w[j.val]!) →
      (∀ j : Fin 22, absM31 w[j.val]! =
        if start.val ≤ j.val ∧ j.val < k.val then absM31 v[j.val]! - absM31 x * absM31 b[j.val]!
        else absM31 v[j.val]!) →
      ∃ v1, indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (interpolationReduceAction b x) fuel w k = ok v1 ∧
        (∀ j : Fin 22, CanonM31 v1[j.val]!) ∧
        (∀ j : Fin 22, absM31 v1[j.val]! =
          if start.val ≤ j.val then absM31 v[j.val]! - absM31 x * absM31 b[j.val]!
          else absM31 v[j.val]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w k hfuel _ hwc hwe
      have hk : k.val = 22 := by omega
      exact ⟨w, rfl, hwc, fun j => by simpa [hk, j.isLt] using hwe j⟩
    | succ fuel ih =>
      intro w k hfuel hsk hwc hwe
      have hk : k.val < 22 := by omega
      let kf : Fin 22 := ⟨k.val, hk⟩
      obtain ⟨prod, hprod, cprod, eprod⟩ := m31_mul_refines x b[k.val]! hx (hb kf)
      obtain ⟨val, hval, cval, eval⟩ := m31_sub_refines w[k.val]! prod (hwc kf) cprod
      have hact : interpolationReduceAction b x w k = ok (w.set k val) := by
        unfold interpolationReduceAction; rw [hprod, bind_ok, hval, bind_ok]
      have hstep : indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (interpolationReduceAction b x) (fuel + 1) w k =
          indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (interpolationReduceAction b x) fuel (w.set k val) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 22 (by decide) k hk
      apply ih (w.set k val) (Usize.wrapping_add k 1#usize) (by omega) (by omega)
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k val hk]; exact cval
        · rw [aeneas_array_set_ne w k val j.val hjk j.isLt]; exact hwc j
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k val hk, eval, eprod]
          have hwv : absM31 w[k.val]! = absM31 v[k.val]! := by simpa [kf] using hwe kf
          rw [hwv]; simp only [hsk, hkn, true_and, show k.val < k.val + 1 by omega, ite_true]
        · rw [aeneas_array_set_ne w k val j.val hjk j.isLt, hwe j]
          have hiff : (start.val ≤ j.val ∧ j.val < (Usize.wrapping_add k 1#usize).val) ↔
              (start.val ≤ j.val ∧ j.val < k.val) := by omega
          simp only [hiff]
  exact hind (22 - start.val) v start (by omega) le_rfl hv (fun j => by simp)

theorem interpolation_scale_abs (platform : I1.PlatformWord64)
    (v : InterpolationColumn) (x : aspis_core.field.M31)
    (hv : ∀ k : Fin 22, CanonM31 v[k.val]!)
    (hx : CanonM31 x) (start : Usize) (hstart : start.val ≤ 22) :
    ∃ v1, indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationScaleAction x) (22 - start.val) v start = ok v1 ∧
      (∀ k : Fin 22, CanonM31 v1[k.val]!) ∧
      (∀ k : Fin 22, absM31 v1[k.val]! =
        if start.val ≤ k.val then absM31 v[k.val]! * absM31 x else absM31 v[k.val]!) := by
  have hind : ∀ (fuel : Nat) (w : InterpolationColumn) (k : Usize),
      k.val + fuel = 22 → start.val ≤ k.val →
      (∀ j : Fin 22, CanonM31 w[j.val]!) →
      (∀ j : Fin 22, absM31 w[j.val]! =
        if start.val ≤ j.val ∧ j.val < k.val then absM31 v[j.val]! * absM31 x
        else absM31 v[j.val]!) →
      ∃ v1, indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (interpolationScaleAction x) fuel w k = ok v1 ∧
        (∀ j : Fin 22, CanonM31 v1[j.val]!) ∧
        (∀ j : Fin 22, absM31 v1[j.val]! =
          if start.val ≤ j.val then absM31 v[j.val]! * absM31 x else absM31 v[j.val]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w k hfuel _ hwc hwe
      have hk : k.val = 22 := by omega
      exact ⟨w, rfl, hwc, fun j => by simpa [hk, j.isLt] using hwe j⟩
    | succ fuel ih =>
      intro w k hfuel hsk hwc hwe
      have hk : k.val < 22 := by omega
      let kf : Fin 22 := ⟨k.val, hk⟩
      obtain ⟨val, hval, cval, eval⟩ := m31_mul_refines w[k.val]! x (hwc kf) hx
      have hact : interpolationScaleAction x w k = ok (w.set k val) := by
        unfold interpolationScaleAction; rw [hval, bind_ok]
      have hstep : indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (interpolationScaleAction x) (fuel + 1) w k =
          indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (interpolationScaleAction x) fuel (w.set k val) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 22 (by decide) k hk
      apply ih (w.set k val) (Usize.wrapping_add k 1#usize) (by omega) (by omega)
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k val hk]; exact cval
        · rw [aeneas_array_set_ne w k val j.val hjk j.isLt]; exact hwc j
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k val hk, eval]
          have hwv : absM31 w[k.val]! = absM31 v[k.val]! := by simpa [kf] using hwe kf
          rw [hwv]; simp only [hsk, hkn, true_and, show k.val < k.val + 1 by omega, ite_true]
        · rw [aeneas_array_set_ne w k val j.val hjk j.isLt, hwe j]
          have hiff : (start.val ≤ j.val ∧ j.val < (Usize.wrapping_add k 1#usize).val) ↔
              (start.val ≤ j.val ∧ j.val < k.val) := by omega
          simp only [hiff]
  exact hind (22 - start.val) v start (by omega) le_rfl hv (fun j => by simp)

theorem tail_scale_base_abs (platform : I1.PlatformWord64)
    (v : TailVector) (x : aspis_core.field.M31)
    (hv : ∀ k : Fin 21, CanonWideExact v[k.val]!)
    (hx : CanonM31 x) :
    ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleBaseAction x) 21 v 0#usize = ok v1 ∧
      (∀ k : Fin 21, CanonWideExact v1[k.val]!) ∧
      (∀ k : Fin 21, absWide v1[k.val]! =
        algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 x) * absWide v[k.val]!) := by
  have hind : ∀ (fuel : Nat) (w : TailVector) (k : Usize),
      k.val + fuel = 21 →
      (∀ j : Fin 21, CanonWideExact w[j.val]!) →
      (∀ j : Fin 21, absWide w[j.val]! =
        if j.val < k.val then
          algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 x) * absWide v[j.val]!
        else absWide v[j.val]!) →
      ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailScaleBaseAction x) fuel w k = ok v1 ∧
        (∀ j : Fin 21, CanonWideExact v1[j.val]!) ∧
        (∀ j : Fin 21, absWide v1[j.val]! =
          algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 x) * absWide v[j.val]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w k hfuel hwc hwe
      have hk : k.val = 21 := by omega
      exact ⟨w, rfl, hwc, fun j => by simpa [hk, j.isLt] using hwe j⟩
    | succ fuel ih =>
      intro w k hfuel hwc hwe
      have hk : k.val < 21 := by omega
      let kf : Fin 21 := ⟨k.val, hk⟩
      obtain ⟨we1, hwe1, cwe1, ewe1⟩ := wide_mul_m31_refines w[k.val]! x (hwc kf) hx
      have hact : tailScaleBaseAction x w k = ok (w.set k we1) := by
        unfold tailScaleBaseAction; rw [hwe1, bind_ok]
      have hstep : indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailScaleBaseAction x) (fuel + 1) w k =
          indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (tailScaleBaseAction x) fuel (w.set k we1) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 21 (by decide) k hk
      apply ih (w.set k we1) (Usize.wrapping_add k 1#usize) (by omega)
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we1 hk]; exact cwe1
        · rw [aeneas_array_set_ne w k we1 j.val hjk j.isLt]; exact hwc j
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we1 hk, ewe1]
          have hwv : absWide w[k.val]! = absWide v[k.val]! := by simpa [kf] using hwe kf
          rw [hwv]; rw [if_pos (by omega), mul_comm]
        · rw [aeneas_array_set_ne w k we1 j.val hjk j.isLt, hwe j]
          have hiff : j.val < (Usize.wrapping_add k 1#usize).val ↔ j.val < k.val := by omega
          simp only [hiff]
  exact hind 21 v 0#usize rfl hv (fun j => by simp)

theorem tail_subtract_base_abs (platform : I1.PlatformWord64)
    (b v : TailVector) (x : aspis_core.field.M31)
    (hb : ∀ k : Fin 21, CanonWideExact b[k.val]!)
    (hv : ∀ k : Fin 21, CanonWideExact v[k.val]!)
    (hx : CanonM31 x) :
    ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractBaseAction b x) 21 v 0#usize = ok v1 ∧
      (∀ k : Fin 21, CanonWideExact v1[k.val]!) ∧
      (∀ k : Fin 21, absWide v1[k.val]! =
        absWide v[k.val]! -
          algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 x) * absWide b[k.val]!) := by
  have hind : ∀ (fuel : Nat) (w : TailVector) (k : Usize),
      k.val + fuel = 21 →
      (∀ j : Fin 21, CanonWideExact w[j.val]!) →
      (∀ j : Fin 21, absWide w[j.val]! =
        if j.val < k.val then
          absWide v[j.val]! -
            algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 x) * absWide b[j.val]!
        else absWide v[j.val]!) →
      ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailSubtractBaseAction b x) fuel w k = ok v1 ∧
        (∀ j : Fin 21, CanonWideExact v1[j.val]!) ∧
        (∀ j : Fin 21, absWide v1[j.val]! =
          absWide v[j.val]! -
            algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 x) * absWide b[j.val]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w k hfuel hwc hwe
      have hk : k.val = 21 := by omega
      exact ⟨w, rfl, hwc, fun j => by simpa [hk, j.isLt] using hwe j⟩
    | succ fuel ih =>
      intro w k hfuel hwc hwe
      have hk : k.val < 21 := by omega
      let kf : Fin 21 := ⟨k.val, hk⟩
      obtain ⟨we2, hwe2, cwe2, ewe2⟩ := wide_mul_m31_refines b[k.val]! x (hb kf) hx
      obtain ⟨we3, hwe3, cwe3, ewe3⟩ := wide_sub_refines w[k.val]! we2 (hwc kf) cwe2
      have hact : tailSubtractBaseAction b x w k = ok (w.set k we3) := by
        unfold tailSubtractBaseAction; rw [hwe2, bind_ok, hwe3, bind_ok]
      have hstep : indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailSubtractBaseAction b x) (fuel + 1) w k =
          indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (tailSubtractBaseAction b x) fuel (w.set k we3) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 21 (by decide) k hk
      apply ih (w.set k we3) (Usize.wrapping_add k 1#usize) (by omega)
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we3 hk]; exact cwe3
        · rw [aeneas_array_set_ne w k we3 j.val hjk j.isLt]; exact hwc j
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we3 hk, ewe3, ewe2]
          have hwv : absWide w[k.val]! = absWide v[k.val]! := by simpa [kf] using hwe kf
          rw [hwv]; rw [if_pos (by omega)]
        · rw [aeneas_array_set_ne w k we3 j.val hjk j.isLt, hwe j]
          have hiff : j.val < (Usize.wrapping_add k 1#usize).val ↔ j.val < k.val := by omega
          simp only [hiff]
  exact hind 21 v 0#usize rfl hv (fun j => by simp)

theorem tail_scale_abs (platform : I1.PlatformWord64)
    (v : TailVector) (x : aspis_core.field.wide_exact.WideExact)
    (hv : ∀ k : Fin 21, CanonWideExact v[k.val]!)
    (hx : CanonWideExact x) (start : Usize) (hstart : start.val ≤ 21) :
    ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleAction x) (21 - start.val) v start = ok v1 ∧
      (∀ k : Fin 21, CanonWideExact v1[k.val]!) ∧
      (∀ k : Fin 21, absWide v1[k.val]! =
        if start.val ≤ k.val then absWide v[k.val]! * absWide x else absWide v[k.val]!) := by
  have hind : ∀ (fuel : Nat) (w : TailVector) (k : Usize),
      k.val + fuel = 21 → start.val ≤ k.val →
      (∀ j : Fin 21, CanonWideExact w[j.val]!) →
      (∀ j : Fin 21, absWide w[j.val]! =
        if start.val ≤ j.val ∧ j.val < k.val then absWide v[j.val]! * absWide x
        else absWide v[j.val]!) →
      ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailScaleAction x) fuel w k = ok v1 ∧
        (∀ j : Fin 21, CanonWideExact v1[j.val]!) ∧
        (∀ j : Fin 21, absWide v1[j.val]! =
          if start.val ≤ j.val then absWide v[j.val]! * absWide x else absWide v[j.val]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w k hfuel _ hwc hwe
      have hk : k.val = 21 := by omega
      exact ⟨w, rfl, hwc, fun j => by simpa [hk, j.isLt] using hwe j⟩
    | succ fuel ih =>
      intro w k hfuel hsk hwc hwe
      have hk : k.val < 21 := by omega
      let kf : Fin 21 := ⟨k.val, hk⟩
      obtain ⟨we1, hwe1, cwe1, ewe1⟩ := wide_mul_refines w[k.val]! x (hwc kf) hx
      have hact : tailScaleAction x w k = ok (w.set k we1) := by
        unfold tailScaleAction; rw [hwe1, bind_ok]
      have hstep : indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailScaleAction x) (fuel + 1) w k =
          indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (tailScaleAction x) fuel (w.set k we1) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 21 (by decide) k hk
      apply ih (w.set k we1) (Usize.wrapping_add k 1#usize) (by omega) (by omega)
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we1 hk]; exact cwe1
        · rw [aeneas_array_set_ne w k we1 j.val hjk j.isLt]; exact hwc j
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we1 hk, ewe1]
          have hwv : absWide w[k.val]! = absWide v[k.val]! := by simpa [kf] using hwe kf
          rw [hwv]; simp only [hsk, hkn, true_and, show k.val < k.val + 1 by omega, ite_true]
        · rw [aeneas_array_set_ne w k we1 j.val hjk j.isLt, hwe j]
          have hiff : (start.val ≤ j.val ∧ j.val < (Usize.wrapping_add k 1#usize).val) ↔
              (start.val ≤ j.val ∧ j.val < k.val) := by omega
          simp only [hiff]
  exact hind (21 - start.val) v start (by omega) le_rfl hv (fun j => by simp)

theorem tail_subtract_abs (platform : I1.PlatformWord64)
    (b v : TailVector) (x : aspis_core.field.wide_exact.WideExact)
    (hb : ∀ k : Fin 21, CanonWideExact b[k.val]!)
    (hv : ∀ k : Fin 21, CanonWideExact v[k.val]!)
    (hx : CanonWideExact x) (start : Usize) (hstart : start.val ≤ 21) :
    ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractAction b x) (21 - start.val) v start = ok v1 ∧
      (∀ k : Fin 21, CanonWideExact v1[k.val]!) ∧
      (∀ k : Fin 21, absWide v1[k.val]! =
        if start.val ≤ k.val then absWide v[k.val]! - absWide x * absWide b[k.val]!
        else absWide v[k.val]!) := by
  have hind : ∀ (fuel : Nat) (w : TailVector) (k : Usize),
      k.val + fuel = 21 → start.val ≤ k.val →
      (∀ j : Fin 21, CanonWideExact w[j.val]!) →
      (∀ j : Fin 21, absWide w[j.val]! =
        if start.val ≤ j.val ∧ j.val < k.val then absWide v[j.val]! - absWide x * absWide b[j.val]!
        else absWide v[j.val]!) →
      ∃ v1, indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailSubtractAction b x) fuel w k = ok v1 ∧
        (∀ j : Fin 21, CanonWideExact v1[j.val]!) ∧
        (∀ j : Fin 21, absWide v1[j.val]! =
          if start.val ≤ j.val then absWide v[j.val]! - absWide x * absWide b[j.val]!
          else absWide v[j.val]!) := by
    intro fuel
    induction fuel with
    | zero =>
      intro w k hfuel _ hwc hwe
      have hk : k.val = 21 := by omega
      exact ⟨w, rfl, hwc, fun j => by simpa [hk, j.isLt] using hwe j⟩
    | succ fuel ih =>
      intro w k hfuel hsk hwc hwe
      have hk : k.val < 21 := by omega
      let kf : Fin 21 := ⟨k.val, hk⟩
      obtain ⟨we2, hwe2, cwe2, ewe2⟩ := wide_mul_refines x b[k.val]! hx (hb kf)
      obtain ⟨we3, hwe3, cwe3, ewe3⟩ := wide_sub_refines w[k.val]! we2 (hwc kf) cwe2
      have hact : tailSubtractAction b x w k = ok (w.set k we3) := by
        unfold tailSubtractAction; rw [hwe2, bind_ok, hwe3, bind_ok]
      have hstep : indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailSubtractAction b x) (fuel + 1) w k =
          indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
            (tailSubtractAction b x) fuel (w.set k we3) (Usize.wrapping_add k 1#usize) := by
        dsimp only [indexedModel]; rw [if_pos hk, hact, bind_ok]
      rw [hstep]
      have hkn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        indexed_usize_progress platform 21 (by decide) k hk
      apply ih (w.set k we3) (Usize.wrapping_add k 1#usize) (by omega) (by omega)
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we3 hk]; exact cwe3
        · rw [aeneas_array_set_ne w k we3 j.val hjk j.isLt]; exact hwc j
      · intro j
        by_cases hjk : j.val = k.val
        · rw [hjk, aeneas_array_set_self w k we3 hk, ewe3, ewe2]
          have hwv : absWide w[k.val]! = absWide v[k.val]! := by simpa [kf] using hwe kf
          rw [hwv]; simp only [hsk, hkn, true_and, show k.val < k.val + 1 by omega, ite_true]
        · rw [aeneas_array_set_ne w k we3 j.val hjk j.isLt, hwe j]
          have hiff : (start.val ≤ j.val ∧ j.val < (Usize.wrapping_add k 1#usize).val) ↔
              (start.val ≤ j.val ∧ j.val < k.val) := by omega
          simp only [hiff]
  exact hind (21 - start.val) v start (by omega) le_rfl hv (fun j => by simp)

#print axioms weights_powers_4_abs
#print axioms prover_fold_abs
#print axioms fold_bases_model_abs
#print axioms aggregate_rank0_abs

end PTOP.R2L.C
end
