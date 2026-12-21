import CheckedGeometry
import FinalMessage
import LineEndpoint

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

theorem quarter_canon : CanonM31 weights.QUARTER := by
  unfold CanonM31 weights.QUARTER; decide

theorem four_ne_f : (4 : F) ≠ 0 := by
  have q := congrArg (algebraMap M F) quarter_base
  simp only [map_mul, map_ofNat, map_one] at q
  intro h; rw [h, mul_zero] at q; exact zero_ne_one q

theorem quarter_f : algebraMap M F (absM31 weights.QUARTER) = (4 : F)⁻¹ := by
  have q := congrArg (algebraMap M F) quarter_base
  simp only [map_mul, map_ofNat, map_one] at q
  exact eq_inv_of_mul_eq_one_left q

theorem four_ne_g : (4 : G) ≠ 0 := by
  have q := congrArg (algebraMap F G) (congrArg (algebraMap M F) quarter_base)
  simp only [map_mul, map_ofNat, map_one] at q
  intro h; rw [h, mul_zero] at q; exact zero_ne_one q

theorem quarter_g_inv : algebraMap F G (algebraMap M F (absM31 weights.QUARTER)) = (4 : G)⁻¹ := by
  rw [quarter_f, map_inv₀, map_ofNat]

theorem range_next_lt (a b : Usize) (h : a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (some a, { start := inc a, «end» := b }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.clone.CloneUsize, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, core.iter.range.UScalarStep.forward_checked, h]
  have small : b.val ≤ UScalar.max .Usize := by scalar_tac
  rw [dite_eq_left (by omega), bind_ok]
  dsimp only
  congr 3
  apply UScalar.eq_of_val_eq
  rw [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
    Nat.mod_eq_of_lt (by have := UScalar.hSize b; simp only [UScalar.ofNatCore_val_eq]; omega)]
  rfl

theorem range_next_ge (a b : Usize) (h : b.val ≤ a.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (none, { start := a, «end» := b }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, Nat.not_lt.mpr h]

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (hx : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]

theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨a.val[i.val], ?_, List.getElem?_eq_getElem hlt⟩
  simp [Array.index_usize, List.getElem?_eq_getElem hlt]

theorem array_index_of_getElem? {α : Type} {N : Usize} (a : Array α N) (i : Usize) {x : α}
    (hx : a.val[i.val]? = some x) :
    Array.index_usize a i = Result.ok x := by
  simp [Array.index_usize, hx]

theorem array_update_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (hi : i.val < N.val) :
    ∃ a', Array.update a i x = Result.ok a' ∧
      a'.val[i.val]? = some x ∧
      ∀ j, j ≠ i.val → a'.val[j]? = a.val[j]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Array.from (a.val.set i.val x) (by simp [a.property]), ?_, ?_, ?_⟩
  · simp [Array.update, List.getElem?_eq_getElem hlt]
  · simp [List.getElem?_set_self hlt]
  · intro j hj
    simp [List.getElem?_set_ne (Ne.symm hj)]

theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize)
    (hi : i.val < N.val) :
    ∃ x back, Array.index_mut_usize a i = Result.ok (x, back) ∧
      a.val[i.val]? = some x ∧
      ∀ y, (back y).val[i.val]? = some y ∧
        ∀ j, j ≠ i.val → (back y).val[j]? = a.val[j]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨a.val[i.val], a.set i, ?_, List.getElem?_eq_getElem hlt, ?_⟩
  · simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlt]
  · intro y
    refine ⟨by simp [List.getElem?_set_self hlt],
      fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩

theorem powers_f_loop_refines {N : Usize} (x : Quintic) (hx : CanonF x) :
    ∀ k (out : Array Quintic N) (cur : Quintic) (i : Usize),
      i.val + k = N.val → 0 < k →
      CanonF cur → absF cur = (absF x) ^ i.val →
      (∀ j < i.val, ∃ q, out.val[j]? = some q ∧ CanonF q ∧ absF q = (absF x) ^ j) →
      ∃ out', f5w24_weights.powers_f_loop x out cur i = Result.ok out' ∧
        ∀ j < N.val, ∃ q, out'.val[j]? = some q ∧ CanonF q ∧ absF q = (absF x) ^ j := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro out cur i hik _ hcur hval hpre
    have hiN : i.val < N.val := by omega
    have hlt : i < N := hiN
    obtain ⟨_, back, him, _, hback⟩ := array_index_mut_ok out i hiN
    let i1 := Usize.wrapping_add i 1#usize
    have hi1 : i1.val = i.val + 1 := by
      have hNsize := UScalar.hSize N
      simp only [i1, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hpre' : ∀ j < i.val + 1, ∃ q, (back cur).val[j]? = some q ∧ CanonF q ∧
        absF q = (absF x) ^ j := by
      intro j hj
      by_cases hji : j = i.val
      · subst hji; exact ⟨cur, (hback cur).1, hcur, hval⟩
      · obtain ⟨q, hq, cq, vq⟩ := hpre j (by omega)
        exact ⟨q, by rw [(hback cur).2 j hji, hq], cq, vq⟩
    by_cases hk0 : k = 0
    · have heq : i1 = N := UScalar.eq_of_val_eq (by omega)
      refine ⟨back cur, ?_, ?_⟩
      · have hbody : f5w24_weights.powers_f_loop.body x out cur i =
            Result.ok (ControlFlow.done (back cur)) := by
          simp only [f5w24_weights.powers_f_loop.body, hlt, ↓reduceIte, him, bind_ok, bind_lift]
          have heq' : Usize.wrapping_add i 1#usize = N := heq
          simp only [heq', ↓reduceIte]
          rfl
        unfold f5w24_weights.powers_f_loop
        rw [loop]
        simp only [hbody, bind_ok]
      · intro j hj; exact hpre' j (by omega)
    · have hne : i1 ≠ N := fun h => hk0 (by have := congrArg UScalar.val h; omega)
      by_cases hi11 : i1 = 1#usize
      · have hi0 : i.val = 0 := by have := congrArg UScalar.val hi11; simp [hi1] at this; omega
        obtain ⟨out', hout', hspec⟩ := ih (back cur) x i1 (by omega) (by omega) hx
          (by rw [hi1, hi0, pow_one]) (by rw [hi1]; exact hpre')
        refine ⟨out', ?_, hspec⟩
        have hbody : f5w24_weights.powers_f_loop.body x out cur i =
            Result.ok (ControlFlow.cont (back cur, x, i1)) := by
          simp only [f5w24_weights.powers_f_loop.body, hlt, ↓reduceIte, him, bind_ok, bind_lift]
          have hne' : Usize.wrapping_add i 1#usize ≠ N := hne
          have hi11' : Usize.wrapping_add i 1#usize = 1#usize := hi11
          have h1N : (1#usize : Usize) ≠ N := by rw [← hi11']; exact hne'
          simp only [hi11', h1N, ↓reduceIte, i1]
          rfl
        unfold f5w24_weights.powers_f_loop
        rw [loop]
        simp only [hbody, bind_ok]
        exact hout'
      · obtain ⟨x1, hx1, cx1, vx1⟩ := f_mul cur x hcur hx
        obtain ⟨out', hout', hspec⟩ := ih (back cur) x1 i1 (by omega) (by omega) cx1
          (by rw [vx1, hval, hi1, pow_succ]) (by rw [hi1]; exact hpre')
        refine ⟨out', ?_, hspec⟩
        have hbody : f5w24_weights.powers_f_loop.body x out cur i =
            Result.ok (ControlFlow.cont (back cur, x1, i1)) := by
          simp only [f5w24_weights.powers_f_loop.body, hlt, ↓reduceIte, him, bind_ok, bind_lift]
          have hne' : Usize.wrapping_add i 1#usize ≠ N := hne
          have hi11' : Usize.wrapping_add i 1#usize ≠ 1#usize := hi11
          simp only [hne', ↓reduceIte, hi11', hx1, bind_ok, i1]
          rfl
        unfold f5w24_weights.powers_f_loop
        rw [loop]
        simp only [hbody, bind_ok]
        exact hout'

theorem powers_f_refines {N : Usize} (h0 : 0 < N.val) (x : Quintic) (hx : CanonF x) :
    ∃ out, f5w24_weights.powers_f N x = Result.ok out ∧
      ∀ j < N.val, ∃ q, out.val[j]? = some q ∧ CanonF q ∧ absF q = (absF x) ^ j := by
  obtain ⟨out, hout, hspec⟩ := powers_f_loop_refines x hx N.val
    (Array.repeat N Quintic.ZERO) Quintic.ONE 0#usize (by simp) h0
    canon_one_f (by simp [abs_one_f]) (by intro j hj; simp at hj)
  exact ⟨out, hout, hspec⟩

def CircleProjOK (lines : Fin 21 → Line₁) (w : Array Quintic 21#usize)
    (circle : Array (Array Quintic 21#usize) 4#usize) (n : ℕ) : Prop :=
  ∀ i : Fin 21, i.val < n →
    ∃ wi c0 c1 c2 c3 row0 row1 row2 row3,
      w.val[i.val]? = some wi ∧
      circle.val[0]? = some row0 ∧ row0.val[i.val]? = some c0 ∧
      circle.val[1]? = some row1 ∧ row1.val[i.val]? = some c1 ∧
      circle.val[2]? = some row2 ∧ row2.val[i.val]? = some c2 ∧
      circle.val[3]? = some row3 ∧ row3.val[i.val]? = some c3 ∧
      CanonF c0 ∧ CanonF c1 ∧ CanonF c2 ∧ CanonF c3 ∧
      absF c0 = absF wi * (4 : F)⁻¹ ∧
      absF c1 = absF wi * (4 : F)⁻¹ * algebraMap M F (divisor (lines i) 1)⁻¹ ∧
      absF c2 = absF wi * (4 : F)⁻¹ * algebraMap M F (divisor (lines i) 0)⁻¹ ∧
      absF c3 = absF wi * (4 : F)⁻¹ * algebraMap M F ((divisor (lines i) 0)⁻¹ * (divisor (lines i) 1)⁻¹)

def LineProjOK (lines : Fin 21 → Line₁) (w : Array Quintic 21#usize)
    (line : alloc.vec.Vec (Array Quintic 2#usize)) (n : ℕ) : Prop :=
  line.val.length = n ∧
  ∀ i : Fin 21, i.val < n →
    ∃ wi row l0 l1,
      w.val[i.val]? = some wi ∧
      line.val[i.val]? = some row ∧
      row.val[0]? = some l0 ∧ row.val[1]? = some l1 ∧
      CanonF l0 ∧ CanonF l1 ∧
      absF l0 = absF wi * (4 : F)⁻¹ ∧
      absF l1 = absF wi * (4 : F)⁻¹ * algebraMap M F (divisor (lines i) 4)⁻¹

theorem projected_f5_loop_refines (x : Bytes) (lines : Fin 21 → Line₁)
    (w : Array Quintic 21#usize) (hw : ∀ i < 21, ∃ wi, w.val[i]? = some wi ∧ CanonF wi)
    (geo : QueryGeometryF5) (hgeo : GeoValues x lines geo) :
    ∀ k (start : Usize) (circle : Array (Array Quintic 21#usize) 4#usize)
      (line : alloc.vec.Vec (Array Quintic 2#usize)),
      start.val + k = 21 →
      CircleProjOK lines w circle start.val →
      LineProjOK lines w line start.val →
      ∃ circle' line',
        projected_f5_loop { start := start, «end» := QUERIES } w geo circle line =
          Result.ok (circle', line') ∧
        CircleProjOK lines w circle' 21 ∧
        LineProjOK lines w line' 21 := by
  have hQval : QUERIES.val = 21 := by unfold QUERIES; decide
  intro k
  induction k with
  | zero =>
    intro start circle line hsk hc hl
    have hnext := range_next_ge start QUERIES (by omega)
    have hbody : projected_f5_loop.body w geo { start := start, «end» := QUERIES } circle line =
        Result.ok (ControlFlow.done (circle, line)) := by
      unfold projected_f5_loop.body
      rw [hnext, bind_ok]
      rfl
    unfold projected_f5_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact ⟨circle, line, rfl, by simpa [show start.val = 21 by omega] using hc,
      by simpa [show start.val = 21 by omega] using hl⟩
  | succ k ih =>
    intro start circle line hsk hc hl
    have hlt : start.val < 21 := by omega
    have hnext := range_next_lt start QUERIES (by omega)
    have hinc : (inc start).val = start.val + 1 := by
      have hQsize := UScalar.hSize QUERIES
      rw [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    let idx : Fin 21 := ⟨start.val, hlt⟩
    obtain ⟨invRow, lz0, hinvRow, _, hrowGeo⟩ := hgeo.2.2 idx
    have hvec_inv := vec_index_ok geo.inverses start hinvRow
    obtain ⟨_, _, ix, hix, cix, vix⟩ := hrowGeo.1 0
    obtain ⟨_, _, iy, hiy, ciy, viy⟩ := hrowGeo.1 1
    obtain ⟨_, _, lz, hlz, clz, vlz⟩ := hrowGeo.1 4
    have hix_ok := array_index_of_getElem? invRow 0#usize hix
    have hiy_ok := array_index_of_getElem? invRow 1#usize hiy
    have hlz_ok := array_index_of_getElem? invRow 4#usize hlz
    obtain ⟨wi, hwi, cwi⟩ := hw start.val hlt
    have hw_ok := array_index_of_getElem? w start hwi
    obtain ⟨rq, erq, crq, vrq⟩ := scale wi weights.QUARTER cwi quarter_canon
    obtain ⟨ixiy, eixiy, cixiy, vixiy⟩ := m31_mul_refines ix iy cix ciy
    obtain ⟨r0, back0, him0, hr0, hb0⟩ := array_index_mut_ok circle 0#usize (by decide)
    obtain ⟨a2, ea2, ha2, ha2ne⟩ := array_update_ok r0 start rq hlt
    obtain ⟨q1, eq1, cq1, vq1⟩ := scale rq iy crq ciy
    let circle1 := back0 a2
    obtain ⟨r1, back1, him1, hr1, hb1⟩ := array_index_mut_ok circle1 1#usize (by decide)
    obtain ⟨a4, ea4, ha4, ha4ne⟩ := array_update_ok r1 start q1 hlt
    obtain ⟨q2, eq2, cq2, vq2⟩ := scale rq ix crq cix
    let circle2 := back1 a4
    obtain ⟨r2, back2, him2, hr2, hb2⟩ := array_index_mut_ok circle2 2#usize (by decide)
    obtain ⟨a6, ea6, ha6, ha6ne⟩ := array_update_ok r2 start q2 hlt
    obtain ⟨q3, eq3, cq3, vq3⟩ := scale rq ixiy crq cixiy
    let circle3 := back2 a6
    obtain ⟨r3, back3, him3, hr3, hb3⟩ := array_index_mut_ok circle3 3#usize (by decide)
    obtain ⟨a8, ea8, ha8, ha8ne⟩ := array_update_ok r3 start q3 hlt
    obtain ⟨q4, eq4, cq4, vq4⟩ := scale rq lz crq clz
    have hline_len : line.val.length < U32.max := by
      rw [hl.1]; scalar_tac
    obtain ⟨line1, eline1, hline1_val⟩ := vec_push_ok line (Array.make 2#usize [rq, q4]) hline_len
    let circle4 := back3 a8
    have hc4_0 : circle4.val[0]? = some a2 := by
      have h3 := (hb3 a8).2 0 (by decide)
      have h2 := (hb2 a6).2 0 (by decide)
      have h1 := (hb1 a4).2 0 (by decide)
      have h0 := (hb0 a2).1
      simpa only [circle4, circle3, circle2, circle1] using h3.trans (h2.trans (h1.trans h0))
    have hc4_1 : circle4.val[1]? = some a4 := by
      have h3 := (hb3 a8).2 1 (by decide)
      have h2 := (hb2 a6).2 1 (by decide)
      have h1 := (hb1 a4).1
      simpa only [circle4, circle3, circle2] using h3.trans (h2.trans h1)
    have hc4_2 : circle4.val[2]? = some a6 := by
      have h3 := (hb3 a8).2 2 (by decide)
      have h2 := (hb2 a6).1
      simpa only [circle4, circle3] using h3.trans h2
    have hc4_3 : circle4.val[3]? = some a8 := (hb3 a8).1
    have hr1_old : circle.val[1]? = some r1 := by
      have h := (hb0 a2).2 1 (by decide)
      exact h.symm.trans hr1
    have hr2_old : circle.val[2]? = some r2 := by
      have h1 := (hb1 a4).2 2 (by decide)
      have h0 := (hb0 a2).2 2 (by decide)
      exact h0.symm.trans (h1.symm.trans hr2)
    have hr3_old : circle.val[3]? = some r3 := by
      have h2 := (hb2 a6).2 3 (by decide)
      have h1 := (hb1 a4).2 3 (by decide)
      have h0 := (hb0 a2).2 3 (by decide)
      exact h0.symm.trans (h1.symm.trans (h2.symm.trans hr3))
    have hc' : CircleProjOK lines w circle4 (inc start).val := by
      intro i hi
      by_cases his : i.val = start.val
      · have hidx : i = idx := Fin.ext his
        subst hidx
        refine ⟨wi, rq, q1, q2, q3, a2, a4, a6, a8,
          hwi, hc4_0, ha2, hc4_1, ha4, hc4_2, ha6, hc4_3, ha8,
          crq, cq1, cq2, cq3, ?_, ?_, ?_, ?_⟩
        · rw [vrq, quarter_f]
        · rw [vq1, vrq, quarter_f, viy]
        · rw [vq2, vrq, quarter_f, vix]
        · rw [vq3, vrq, quarter_f, vixiy, vix, viy]
      · obtain ⟨wi', c0, c1, c2, c3, o0, o1, o2, o3, hwi', ho0, hc0, ho1, hc1, ho2, hc2, ho3, hc3,
          cc0, cc1, cc2, cc3, e0, e1, e2, e3⟩ := hc i (by omega)
        have h0eq : o0 = r0 := Option.some.inj (ho0.symm.trans hr0)
        have h1eq : o1 = r1 := Option.some.inj (ho1.symm.trans hr1_old)
        have h2eq : o2 = r2 := Option.some.inj (ho2.symm.trans hr2_old)
        have h3eq : o3 = r3 := Option.some.inj (ho3.symm.trans hr3_old)
        subst h0eq h1eq h2eq h3eq
        exact ⟨wi', c0, c1, c2, c3, a2, a4, a6, a8,
          hwi', hc4_0, by rw [ha2ne i.val his, hc0],
          hc4_1, by rw [ha4ne i.val his, hc1],
          hc4_2, by rw [ha6ne i.val his, hc2],
          hc4_3, by rw [ha8ne i.val his, hc3],
          cc0, cc1, cc2, cc3, e0, e1, e2, e3⟩
    have hl' : LineProjOK lines w line1 (inc start).val := by
      refine ⟨by rw [hline1_val, List.length_append, hl.1, hinc]; rfl, ?_⟩
      intro i hi
      by_cases his : i.val = start.val
      · have hidx : i = idx := Fin.ext his
        subst hidx
        refine ⟨wi, Array.make 2#usize [rq, q4], rq, q4, hwi, ?_, rfl, rfl, crq, cq4, ?_, ?_⟩
        · rw [hline1_val, List.getElem?_append_right (by rw [hl.1]), hl.1, Nat.sub_self]; rfl
        · rw [vrq, quarter_f]
        · rw [vq4, vrq, quarter_f, vlz]
      · have hi_lt : i.val < start.val := by omega
        obtain ⟨wi', row, l0, l1, hwi', hrow, hl0, hl1, cl0, cl1, el0, el1⟩ := hl.2 i hi_lt
        refine ⟨wi', row, l0, l1, hwi', ?_, hl0, hl1, cl0, cl1, el0, el1⟩
        rw [hline1_val, List.getElem?_append_left (by rw [hl.1]; exact hi_lt), hrow]
    obtain ⟨circle', line', hrec, hcFin, hlFin⟩ := ih (inc start) circle4 line1 (by omega) hc' hl'
    refine ⟨circle', line', ?_, hcFin, hlFin⟩
    have hbody : projected_f5_loop.body w geo { start := start, «end» := QUERIES } circle line =
        Result.ok (ControlFlow.cont ({ start := inc start, «end» := QUERIES }, circle4, line1)) := by
      simp only [projected_f5_loop.body, hnext, Aeneas.Std.uncurry, bind_ok, hvec_inv,
        hix_ok, hiy_ok, hlz_ok, hw_ok, erq, eixiy, him0, ea2, eq1, him1, ea4, eq2,
        him2, ea6, eq3, him3, ea8, eq4, eline1, circle1, circle2, circle3, circle4]
    unfold projected_f5_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

theorem projected_f5_refines (x : Bytes) (lines : Fin 21 → Line₁)
    (w : Array Quintic 21#usize) (hw : ∀ i < 21, ∃ wi, w.val[i]? = some wi ∧ CanonF wi)
    (geo : QueryGeometryF5) (hgeo : GeoValues x lines geo) :
    ∃ proj, projected_f5 w geo = Result.ok (.Ok proj) ∧
      CircleProjOK lines w proj.circle 21 ∧
      LineProjOK lines w proj.line 21 := by
  have hc0 : CircleProjOK lines w (Array.repeat 4#usize (Array.repeat 21#usize Quintic.ZERO)) 0 := by
    intro i hi; omega
  have hl0 : LineProjOK lines w (alloc.vec.Vec.with_capacity (Array Quintic 2#usize) QUERIES) 0 :=
    ⟨rfl, fun i hi => by omega⟩
  obtain ⟨circle', line', hloop, hc, hl⟩ :=
    projected_f5_loop_refines x lines w hw geo hgeo 21 0#usize _ _ (by decide) hc0 hl0
  exact ⟨{ circle := circle', line := line' },
    by simp only [projected_f5, hloop, bind_ok]; rfl, hc, hl⟩

theorem source_rho_powers {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    {success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome}
    {leaves : Leaves Bytes}
    (hEmb : D.e = algebraMap F G)
    (src : Source H pub o b s ks r)
    (coins : SourceCoins D H b s ks r log success leaves) :
    let a := Online.attempt basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
    ∀ j < 21, ∃ wj, r.w.val[j]? = some wj ∧ CanonF wj ∧
      absF wj = (absF r.p.rho) ^ j ∧
      algebraMap F G (absF wj) = (rho D m a.w) ^ j := by
  intro a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ew, _⟩ := src.rel
  obtain ⟨out, eout, hspec⟩ := powers_f_refines (N := 21#usize) (by decide)
    r.p.rho src.coins.2.1
  rw [ew, Result.ok.injEq] at eout
  subst out
  intro j hj
  obtain ⟨wj, hwj, cwj, vwj⟩ := hspec j hj
  refine ⟨wj, hwj, cwj, vwj, ?_⟩
  rw [vwj, map_pow, rho, hEmb, coins.residual]

#print axioms quarter_f
#print axioms powers_f_refines
#print axioms projected_f5_refines
#print axioms source_rho_powers
end
end V2.Refine.OnlineProof
