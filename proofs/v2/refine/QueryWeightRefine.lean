import LineSumsRefine
import PoseidonArithmetic

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

/-! ### 1. Library boundary for `core.array.Array.map` on the U32→U64 widening closures -/

/-- Library-semantics boundary for the three `U32 → U64` widening `Array.map` calls inside
`query_weight_mle_pairs_f5`. Discharged unconditionally under the standard `FunsExternal.lean`
library instantiation (`StdSemantics.lean:three_maps`). -/
def ArrayMapWiden : Prop :=
  (∀ x : Array U32 5#usize, ∃ y, core.array.Array.map
      query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64 x () =
      Result.ok y ∧ y.val = x.val.map (UScalar.cast .U64)) ∧
  (∀ x : Array U32 5#usize, ∃ y, core.array.Array.map
      query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64 x () =
      Result.ok y ∧ y.val = x.val.map (UScalar.cast .U64)) ∧
  (∀ x : Array U32 5#usize, ∃ y, core.array.Array.map
      query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64 x () =
      Result.ok y ∧ y.val = x.val.map (UScalar.cast .U64))

/-! ### 2. Iterated circle doubling `x ↦ 2*x^2 - 1` -/

def iterDouble : ℕ → M → M
  | 0, x => x
  | k + 1, x => 2 * (iterDouble k x) ^ 2 - 1

/-! ### 3. `pairs` construction via `core.array.from_fn` -/

abbrev PairRow := Array U64 5#usize
abbrev PairTriple := Array PairRow 3#usize

def PairTripleOK (r : DrawArray) (q : ℕ) (p : PairTriple) : Prop :=
  ∃ p0 p1 p01 r0 r1,
    p.val[0]? = some p0 ∧ p.val[1]? = some p1 ∧ p.val[2]? = some p01 ∧
    r.val[2 * q]? = some r0 ∧ r.val[2 * q + 1]? = some r1 ∧
    (∀ l < 5, ∃ u0 u1 u01,
      p0.val[l]? = some u0 ∧ p1.val[l]? = some u1 ∧ p01.val[l]? = some u01 ∧
      u0.val < V2.Sound.p ∧ u1.val < V2.Sound.p ∧ u01.val < V2.Sound.p) ∧
    eval5 ((p0.val[0]?.getD 0#u64).val : M) ((p0.val[1]?.getD 0#u64).val : M)
          ((p0.val[2]?.getD 0#u64).val : M) ((p0.val[3]?.getD 0#u64).val : M)
          ((p0.val[4]?.getD 0#u64).val : M) = absF r0 ∧
    eval5 ((p1.val[0]?.getD 0#u64).val : M) ((p1.val[1]?.getD 0#u64).val : M)
          ((p1.val[2]?.getD 0#u64).val : M) ((p1.val[3]?.getD 0#u64).val : M)
          ((p1.val[4]?.getD 0#u64).val : M) = absF r1 ∧
    eval5 ((p01.val[0]?.getD 0#u64).val : M) ((p01.val[1]?.getD 0#u64).val : M)
          ((p01.val[2]?.getD 0#u64).val : M) ((p01.val[3]?.getD 0#u64).val : M)
          ((p01.val[4]?.getD 0#u64).val : M) = absF r0 * absF r1

theorem widen_eval5 (x : Quintic) (y : PairRow) (hy : y.val = x.val.map (UScalar.cast .U64))
    (cx : CanonF x) :
    (∀ l < 5, ∃ u, y.val[l]? = some u ∧ u.val < V2.Sound.p) ∧
    eval5 ((y.val[0]?.getD 0#u64).val : M) ((y.val[1]?.getD 0#u64).val : M)
          ((y.val[2]?.getD 0#u64).val : M) ((y.val[3]?.getD 0#u64).val : M)
          ((y.val[4]?.getD 0#u64).val : M) = absF x := by
  have hget : ∀ l < 5, ∃ w, x.val[l]? = some w ∧ y.val[l]? = some (UScalar.cast .U64 w) ∧
      (UScalar.cast .U64 w).val = w.val := by
    intro l hl
    have hxlen : l < x.val.length := by rw [x.property]; exact hl
    refine ⟨x.val[l], List.getElem?_eq_getElem hxlen, ?_, U32.cast_U64_val_eq _⟩
    rw [hy, List.getElem?_map, List.getElem?_eq_getElem hxlen]; rfl
  have c_at : ∀ l < 5, CanonM31 (limb x l) := fun l hl => by
    match l with
    | 0 => exact cx.1 | 1 => exact cx.2.1 | 2 => exact cx.2.2.1
    | 3 => exact cx.2.2.2.1 | 4 => exact cx.2.2.2.2
  constructor
  · intro l hl
    obtain ⟨w, hxw, hyw, hval⟩ := hget l hl
    refine ⟨UScalar.cast .U64 w, hyw, ?_⟩
    rw [hval]
    have hlw : limb x l = w := by simp [limb, hxw]
    exact hlw ▸ c_at l hl
  · obtain ⟨w0, hx0, hy0, hv0⟩ := hget 0 (by decide)
    obtain ⟨w1, hx1, hy1, hv1⟩ := hget 1 (by decide)
    obtain ⟨w2, hx2, hy2, hv2⟩ := hget 2 (by decide)
    obtain ⟨w3, hx3, hy3, hv3⟩ := hget 3 (by decide)
    obtain ⟨w4, hx4, hy4, hv4⟩ := hget 4 (by decide)
    simp only [hy0, hy1, hy2, hy3, hy4, Option.getD_some, hv0, hv1, hv2, hv3, hv4]
    simp only [absF, absM31, limb, hx0, hx1, hx2, hx3, hx4, Option.getD_some]

theorem pair_closure_refines (hMap : ArrayMapWiden) (r : DrawArray)
    (digits : Array (Array Quintic 4#usize) 3#usize)
    (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q)
    (hdig : ∀ j < 3, ∃ d, digits.val[j]? = some d ∧
      ∀ c < 4, ∃ q, d.val[c]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c)
    (q : Usize) (hq : q.val < 3) :
    let c : query_weight_mle_pairs_f5.closure := (r, digits)
    ∃ p : Array (Array U64 5#usize) 3#usize,
      query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut
        c q = Result.ok (p, c) ∧
      PairTripleOK r q.val p := by
  intro c
  have hsz : 6 < UScalar.size .Usize := UScalar.hSize 6#usize
  let i0 := Usize.wrapping_mul 2#usize q
  have hi0 : i0.val = 2 * q.val := by
    rw [show i0 = _ from rfl, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by omega)]
  let i1 := Usize.wrapping_add i0 1#usize
  have hi1 : i1.val = 2 * q.val + 1 := by
    rw [show i1 = _ from rfl, Usize.wrapping_add_val_eq, hi0, UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r0, hr0, cr0⟩ := cr (2 * q.val) (by omega)
  obtain ⟨r1, hr1, cr1⟩ := cr (2 * q.val + 1) (by omega)
  obtain ⟨d, hd, hdc⟩ := hdig q.val hq
  obtain ⟨ab, hab, cab, vab⟩ := hdc 3 (by decide)
  have hr0_idx : Array.index_usize r i0 = Result.ok r0 :=
    array_index_of_getElem? r i0 (by rw [hi0]; exact hr0)
  have hr1_idx : Array.index_usize r i1 = Result.ok r1 :=
    array_index_of_getElem? r i1 (by rw [hi1]; exact hr1)
  have hd_idx : Array.index_usize digits q = Result.ok d := array_index_of_getElem? digits q hd
  have hab_idx : Array.index_usize d 3#usize = Result.ok ab := array_index_of_getElem? d 3#usize hab
  obtain ⟨p0, ep0, hp0⟩ := hMap.1 r0
  obtain ⟨p1, ep1, hp1⟩ := hMap.2.1 r1
  obtain ⟨p01, ep01, hp01⟩ := hMap.2.2 ab
  obtain ⟨h0b, h0e⟩ := widen_eval5 r0 p0 hp0 cr0
  obtain ⟨h1b, h1e⟩ := widen_eval5 r1 p1 hp1 cr1
  obtain ⟨h01b, h01e⟩ := widen_eval5 ab p01 hp01 cab
  have hvab : absF ab = absF r0 * absF r1 := by
    rw [vab, digitWeight]
    simp only [show (3 : ℕ).testBit 0 = true by decide, show (3 : ℕ).testBit 1 = true by decide,
      ↓reduceIte, hr0, hr1, Option.map_some, Option.getD_some]
  refine ⟨Array.make 3#usize [p0, p1, p01], ?_, ?_⟩
  · unfold query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut
    change (do
      let i ← lift (Usize.wrapping_mul 2#usize q)
      let a2 ← Array.index_usize r i
      let i1 ← lift (Usize.wrapping_mul 2#usize q)
      let i2 ← lift (Usize.wrapping_add i1 1#usize)
      let b ← Array.index_usize r i2
      let a3 ← Array.index_usize digits q
      let ab ← Array.index_usize a3 3#usize
      let a4 ← core.array.Array.map query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64 a2 ()
      let a5 ← core.array.Array.map query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64 b ()
      let a6 ← core.array.Array.map query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64 ab ()
      Result.ok (Array.make 3#usize [a4, a5, a6], c)) = Result.ok (Array.make 3#usize [p0, p1, p01], c)
    simp only [bind_lift, i0, i1, hr0_idx, hr1_idx, hd_idx, hab_idx, ep0, ep1, ep01, bind_ok]
  · refine ⟨p0, p1, p01, r0, r1, rfl, rfl, rfl, hr0, hr1, ?_, h0e, h1e, h01e.trans hvab⟩
    intro l hl
    obtain ⟨u0, hu0, b0⟩ := h0b l hl
    obtain ⟨u1, hu1, b1⟩ := h1b l hl
    obtain ⟨u01, hu01, b01⟩ := h01b l hl
    exact ⟨u0, u1, u01, hu0, hu1, hu01, b0, b1, b01⟩

theorem pairs_from_fn_refines (hMap : ArrayMapWiden) (r : DrawArray)
    (digits : Array (Array Quintic 4#usize) 3#usize)
    (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q)
    (hdig : ∀ j < 3, ∃ d, digits.val[j]? = some d ∧
      ∀ c < 4, ∃ q, d.val[c]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c) :
    ∃ pairs : Array PairTriple 3#usize,
      core.array.from_fn 3#usize
        query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453
        (r, digits) = Result.ok pairs ∧
      ∀ q < 3, ∃ p, pairs.val[q]? = some p ∧ PairTripleOK r q p := by
  let c : query_weight_mle_pairs_f5.closure := (r, digits)
  let post : ℕ → Array (Array U64 5#usize) 3#usize × query_weight_mle_pairs_f5.closure → Prop :=
    fun q res => res.2 = c ∧ PairTripleOK r q res.1
  have hspec := core.array.from_fn.spec_stateless 3#usize
    query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453
    c (post := post)
    (by
      intro q hq
      obtain ⟨p, ep, hp⟩ := pair_closure_refines hMap r digits cr hdig q hq
      change Aeneas.Std.WP.spec
        (query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut
          c q) (post q.val)
      rw [ep, Aeneas.Std.WP.spec_ok]
      exact ⟨rfl, hp⟩)
    (fun _ _ hp => hp.1)
  rcases outcome (core.array.from_fn 3#usize
    query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 (r, digits))
    with hdiv | ⟨e, hfail⟩ | ⟨pairs, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨pairs, hok, fun q hq => ?_⟩
    have hlt : q < pairs.val.length := by rw [pairs.property]; exact hq
    exact ⟨pairs.val[q], List.getElem?_eq_getElem hlt, (hspec q hlt).2⟩

/-! ### 4. Inner 3-step loop `query_weight_mle_pairs_f5_loop0_loop0` -/

theorem pair_limb_const (u0 u1 u01 x0 x1 x01 : U64)
    (bu0 : u0.val < V2.Sound.p) (bu1 : u1.val < V2.Sound.p) (bu01 : u01.val < V2.Sound.p)
    (bx0 : x0.val < V2.Sound.p) (bx1 : x1.val < V2.Sound.p) (bx01 : x01.val < V2.Sound.p) :
    let e := U64.wrapping_add
      (U64.wrapping_add (U64.wrapping_add 1#u64 (U64.wrapping_mul u0 x0)) (U64.wrapping_mul u1 x1))
      (U64.wrapping_mul u01 x01)
    ∃ z, red_u64 e = Result.ok z ∧ CanonM31 z ∧
      absM31 z = 1 + (u0.val : M) * (x0.val : M) + (u1.val : M) * (x1.val : M) +
        (u01.val : M) * (x01.val : M) := by
  have h64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
  have hmul : ∀ a b : U64, a.val < V2.Sound.p → b.val < V2.Sound.p →
      a.val * b.val < 2147483647 * 2147483647 := fun a b ha hb => by
    have ha' : a.val < 2147483647 := ha
    have hb' : b.val < 2147483647 := hb
    calc a.val * b.val ≤ 2147483647 * b.val := Nat.mul_le_mul_right _ (by omega)
      _ < 2147483647 * 2147483647 := Nat.mul_lt_mul_of_pos_left hb' (by decide)
  have hp0 := hmul u0 x0 bu0 bx0
  have hp1 := hmul u1 x1 bu1 bx1
  have hp01 := hmul u01 x01 bu01 bx01
  have hm0 : (U64.wrapping_mul u0 x0).val = u0.val * x0.val := by
    rw [U64.wrapping_mul_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have hm1 : (U64.wrapping_mul u1 x1).val = u1.val * x1.val := by
    rw [U64.wrapping_mul_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have hm01 : (U64.wrapping_mul u01 x01).val = u01.val * x01.val := by
    rw [U64.wrapping_mul_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have ha1 : (U64.wrapping_add 1#u64 (U64.wrapping_mul u0 x0)).val = 1 + u0.val * x0.val := by
    rw [U64.wrapping_add_val_eq, hm0, UScalar.ofNatCore_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have ha2 : (U64.wrapping_add (U64.wrapping_add 1#u64 (U64.wrapping_mul u0 x0))
      (U64.wrapping_mul u1 x1)).val = 1 + u0.val * x0.val + u1.val * x1.val := by
    rw [U64.wrapping_add_val_eq, ha1, hm1, h64]; exact Nat.mod_eq_of_lt (by omega)
  have ha3 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add 1#u64 (U64.wrapping_mul u0 x0))
      (U64.wrapping_mul u1 x1)) (U64.wrapping_mul u01 x01)).val =
      1 + u0.val * x0.val + u1.val * x1.val + u01.val * x01.val := by
    rw [U64.wrapping_add_val_eq, ha2, hm01, h64]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨z, ez, cz, vz⟩ := reduce_twice _
  refine ⟨z, ez, cz, ?_⟩
  rw [vz, ha3]; push_cast; ring

theorem pair_limb_higher (u0 u1 u01 x0 x1 x01 : U64)
    (bu0 : u0.val < V2.Sound.p) (bu1 : u1.val < V2.Sound.p) (bu01 : u01.val < V2.Sound.p)
    (bx0 : x0.val < V2.Sound.p) (bx1 : x1.val < V2.Sound.p) (bx01 : x01.val < V2.Sound.p) :
    let e := U64.wrapping_add
      (U64.wrapping_add (U64.wrapping_mul u0 x0) (U64.wrapping_mul u1 x1))
      (U64.wrapping_mul u01 x01)
    ∃ z, red_u64 e = Result.ok z ∧ CanonM31 z ∧
      absM31 z = (u0.val : M) * (x0.val : M) + (u1.val : M) * (x1.val : M) +
        (u01.val : M) * (x01.val : M) := by
  have h64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
  have hmul : ∀ a b : U64, a.val < V2.Sound.p → b.val < V2.Sound.p →
      a.val * b.val < 2147483647 * 2147483647 := fun a b ha hb => by
    have ha' : a.val < 2147483647 := ha
    have hb' : b.val < 2147483647 := hb
    calc a.val * b.val ≤ 2147483647 * b.val := Nat.mul_le_mul_right _ (by omega)
      _ < 2147483647 * 2147483647 := Nat.mul_lt_mul_of_pos_left hb' (by decide)
  have hp0 := hmul u0 x0 bu0 bx0
  have hp1 := hmul u1 x1 bu1 bx1
  have hp01 := hmul u01 x01 bu01 bx01
  have hm0 : (U64.wrapping_mul u0 x0).val = u0.val * x0.val := by
    rw [U64.wrapping_mul_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have hm1 : (U64.wrapping_mul u1 x1).val = u1.val * x1.val := by
    rw [U64.wrapping_mul_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have hm01 : (U64.wrapping_mul u01 x01).val = u01.val * x01.val := by
    rw [U64.wrapping_mul_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  have ha1 : (U64.wrapping_add (U64.wrapping_mul u0 x0) (U64.wrapping_mul u1 x1)).val =
      u0.val * x0.val + u1.val * x1.val := by
    rw [U64.wrapping_add_val_eq, hm0, hm1, h64]; exact Nat.mod_eq_of_lt (by omega)
  have ha2 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul u0 x0) (U64.wrapping_mul u1 x1))
      (U64.wrapping_mul u01 x01)).val =
      u0.val * x0.val + u1.val * x1.val + u01.val * x01.val := by
    rw [U64.wrapping_add_val_eq, ha1, hm01, h64]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨z, ez, cz, vz⟩ := reduce_twice _
  refine ⟨z, ez, cz, ?_⟩
  rw [vz, ha2]; push_cast; ring

theorem query_weight_inner_step (r : DrawArray) (pairs : Array PairTriple 3#usize)
    (hpairs : ∀ q < 3, ∃ p, pairs.val[q]? = some p ∧ PairTripleOK r q p)
    (q : Usize) (hq : q.val < 3) (node : M31) (cnode : CanonM31 node)
    (prod : Quintic) (cprod : CanonF prod) :
    ∃ node2 prod1 r0 r1,
      query_weight_mle_pairs_f5_loop0_loop0.body pairs { start := q, «end» := 3#usize } node prod =
        Result.ok (ControlFlow.cont ({ start := inc q, «end» := 3#usize }, node2, prod1)) ∧
      r.val[2 * q.val]? = some r0 ∧ r.val[2 * q.val + 1]? = some r1 ∧
      CanonM31 node2 ∧
      (q.val < 2 → absM31 node2 = iterDouble 2 (absM31 node)) ∧
      CanonF prod1 ∧
      absF prod1 =
        (if q.val = 0 then 1 else absF prod) *
        ((1 + absF r0 * (algebraMap M F (absM31 node) - 1)) *
         (1 + absF r1 * (algebraMap M F (iterDouble 1 (absM31 node)) - 1))) := by
  have hnext := range_next_lt q 3#usize hq
  have cone : CanonM31 M31.ONE := by unfold CanonM31 M31.ONE; decide
  have vone : absM31 M31.ONE = 1 := by simp [absM31, M31.ONE]
  obtain ⟨a0, ea0, ca0, va0⟩ := m31_sub_refines node M31.ONE cnode cone
  obtain ⟨m0, m1, node1, em0, em1, enode1, cnode1, vnode1⟩ := folded_node node cnode
  obtain ⟨a1, ea1, ca1, va1⟩ := m31_sub_refines node1 M31.ONE cnode1 cone
  -- Conditional second doubling
  have hnode2 : ∃ node2,
      (if q < 2#usize then do
          let m2 ← M31.mul node1 node1
          let m3 ← M31.double m2
          M31.sub m3 M31.ONE
        else Result.ok node1) = Result.ok node2 ∧
      CanonM31 node2 ∧ (q.val < 2 → absM31 node2 = iterDouble 2 (absM31 node)) := by
    by_cases hq2 : q < 2#usize
    · obtain ⟨m2, m3, n2, em2, em3, en2, cn2, vn2⟩ := folded_node node1 cnode1
      refine ⟨n2, by simp only [hq2, ↓reduceIte, em2, em3, en2, bind_ok], cn2, fun _ => ?_⟩
      rw [vn2, vnode1]; rfl
    · refine ⟨node1, by simp only [hq2, ↓reduceIte], cnode1, fun h => ?_⟩
      exfalso; exact hq2 (by simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq]; exact h)
  obtain ⟨node2, enode2, cnode2, vnode2⟩ := hnode2
  obtain ⟨a01, ea01, ca01, va01⟩ := m31_mul_refines a0 a1 ca0 ca1
  -- Widen a0, a1, a01 to U64
  have hx0_eq : core.convert.num.FromU64U32.from a0 = UScalar.cast .U64 a0 := rfl
  have hx1_eq : core.convert.num.FromU64U32.from a1 = UScalar.cast .U64 a1 := rfl
  have hx01_eq : core.convert.num.FromU64U32.from a01 = UScalar.cast .U64 a01 := rfl
  let x0 := UScalar.cast .U64 a0
  let x1 := UScalar.cast .U64 a1
  let x01 := UScalar.cast .U64 a01
  have bx0 : x0.val < V2.Sound.p := by rw [show x0 = _ from rfl, U32.cast_U64_val_eq]; exact ca0
  have bx1 : x1.val < V2.Sound.p := by rw [show x1 = _ from rfl, U32.cast_U64_val_eq]; exact ca1
  have bx01 : x01.val < V2.Sound.p := by rw [show x01 = _ from rfl, U32.cast_U64_val_eq]; exact ca01
  -- Extract pairs[q]
  obtain ⟨p, hp, p0, p1, p01, r0, r1, hp0, hp1, hp01, hr0, hr1, hbounds, he0, he1, he01⟩ := hpairs q.val hq
  have hp_idx := array_index_of_getElem? pairs q hp
  have hp0_idx := array_index_of_getElem? p 0#usize hp0
  have hp1_idx := array_index_of_getElem? p 1#usize hp1
  have hp01_idx := array_index_of_getElem? p 2#usize hp01
  obtain ⟨u00, u10, u010, hu00, hu10, hu010, bu00, bu10, bu010⟩ := hbounds 0 (by decide)
  obtain ⟨u01, u11, u011, hu01, hu11, hu011, bu01, bu11, bu011⟩ := hbounds 1 (by decide)
  obtain ⟨u02, u12, u012, hu02, hu12, hu012, bu02, bu12, bu012⟩ := hbounds 2 (by decide)
  obtain ⟨u03, u13, u013, hu03, hu13, hu013, bu03, bu13, bu013⟩ := hbounds 3 (by decide)
  obtain ⟨u04, u14, u014, hu04, hu14, hu014, bu04, bu14, bu014⟩ := hbounds 4 (by decide)
  obtain ⟨z0, ez0, cz0, vz0⟩ := pair_limb_const u00 u10 u010 x0 x1 x01 bu00 bu10 bu010 bx0 bx1 bx01
  obtain ⟨z1, ez1, cz1, vz1⟩ := pair_limb_higher u01 u11 u011 x0 x1 x01 bu01 bu11 bu011 bx0 bx1 bx01
  obtain ⟨z2, ez2, cz2, vz2⟩ := pair_limb_higher u02 u12 u012 x0 x1 x01 bu02 bu12 bu012 bx0 bx1 bx01
  obtain ⟨z3, ez3, cz3, vz3⟩ := pair_limb_higher u03 u13 u013 x0 x1 x01 bu03 bu13 bu013 bx0 bx1 bx01
  obtain ⟨z4, ez4, cz4, vz4⟩ := pair_limb_higher u04 u14 u014 x0 x1 x01 bu04 bu14 bu014 bx0 bx1 bx01
  let factor : Quintic := Array.make 5#usize [z0, z1, z2, z3, z4]
  have cfactor : CanonF factor := ⟨cz0, cz1, cz2, cz3, cz4⟩
  have vfactor : absF factor =
      (1 + absF r0 * (algebraMap M F (absM31 node) - 1)) *
      (1 + absF r1 * (algebraMap M F (iterDouble 1 (absM31 node)) - 1)) := by
    have hfa : absF factor = eval5 (absM31 z0) (absM31 z1) (absM31 z2) (absM31 z3) (absM31 z4) := rfl
    rw [hfa, vz0, vz1, vz2, vz3, vz4]
    have hx0M : (x0.val : M) = absM31 node - 1 := by
      rw [show x0 = _ from rfl, U32.cast_U64_val_eq]; exact va0.trans (by rw [vone])
    have hx1M : (x1.val : M) = iterDouble 1 (absM31 node) - 1 := by
      rw [show x1 = _ from rfl, U32.cast_U64_val_eq]
      exact va1.trans (by rw [vnode1, vone]; rfl)
    have hx01M : (x01.val : M) = (absM31 node - 1) * (iterDouble 1 (absM31 node) - 1) := by
      rw [show x01 = _ from rfl, U32.cast_U64_val_eq]
      exact va01.trans (by rw [va0, va1, vnode1, vone]; rfl)
    have he0' : eval5 (u00.val : M) (u01.val : M) (u02.val : M) (u03.val : M) (u04.val : M) = absF r0 := by
      simpa only [hu00, hu01, hu02, hu03, hu04, Option.getD_some] using he0
    have he1' : eval5 (u10.val : M) (u11.val : M) (u12.val : M) (u13.val : M) (u14.val : M) = absF r1 := by
      simpa only [hu10, hu11, hu12, hu13, hu14, Option.getD_some] using he1
    have he01' : eval5 (u010.val : M) (u011.val : M) (u012.val : M) (u013.val : M) (u014.val : M) =
        absF r0 * absF r1 := by
      simpa only [hu010, hu011, hu012, hu013, hu014, Option.getD_some] using he01
    have hsplit : eval5
        (1 + (u00.val : M) * (x0.val : M) + (u10.val : M) * (x1.val : M) + (u010.val : M) * (x01.val : M))
        ((u01.val : M) * (x0.val : M) + (u11.val : M) * (x1.val : M) + (u011.val : M) * (x01.val : M))
        ((u02.val : M) * (x0.val : M) + (u12.val : M) * (x1.val : M) + (u012.val : M) * (x01.val : M))
        ((u03.val : M) * (x0.val : M) + (u13.val : M) * (x1.val : M) + (u013.val : M) * (x01.val : M))
        ((u04.val : M) * (x0.val : M) + (u14.val : M) * (x1.val : M) + (u014.val : M) * (x01.val : M)) =
      1 + eval5 (u00.val : M) (u01.val : M) (u02.val : M) (u03.val : M) (u04.val : M) * algebraMap M F (x0.val : M) +
        eval5 (u10.val : M) (u11.val : M) (u12.val : M) (u13.val : M) (u14.val : M) * algebraMap M F (x1.val : M) +
        eval5 (u010.val : M) (u011.val : M) (u012.val : M) (u013.val : M) (u014.val : M) * algebraMap M F (x01.val : M) := by
      simp only [eval5, map_add, map_mul, map_one]; ring
    rw [hsplit, he0', he1', he01', hx0M, hx1M, hx01M, map_mul, map_sub, map_sub, map_one]
    ring
  by_cases hq0 : q = 0#usize
  · have hq0v : q.val = 0 := by rw [hq0]; rfl
    refine ⟨node2, factor, r0, r1, ?_, hr0, hr1, cnode2, vnode2, cfactor, ?_⟩
    · rw [query_weight_mle_pairs_f5_loop0_loop0.body, hnext]
      simp only [ea0, em0, em1, enode1, ea1,
        enode2, ea01, hx0_eq, hx1_eq, hx01_eq, hp_idx, hp0_idx, hp1_idx, hp01_idx,
        array_index_of_getElem? p0 0#usize hu00, array_index_of_getElem? p1 0#usize hu10,
        array_index_of_getElem? p01 0#usize hu010, ez0,
        array_index_of_getElem? p0 1#usize hu01, array_index_of_getElem? p1 1#usize hu11,
        array_index_of_getElem? p01 1#usize hu011, ez1,
        array_index_of_getElem? p0 2#usize hu02, array_index_of_getElem? p1 2#usize hu12,
        array_index_of_getElem? p01 2#usize hu012, ez2,
        array_index_of_getElem? p0 3#usize hu03, array_index_of_getElem? p1 3#usize hu13,
        array_index_of_getElem? p01 3#usize hu013, ez3,
        array_index_of_getElem? p0 4#usize hu04, array_index_of_getElem? p1 4#usize hu14,
        array_index_of_getElem? p01 4#usize hu014, ez4,
        Aeneas.Std.uncurry, bind_ok, bind_lift, factor, x0, x1, x01]
      simp only [hq0, ↓reduceIte]
    · simp only [hq0v, ↓reduceIte, one_mul, vfactor]
  · have hq0v : q.val ≠ 0 := fun h => hq0 (UScalar.eq_of_val_eq h)
    obtain ⟨prod1, eprod1, cprod1, vprod1⟩ := f_mul prod factor cprod cfactor
    refine ⟨node2, prod1, r0, r1, ?_, hr0, hr1, cnode2, vnode2, cprod1, ?_⟩
    · rw [query_weight_mle_pairs_f5_loop0_loop0.body, hnext]
      simp only [ea0, em0, em1, enode1, ea1,
        enode2, ea01, hx0_eq, hx1_eq, hx01_eq, hp_idx, hp0_idx, hp1_idx, hp01_idx,
        array_index_of_getElem? p0 0#usize hu00, array_index_of_getElem? p1 0#usize hu10,
        array_index_of_getElem? p01 0#usize hu010, ez0,
        array_index_of_getElem? p0 1#usize hu01, array_index_of_getElem? p1 1#usize hu11,
        array_index_of_getElem? p01 1#usize hu011, ez1,
        array_index_of_getElem? p0 2#usize hu02, array_index_of_getElem? p1 2#usize hu12,
        array_index_of_getElem? p01 2#usize hu012, ez2,
        array_index_of_getElem? p0 3#usize hu03, array_index_of_getElem? p1 3#usize hu13,
        array_index_of_getElem? p01 3#usize hu013, ez3,
        array_index_of_getElem? p0 4#usize hu04, array_index_of_getElem? p1 4#usize hu14,
        array_index_of_getElem? p01 4#usize hu014, ez4,
        Aeneas.Std.uncurry, bind_ok, bind_lift, x0, x1, x01]
      simp only [hq0, ↓reduceIte, ← show factor = Array.make 5#usize [z0, z1, z2, z3, z4] from rfl, eprod1, bind_ok]
    · simp only [hq0v, ↓reduceIte, vprod1, vfactor]

theorem query_weight_inner_refines (r : DrawArray) (pairs : Array PairTriple 3#usize)
    (hpairs : ∀ q < 3, ∃ p, pairs.val[q]? = some p ∧ PairTripleOK r q p)
    (z node0 : M31) (cnode0 : CanonM31 node0) (vnode0 : absM31 node0 = iterDouble 1 (absM31 z)) :
    ∃ prod, query_weight_mle_pairs_f5_loop0_loop0 { start := 0#usize, «end» := 3#usize }
        pairs node0 Quintic.ONE = Result.ok prod ∧
      CanonF prod ∧
      absF prod = ∏ k : Fin 6,
        (1 + atCoin r k * (algebraMap M F (iterDouble (k.val + 1) (absM31 z)) - 1)) := by
  have c1 : CanonF Quintic.ONE := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (change (limb Quintic.ONE _).val < 2147483647; simp [Quintic.ONE, limb, Array.make])
  have hsz3 : 3 < UScalar.size .Usize := by
    have := UScalar.hSize 3#usize; simpa only [UScalar.ofNatCore_val_eq] using this
  have hinc0 : inc 0#usize = 1#usize := UScalar.eq_of_val_eq (by
    simp only [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega))
  have hinc1 : inc 1#usize = 2#usize := UScalar.eq_of_val_eq (by
    simp only [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega))
  have hinc2 : inc 2#usize = 3#usize := UScalar.eq_of_val_eq (by
    simp only [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega))
  obtain ⟨n1, p1, r0, r1, hb0, hr0, hr1, cn1, vn1, cp1, vp1⟩ :=
    query_weight_inner_step r pairs hpairs 0#usize (by decide) node0 cnode0 Quintic.ONE c1
  obtain ⟨n2, p2, r2, r3, hb1, hr2, hr3, cn2, vn2, cp2, vp2⟩ :=
    query_weight_inner_step r pairs hpairs 1#usize (by decide) n1 cn1 p1 cp1
  obtain ⟨n3, p3, r4, r5, hb2, hr4, hr5, _, _, cp3, vp3⟩ :=
    query_weight_inner_step r pairs hpairs 2#usize (by decide) n2 cn2 p2 cp2
  have hdone : query_weight_mle_pairs_f5_loop0_loop0.body pairs { start := 3#usize, «end» := 3#usize } n3 p3 =
      Result.ok (ControlFlow.done p3) := by
    simp only [query_weight_mle_pairs_f5_loop0_loop0.body, range_next_ge 3#usize 3#usize le_rfl,
      Aeneas.Std.uncurry, bind_ok]
  have hrun : query_weight_mle_pairs_f5_loop0_loop0 { start := 0#usize, «end» := 3#usize }
      pairs node0 Quintic.ONE = Result.ok p3 := by
    unfold query_weight_mle_pairs_f5_loop0_loop0
    rw [loop]; simp only [hb0, hinc0, bind_ok]
    rw [loop]; simp only [hb1, hinc1, bind_ok]
    rw [loop]; simp only [hb2, hinc2, bind_ok]
    rw [loop]; simp only [hdone, bind_ok]
  have hat : ∀ (k : Fin 6) (rk : Quintic), r.val[k.val]? = some rk → atCoin r k = absF rk := by
    intro k rk hrk
    unfold atCoin
    have hlt : k.val < r.val.length := by rw [r.property]; exact k.isLt
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hrk
    rw [hrk]
  have hn1_eq : absM31 n1 = iterDouble 3 (absM31 z) := by
    rw [vn1 (by decide), vnode0]; simp only [iterDouble]
  have hn2_eq : absM31 n2 = iterDouble 5 (absM31 z) := by
    rw [vn2 (by decide), hn1_eq]; simp only [iterDouble]
  have hiter2 : iterDouble 1 (absM31 node0) = iterDouble 2 (absM31 z) := by
    rw [vnode0]; simp only [iterDouble]
  have hiter4 : iterDouble 1 (absM31 n1) = iterDouble 4 (absM31 z) := by
    rw [hn1_eq]; simp only [iterDouble]
  have hiter6 : iterDouble 1 (absM31 n2) = iterDouble 6 (absM31 z) := by
    rw [hn2_eq]; simp only [iterDouble]
  refine ⟨p3, hrun, cp3, ?_⟩
  simp only [UScalar.ofNatCore_val_eq, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hr0 hr1 hr2 hr3 hr4 hr5 vp1 vp2 vp3
  rw [vp3, vp2, vp1]
  simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, one_mul]
  rw [hiter2, hiter4, hiter6, vnode0, hn1_eq, hn2_eq]
  rw [Fin.prod_univ_six]
  rw [hat 0 r0 hr0, hat 1 r1 hr1, hat 2 r2 hr2, hat 3 r3 hr3, hat 4 r4 hr4, hat 5 r5 hr5]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl, show (5 : Fin 6).val = 5 by rfl,
    show 0 + 1 = 1 by decide, show 1 + 1 = 2 by decide, show 2 + 1 = 3 by decide,
    show 3 + 1 = 4 by decide, show 4 + 1 = 5 by decide, show 5 + 1 = 6 by decide, mul_assoc]

/-! ### 5. Outer 21-step `DenseDot` loop and `query_weight_mle_pairs_f5` -/

theorem query_weight_mle_pairs_refines (hMap : ArrayMapWiden)
    (geo : QueryGeometryF5) (r : DrawArray)
    (digits : Array (Array Quintic 4#usize) 3#usize)
    (powers : Array Quintic 21#usize)
    (xfull : Bytes) (lines : Fin 21 → Line₁)
    (hgeo : GeoValues xfull lines geo)
    (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q)
    (hdig : ∀ j < 3, ∃ d, digits.val[j]? = some d ∧
      ∀ c < 4, ∃ q, d.val[c]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c)
    (hpow : ∀ i < 21, ∃ wi, powers.val[i]? = some wi ∧ CanonF wi) :
    ∃ q, query_weight_mle_pairs_f5 geo r digits powers = Result.ok q ∧ CanonF q ∧
      absF q = ∑ i : Fin 21,
        (∏ k : Fin 6, (1 + atCoin r k * (algebraMap M F (iterDouble (k.val + 1) (divisor (lines i) 4)) - 1))) *
        absF (powers.val[i.val]?.getD Quintic.ZERO) := by
  obtain ⟨pairs, epairs, hpairs⟩ := pairs_from_fn_refines hMap r digits cr hdig
  obtain ⟨d0, ed0, hd0⟩ := dense_init
  let termVal (n : ℕ) : F :=
    if h : n < 21 then
      let i : Fin 21 := ⟨n, h⟩
      (∏ k : Fin 6, (1 + atCoin r k * (algebraMap M F (iterDouble (k.val + 1) (divisor (lines i) 4)) - 1))) *
      absF (powers.val[i.val]?.getD Quintic.ZERO)
    else 0
  obtain ⟨d1, hloop, hd1⟩ := line_sums_dot_loop_aux termVal
    (query_weight_mle_pairs_f5_loop0.body geo powers pairs)
    (fun iter d h => by simp only [query_weight_mle_pairs_f5_loop0.body, h, Aeneas.Std.uncurry, bind_ok])
    (fun iter i iter1 d v hi hd hnext => by
      let idx : Fin 21 := ⟨i.val, hi⟩
      obtain ⟨_, lz, _, hlz, _, clz, vlz⟩ := hgeo.2.2 idx
      have hvec_lz := vec_index_ok geo.line_z i hlz
      obtain ⟨m0, m1, node0, em0, em1, enode0, cnode0, vnode0⟩ := folded_node lz clz
      obtain ⟨prod, eprod, cprod, vprod⟩ :=
        query_weight_inner_refines r pairs hpairs lz node0 cnode0 vnode0
      obtain ⟨wi, hwi, cwi⟩ := hpow i.val hi
      have hroom : (i.val + 1) * cap < 18446744073709551616 := by unfold cap; omega
      obtain ⟨d', ed', hd'⟩ := dense_step hd hroom cprod cwi
      refine ⟨d', ?_, ?_⟩
      · simp only [query_weight_mle_pairs_f5_loop0.body, hnext, hvec_lz, em0, em1, enode0, eprod,
          array_index_of_getElem? powers i hwi, ed', Aeneas.Std.uncurry, bind_ok]
      · convert hd' using 1
        simp only [termVal, hi, ↓reduceDIte, hwi, Option.getD_some, vprod, vlz, idx])
    21 0#usize d0 0 (by decide) hd0
  obtain ⟨q, eq, cq, vq⟩ := dense_done hd1
  refine ⟨q, ?_, cq, ?_⟩
  · simp only [query_weight_mle_pairs_f5, epairs, ed0, query_weight_mle_pairs_f5_loop0,
      hloop, eq, bind_ok]
  · rw [vq, zero_add]
    simp only [UScalar.ofNatCore_val_eq]
    rw [← Fin.sum_univ_eq_sum_range (fun t => termVal (0 + t)) 21]
    apply Finset.sum_congr rfl; intro i _
    simp only [Nat.zero_add, termVal, i.isLt, ↓reduceDIte]

/-! ### 6. Linearity of `Cube.evaluate` and multilinear evaluation of bit-product basis -/

theorem cube_lower_add {n : ℕ} (u v : Cube.Vector G (n + 1)) (r : G) :
    Cube.lower (u + v) r = Cube.lower u r + Cube.lower v r := by
  funext j
  have h0 : (u + v) (finProdFinEquiv (j, (0 : Fin 2))) =
      u (finProdFinEquiv (j, (0 : Fin 2))) + v (finProdFinEquiv (j, (0 : Fin 2))) := rfl
  have h1 : (u + v) (finProdFinEquiv (j, (1 : Fin 2))) =
      u (finProdFinEquiv (j, (1 : Fin 2))) + v (finProdFinEquiv (j, (1 : Fin 2))) := rfl
  simp only [Cube.lower, Cube.sectionAt, Pi.add_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, h0, h1]
  ring

theorem cube_lower_smul {n : ℕ} (c : G) (u : Cube.Vector G (n + 1)) (r : G) :
    Cube.lower (c • u) r = c • Cube.lower u r := by
  funext j
  have h0 : (c • u) (finProdFinEquiv (j, (0 : Fin 2))) = c * u (finProdFinEquiv (j, (0 : Fin 2))) := rfl
  have h1 : (c • u) (finProdFinEquiv (j, (1 : Fin 2))) = c * u (finProdFinEquiv (j, (1 : Fin 2))) := rfl
  simp only [Cube.lower, Cube.sectionAt, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, h0, h1]
  ring

theorem cube_evaluate_add : ∀ (n : ℕ) (u v : Cube.Vector G n) (r : Fin n → G),
    Cube.evaluate n (u + v) r = Cube.evaluate n u r + Cube.evaluate n v r
  | 0, u, v, _ => rfl
  | n + 1, u, v, r => by
    simp only [Cube.evaluate, cube_lower_add]
    exact cube_evaluate_add n _ _ _

theorem cube_evaluate_smul : ∀ (n : ℕ) (c : G) (u : Cube.Vector G n) (r : Fin n → G),
    Cube.evaluate n (c • u) r = c * Cube.evaluate n u r
  | 0, c, u, _ => rfl
  | n + 1, c, u, r => by
    simp only [Cube.evaluate, cube_lower_smul]
    exact cube_evaluate_smul n c _ _

theorem cube_evaluate_zero : ∀ (n : ℕ) (r : Fin n → G),
    Cube.evaluate n (0 : Cube.Vector G n) r = 0
  | 0, _ => rfl
  | n + 1, r => by
    have h0 : Cube.lower (0 : Cube.Vector G (n + 1)) (r 0) = 0 := by
      funext j
      simp only [Cube.lower, Cube.sectionAt, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      change (0 : G) + ((0 : G) - 0) * r 0 = 0
      ring
    simp only [Cube.evaluate, h0]
    exact cube_evaluate_zero n _

theorem cube_evaluate_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → Cube.Vector G n) (r : Fin n → G) :
    Cube.evaluate n (∑ i ∈ s, f i) r = ∑ i ∈ s, Cube.evaluate n (f i) r := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, cube_evaluate_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, cube_evaluate_add, ih]

/-- 6-bit monomial product table: on bit-vector `t : Fin (2^n)`, takes the product of `f k` over
all coordinates `k` where bit `k` of `t` is set. -/
def bitProdTable (n : ℕ) (f : Fin n → G) (t : Fin (2 ^ n)) : G :=
  ∏ k : Fin n, if (t.val / 2 ^ k.val) % 2 = 1 then f k else 1

theorem cube_evaluate_bitProd : ∀ (n : ℕ) (f : Fin n → G) (r : Fin n → G),
    Cube.evaluate n (bitProdTable n f) r = ∏ k : Fin n, (1 + r k * (f k - 1))
  | 0, f, r => by
    simp [Cube.evaluate, bitProdTable]
  | n + 1, f, r => by
    have hlow : Cube.lower (bitProdTable (n + 1) f) (r 0) =
        (1 + r 0 * (f 0 - 1)) • bitProdTable n (Fin.tail f) := by
      funext j
      have h0 : (finProdFinEquiv (j, (0 : Fin 2))).val = 2 * j.val := by
        simp [finProdFinEquiv]
      have h1 : (finProdFinEquiv (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
        simp [finProdFinEquiv]; omega
      have hbit0 : bitProdTable (n + 1) f (finProdFinEquiv (j, (0 : Fin 2))) =
          bitProdTable n (Fin.tail f) j := by
        unfold bitProdTable
        rw [Fin.prod_univ_succ]
        simp only [h0, Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_mod_right,
          show ¬ (0 : ℕ) = 1 by decide, ↓reduceIte, one_mul]
        apply Finset.prod_congr rfl; intro k _
        simp only [Fin.val_succ, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2), Fin.tail]
      have hbit1 : bitProdTable (n + 1) f (finProdFinEquiv (j, (1 : Fin 2))) =
          f 0 * bitProdTable n (Fin.tail f) j := by
        unfold bitProdTable
        rw [Fin.prod_univ_succ]
        simp only [h1, Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_add_mod,
          show (1 : ℕ) % 2 = 1 by decide, ↓reduceIte]
        apply congrArg (f 0 * ·)
        apply Finset.prod_congr rfl; intro k _
        have hdiv : (2 * j.val + 1) / (2 * 2 ^ k.val) = j.val / 2 ^ k.val := by
          rw [← Nat.div_div_eq_div_mul, show (2 * j.val + 1) / 2 = j.val by omega]
        simp only [Fin.val_succ, pow_succ', hdiv, Fin.tail]
      simp only [Cube.lower, Cube.sectionAt, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, hbit0, hbit1]
      ring
    rw [Cube.evaluate, hlow, cube_evaluate_smul, cube_evaluate_bitProd n (Fin.tail f) (Fin.tail r),
      Fin.prod_univ_succ]
    rfl

/-! ### 7. Instantiation predicate `QueryBasisMatch` and discharging the `query` half of `finalWeight` -/

/-- Instantiation predicate binding the abstract final-basis `D.last` and nodes `D.nodes.z` to
the concrete 6-bit iterated-doubling monomial basis implemented by `query_weight_mle_pairs_f5`. -/
def QueryBasisMatch (D : Geometry M F G) : Prop :=
  ∀ (j : Line₂) (t : Tail),
    Payment.basisWeight D.last (D.nodes.z j) t =
      bitProdTable 6 (fun k => algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor (j, 0) 4)))) t

/-- Unconditional canonicality of `v.q` plus exact evaluation equality for the `query` component
of `lastWeight` under `D.e = algebraMap F G`, `QueryBasisMatch D`, and `QueryOrderAligned D a r`. -/
theorem source_query_weight {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    {success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (hEmb : D.e = algebraMap F G)
    (hres : Reservation 64#usize) (hMap : ArrayMapWiden)
    (pay : Payment.Public)
    (src : Source H pub o b s ks r)
    (coins : SourceCoins D H b s ks r log success leaves)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    CanonF v.q ∧
    (QueryBasisMatch D →
     QueryOrderAligned D (packet D (Refine.history (pin3H H) (pin3Ks ks))
       (Online.attempt basisF D (v2Packing D)
         (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)) r →
     let a := packet D (Refine.history (pin3H H) (pin3Ks ks))
       (Online.attempt basisF D (v2Packing D)
         (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)
     Cube.evaluate 6 (IOP.query D (Payment.Pin3.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) =
       algebraMap F G (absF v.q)) := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let att := Online.attempt basisF D (v2Packing D) t log success leaves
  let a := packet D t att
  have hprod : ProductCheck r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := lrun; exact hp
  obtain ⟨buf, digits, _, _, _, _, _, _, heq_tab, _, _, _, _, _, _, hq_call, _, _, _⟩ := hprod
  obtain ⟨_, _, hdig⟩ := equality_tables_refines hres v.qs cqs heq_tab
  have hgv : GeoValues (bytes b.val) r.lines r.geo := (source_geometry src).1
  have hpow := source_rho_powers hEmb src coins
  have hw_c : ∀ i < 21, ∃ wi, r.w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _, _⟩ := hpow i hi; exact ⟨wi, hwi, cwi⟩
  obtain ⟨q', eq', cq', vq'⟩ := query_weight_mle_pairs_refines hMap r.geo v.qs digits r.w
    (bytes b.val) r.lines hgv cqs hdig hw_c
  rw [hq_call, Result.ok.injEq] at eq'
  subst q'
  refine ⟨cq', fun hBasis hord => ?_⟩
  have hrounds : lastPoint D m a.w = fun k => algebraMap F G (atCoin v.qs k) := by
    funext k
    change D.e ((att.w .finalRounds : Fin 6 → F) k) = _
    rw [hEmb, coins.finalRounds pre mid order fin v lrun k]
  have hq_vec : IOP.query D (Payment.Pin3.completeAir pay.toStatement D) m a.w =
      ∑ i : Fin 21, ((rho D m a.w) ^ i.val) •
        Payment.basisWeight D.last (D.nodes.z (r.lines i).1) := by
    funext tail
    simp only [IOP.query, residual_eval_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Payment.Pin3.completeAir]
    apply Finset.sum_congr rfl; intro i _
    rw [hord i, mul_comm]
  change Cube.evaluate 6 (IOP.query D (Payment.Pin3.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) =
      algebraMap F G (absF v.q)
  rw [hq_vec, cube_evaluate_sum, vq', map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [cube_evaluate_smul]
  have hbw : Payment.basisWeight D.last (D.nodes.z (r.lines i).1) =
      bitProdTable 6 (fun k => algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor (r.lines i) 4)))) := by
    funext tail
    have := hBasis (r.lines i).1 tail
    have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
    rwa [hd4] at this
  rw [hbw, cube_evaluate_bitProd, hrounds]
  obtain ⟨wi, hwi, _, _, vwi⟩ := hpow i.val i.isLt
  have hwi' : algebraMap F G (absF (r.w.val[i.val]?.getD Quintic.ZERO)) = (rho D m a.w) ^ i.val := by
    rw [hwi, Option.getD_some, vwi]; rfl
  simp only [map_mul, map_prod, map_add, map_sub, map_one, hwi']
  ring

theorem lastWeight_eval_split (D : Geometry M F G) (pay : Payment.Public) (w : Coins D m) :
    (Payment.Pin3.completeAir pay.toStatement D).finalEval
        (lastWeight D (Payment.Pin3.completeAir pay.toStatement D) m w) (lastPoint D m w) =
      Cube.evaluate 6 (folded D (Payment.Pin3.completeAir pay.toStatement D) m w) (lastPoint D m w) +
      D.e (w .finalBatch) *
        Cube.evaluate 6 (IOP.query D (Payment.Pin3.completeAir pay.toStatement D) m w) (lastPoint D m w) := by
  change Cube.evaluate 6
      (folded D (Payment.Pin3.completeAir pay.toStatement D) m w +
        D.e (w .finalBatch) • IOP.query D (Payment.Pin3.completeAir pay.toStatement D) m w)
      (lastPoint D m w) = _
  rw [cube_evaluate_add 6, cube_evaluate_smul 6]

#print axioms query_weight_mle_pairs_refines
#print axioms cube_evaluate_bitProd
#print axioms source_query_weight
#print axioms lastWeight_eval_split
end
end V2.Refine.OnlineProof
