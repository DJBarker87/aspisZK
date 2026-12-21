import FirstClaim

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

/-- Standard-library slice conversion semantics for `Vec.as_slice` (proved by `rfl` in
`StdSemantics.slice_contents` under the 9-definition `FunsExternal.lean`). -/
def SliceContents : Prop :=
  ∀ v : alloc.vec.Vec Quintic,
    ∃ s, alloc.vec.Vec.as_slice alloc.alloc.Global v = Result.ok s ∧ s.val = v.val

/-- Multilinear equality-polynomial weight on the first `n` bits of `i` evaluated at `r`. -/
def eqProd {K : Type} [CommRing K] (r : ℕ → K) : ℕ → ℕ → K
  | 0, _ => 1
  | n + 1, i => eqProd r n i * (if i.testBit n then r n else 1 - r n)

theorem eqProd_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (r : ℕ → K) (n i : ℕ) :
    φ (eqProd r n i) = eqProd (fun k => φ (r k)) n i := by
  induction n with
  | zero => simp [eqProd]
  | succ n ih =>
    simp only [eqProd, map_mul, ih]
    split_ifs <;> simp

theorem eqProd_congr {K : Type} [CommRing K] {r₁ r₂ : ℕ → K} {n i₁ i₂ : ℕ}
    (hr : ∀ k < n, r₁ k = r₂ k) (hb : ∀ k < n, i₁.testBit k = i₂.testBit k) :
    eqProd r₁ n i₁ = eqProd r₂ n i₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eqProd]
    rw [ih (fun k hk => hr k (by omega)) (fun k hk => hb k (by omega)),
        hb n (by omega), hr n (by omega)]

theorem eqProd_shift {K : Type} [CommRing K] (r : ℕ → K) (n j : ℕ) (b : Fin 2) :
    eqProd r (n + 1) (2 * j + b.val) =
      (if b.val = 1 then r 0 else 1 - r 0) * eqProd (fun k => r (k + 1)) n j := by
  induction n with
  | zero =>
    fin_cases b
    · simp [eqProd]
    · simp [eqProd]
  | succ n ih =>
    change eqProd r (n + 1) (2 * j + b.val) *
        (if (2 * j + b.val).testBit (n + 1) then r (n + 1) else 1 - r (n + 1)) = _
    rw [ih]
    have hbit : (2 * j + b.val).testBit (n + 1) = j.testBit n := by
      rw [Nat.testBit_succ, show (2 * j + b.val) / 2 = j by omega]
    rw [hbit]
    simp only [eqProd]
    ring

theorem cube_evaluate_eq_sum {K : Type} [Field K] :
    ∀ (n : ℕ) (u : Cube.Vector K n) (r : Fin n → K),
      Cube.evaluate n u r =
        ∑ i : Fin (2 ^ n), u i * eqProd (fun k => if h : k < n then r ⟨k, h⟩ else 0) n i.val
  | 0, u, r => by
    simp [Cube.evaluate, eqProd]
  | n + 1, u, r => by
    rw [Cube.evaluate, cube_evaluate_eq_sum n (Cube.lower u (r 0)) (Fin.tail r)]
    let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) := finProdFinEquiv
    rw [← Equiv.sum_comp e (fun i : Fin (2 ^ (n + 1)) =>
      u i * eqProd (fun k => if h : k < n + 1 then r ⟨k, h⟩ else 0) (n + 1) i.val),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    have hval0 : (e (j, (0 : Fin 2))).val = 2 * j.val + 0 := by
      change (0 : Fin 2).val + 2 * j.val = 2 * j.val + 0
      simp only [Fin.val_zero]; omega
    have hval1 : (e (j, (1 : Fin 2))).val = 2 * j.val + 1 := by
      change (1 : Fin 2).val + 2 * j.val = 2 * j.val + 1
      simp only [Fin.val_one]; omega
    have hshift0 := eqProd_shift (fun k => if h : k < n + 1 then r ⟨k, h⟩ else 0) n j.val 0
    have hshift1 := eqProd_shift (fun k => if h : k < n + 1 then r ⟨k, h⟩ else 0) n j.val 1
    simp only [Fin.val_zero, Fin.val_one] at hshift0 hshift1
    have htail : eqProd (fun k => if h : k + 1 < n + 1 then r ⟨k + 1, h⟩ else 0) n j.val =
        eqProd (fun k => if h : k < n then Fin.tail r ⟨k, h⟩ else 0) n j.val := by
      apply eqProd_congr
      · intro k hk
        simp only [hk, Nat.add_lt_add_iff_right, ↓reduceDIte, Fin.tail, Fin.succ]
      · intro _ _; rfl
    have hu0 : u (e (j, (0 : Fin 2))) = u (finProdFinEquiv (j, (0 : Fin 2))) := rfl
    have hu1 : u (e (j, (1 : Fin 2))) = u (finProdFinEquiv (j, (1 : Fin 2))) := rfl
    rw [hval0, hval1, hshift0, hshift1, htail, hu0, hu1]
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    simp only [Cube.lower, Cube.sectionAt, Nat.zero_lt_succ, ↓reduceDIte, h0,
      show ¬(0 : ℕ) = 1 by decide, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

/-! ### `equality_tables_f5` refinement -/

theorem canon_one_f : CanonF Quintic.ONE := by
  unfold Quintic.ONE CanonF CanonM31
  decide

theorem abs_one_f : absF Quintic.ONE = 1 := by
  simp [Quintic.ONE, absF, eval5, limb, absM31, Array.make]

def digitWeight (r : ℕ → F) (k d : ℕ) : F :=
  (if d.testBit 0 then r (2 * k) else 1 - r (2 * k)) *
  (if d.testBit 1 then r (2 * k + 1) else 1 - r (2 * k + 1))

theorem digit_closure_refines (r : DrawArray) (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q)
    (k : Usize) (hk : k.val < 3) :
    ∃ arr, f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut r k =
        Result.ok (arr, r) ∧
      ∀ d < 4, ∃ q, arr.val[d]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) k.val d := by
  have h2k : (Usize.wrapping_mul 2#usize k).val = 2 * k.val := by
    have bound := UScalar.hSize 6#usize
    rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by change 6 < _ at bound; omega)]
  have h2k1 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize k) 1#usize).val = 2 * k.val + 1 := by
    have bound := UScalar.hSize 6#usize
    rw [Usize.wrapping_add_val_eq, h2k, UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by change 6 < _ at bound; omega)]
  obtain ⟨a, ea, ca⟩ := cr (2 * k.val) (by omega)
  obtain ⟨b, eb, cb⟩ := cr (2 * k.val + 1) (by omega)
  have ia : Array.index_usize r (Usize.wrapping_mul 2#usize k) = Result.ok a := by
    simp [Array.index_usize, h2k, ea]
  have ib : Array.index_usize r (Usize.wrapping_add (Usize.wrapping_mul 2#usize k) 1#usize) = Result.ok b := by
    simp [Array.index_usize, h2k1, eb]
  obtain ⟨ab, eab, cab, rab⟩ := f_mul a b ca cb
  obtain ⟨q, eq0, cq0, rq0⟩ := f_sub Quintic.ONE a canon_one_f ca
  obtain ⟨q1, eq1, cq1, rq1⟩ := f_sub q b cq0 cb
  obtain ⟨q2, eq2, cq2, rq2⟩ := f_add q1 ab cq1 cab
  obtain ⟨q3, eq3, cq3, rq3⟩ := f_sub a ab ca cab
  obtain ⟨q4, eq4, cq4, rq4⟩ := f_sub b ab cb cab
  refine ⟨Array.make 4#usize [q2, q3, q4, ab], ?_, ?_⟩
  · simp only [f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut,
      bind_lift, bind_ok, ia, ib, eab, eq0, eq1, eq2, eq3, eq4]
  · intro d hd
    have ha : (r.val[2 * k.val]?.map absF).getD 0 = absF a := by simp [ea]
    have hb : (r.val[2 * k.val + 1]?.map absF).getD 0 = absF b := by simp [eb]
    interval_cases d
    · refine ⟨q2, rfl, cq2, ?_⟩
      simp only [digitWeight, ha, hb, rq2, rq1, rq0, rab, abs_one_f,
        show Nat.testBit 0 0 = false by decide, show Nat.testBit 0 1 = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      ring
    · refine ⟨q3, rfl, cq3, ?_⟩
      simp only [digitWeight, ha, hb, rq3, rab,
        show Nat.testBit 1 0 = true by decide, show Nat.testBit 1 1 = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      ring
    · refine ⟨q4, rfl, cq4, ?_⟩
      simp only [digitWeight, ha, hb, rq4, rab,
        show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      ring
    · refine ⟨ab, rfl, cab, ?_⟩
      simp only [digitWeight, ha, hb, rab,
        show Nat.testBit 3 0 = true by decide, show Nat.testBit 3 1 = true by decide,
        ↓reduceIte]

private theorem range_next_lt (a b : Usize) (h : a.val < b.val) :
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

private theorem range_next_ge (a b : Usize) (h : b.val ≤ a.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := a, «end» := b } =
      Result.ok (none, { start := a, «end» := b }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, Nat.not_lt.mpr h]

private theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (hx : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]

private theorem vec_index_mut_set {α : Type} (v : alloc.vec.Vec α) (i : Usize)
    (hlt : i.val < v.val.length) :
    ∃ x back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back) ∧
      ∀ y, (back y).val = v.val.set i.val y := by
  refine ⟨v.val[i.val], v.set i, ?_, fun y => by simp [alloc.vec.Vec.set]⟩
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hlt]

theorem eq_inner_run (rVal : ℕ → F) (b : ℕ) (hb : b < 6) (n : Usize) (hn : n.val = 2 ^ b)
    (pr : Multiplier) (hpr : built pr) (hprVal : absF pr.value = rVal b)
    (j : Usize) (hj : j.val ≤ n.val) (eq : alloc.vec.Vec Quintic) (hlen : eq.val.length = 64)
    (hpre_done : ∀ k < j.val, ∃ q, eq.val[k]? = some q ∧ CanonF q ∧ absF q = eqProd rVal (b + 1) k)
    (hpre_hi : ∀ k < j.val, ∃ q, eq.val[k + n.val]? = some q ∧ CanonF q ∧
      absF q = eqProd rVal (b + 1) (k + n.val))
    (hpre_todo : ∀ k, j.val ≤ k → k < n.val → ∃ q, eq.val[k]? = some q ∧ CanonF q ∧
      absF q = eqProd rVal b k) :
    ∃ eq', f5w24_one_tx.equality_tables_f5_loop0_loop0 { start := j, «end» := n } eq n pr =
        Result.ok eq' ∧
      eq'.val.length = 64 ∧
      ∀ k < 2 * n.val, ∃ q, eq'.val[k]? = some q ∧ CanonF q ∧ absF q = eqProd rVal (b + 1) k := by
  generalize he : n.val - j.val = rem
  induction rem generalizing j eq with
  | zero =>
    have hstop : n.val ≤ j.val := by omega
    refine ⟨eq, ?_, hlen, ?_⟩
    · rw [f5w24_one_tx.equality_tables_f5_loop0_loop0, loop]
      simp only [f5w24_one_tx.equality_tables_f5_loop0_loop0.body, range_next_ge j n hstop,
        Aeneas.Std.uncurry, bind_ok]
    · intro k hk
      by_cases hkn : k < n.val
      · exact hpre_done k (by omega)
      · have hsub : k - n.val < j.val := by omega
        have heq : k - n.val + n.val = k := by omega
        rw [← heq]
        exact hpre_hi (k - n.val) hsub
  | succ rem ih =>
    have hlt : j.val < n.val := by omega
    have h2n : 2 ^ b ≤ 32 := by
      have : b ≤ 5 := by omega
      exact Nat.pow_le_pow_right (by decide) this
    have hjn : (Usize.wrapping_add j n).val = j.val + n.val := by
      have bound := UScalar.hSize 64#usize
      rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt (by change 64 < _ at bound; omega)]
    obtain ⟨q, eq_q, cq, rq⟩ := hpre_todo j.val le_rfl hlt
    obtain ⟨high, ehigh, chigh, rhigh⟩ := prepared_mul pr q hpr cq
    obtain ⟨_, back1, emut1, hset1⟩ := vec_index_mut_set eq (Usize.wrapping_add j n) (by omega)
    let eq1 := back1 high
    have hlen1 : eq1.val.length = 64 := by rw [hset1, List.length_set, hlen]
    have heq1_j : eq1.val[j.val]? = some q := by
      rw [hset1, List.getElem?_set_ne (by omega)]; exact eq_q
    obtain ⟨low, elow, clow, rlow⟩ := f_sub q high cq chigh
    obtain ⟨_, back2, emut2, hset2⟩ := vec_index_mut_set eq1 j (by omega)
    let eq2 := back2 low
    have hlen2 : eq2.val.length = 64 := by rw [hset2, List.length_set, hlen1]
    have hstep : f5w24_one_tx.equality_tables_f5_loop0_loop0.body n pr { start := j, «end» := n } eq =
        Result.ok (.cont ({ start := inc j, «end» := n }, eq2)) := by
      simp only [f5w24_one_tx.equality_tables_f5_loop0_loop0.body, range_next_lt j n hlt,
        Aeneas.Std.uncurry, bind_lift, bind_ok, vec_index_ok eq j eq_q, ehigh, emut1]
      change (do
        let q1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) eq1 j
        let q2 ← q1.sub high
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Quintic) eq1 j
        Result.ok (ControlFlow.cont (({ start := inc j, «end» := n } : core.ops.range.Range Usize),
          index_mut_back1 q2))) = _
      simp [vec_index_ok eq1 j heq1_j, elow, emut2, eq2]
    have hnext : (inc j).val = j.val + 1 := next_val j n hlt
    have hbit_lo : j.val.testBit b = false := Nat.testBit_lt_two_pow (by omega)
    have hbit_hi : (j.val + n.val).testBit b = true := by
      rw [hn, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt (show j.val < 2 ^ b by omega)]
      decide
    have hbits_hi : ∀ k < b, (j.val + n.val).testBit k = j.val.testBit k := by
      intro k hk
      rw [hn, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : (j.val + 2 ^ b) / 2 ^ k = j.val / 2 ^ k + 2 ^ (b - k) := by
        have hpow : 2 ^ b = 2 ^ (b - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [hdiv]
      have heven : 2 ^ (b - k) % 2 = 0 := by
        have h1 : 1 ≤ b - k := by omega
        rw [← Nat.sub_add_cancel h1, Nat.pow_succ]; omega
      simp [Nat.add_mod, heven]
    have hval_lo : absF low = eqProd rVal (b + 1) j.val := by
      rw [rlow, rhigh, hprVal, rq, eqProd, hbit_lo]
      simp; ring
    have hval_hi : absF high = eqProd rVal (b + 1) (j.val + n.val) := by
      rw [rhigh, hprVal, rq, eqProd, hbit_hi]
      have hc := eqProd_congr (r₁ := rVal) (r₂ := rVal) (n := b) (i₁ := j.val + n.val) (i₂ := j.val)
        (fun _ _ => rfl) hbits_hi
      rw [hc]
      simp [mul_comm]
    have hd' : ∀ k < (inc j).val, ∃ q, eq2.val[k]? = some q ∧ CanonF q ∧
        absF q = eqProd rVal (b + 1) k := by
      intro k hk
      rw [hset2]
      by_cases hkj : j.val = k
      · subst k
        exact ⟨low, by rw [List.getElem?_set_self (by omega)], clow, hval_lo⟩
      · rw [List.getElem?_set_ne hkj, hset1, List.getElem?_set_ne (by omega)]
        exact hpre_done k (by omega)
    have hhi' : ∀ k < (inc j).val, ∃ q, eq2.val[k + n.val]? = some q ∧ CanonF q ∧
        absF q = eqProd rVal (b + 1) (k + n.val) := by
      intro k hk
      rw [hset2, List.getElem?_set_ne (by omega), hset1]
      by_cases hkj : j.val = k
      · subst k
        exact ⟨high, by rw [hjn, List.getElem?_set_self (by omega)], chigh, hval_hi⟩
      · rw [List.getElem?_set_ne (by omega)]
        exact hpre_hi k (by omega)
    have htodo' : ∀ k, (inc j).val ≤ k → k < n.val → ∃ q, eq2.val[k]? = some q ∧ CanonF q ∧
        absF q = eqProd rVal b k := by
      intro k hlo hhi
      rw [hset2, List.getElem?_set_ne (by omega), hset1, List.getElem?_set_ne (by omega)]
      exact hpre_todo k (by omega) hhi
    obtain ⟨eq', heq', hlen', hall'⟩ := ih (inc j) (by omega) eq2 hlen2 hd' hhi' htodo' (by omega)
    refine ⟨eq', ?_, hlen', hall'⟩
    rw [f5w24_one_tx.equality_tables_f5_loop0_loop0, loop]
    simp only [hstep, bind_ok]
    exact heq'

theorem eq_outer_run (r : DrawArray) (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q)
    (b : Usize) (hb_lo : 2 ≤ b.val) (hb_hi : b.val ≤ 6) (n : Usize) (hn : n.val = 2 ^ b.val)
    (eq : alloc.vec.Vec Quintic) (hlen : eq.val.length = 64)
    (hpre : ∀ k < n.val, ∃ q, eq.val[k]? = some q ∧ CanonF q ∧
      absF q = eqProd (fun i => (r.val[i]?.map absF).getD 0) b.val k) :
    ∃ eq', f5w24_one_tx.equality_tables_f5_loop0 { start := b, «end» := 6#usize } r eq n =
        Result.ok eq' ∧
      eq'.val.length = 64 ∧
      ∀ k < 64, ∃ q, eq'.val[k]? = some q ∧ CanonF q ∧
        absF q = eqProd (fun i => (r.val[i]?.map absF).getD 0) 6 k := by
  generalize he : 6 - b.val = rem
  induction rem generalizing b n eq with
  | zero =>
    have hstop : (6#usize).val ≤ b.val := by simp; omega
    have hb6 : b.val = 6 := by omega
    refine ⟨eq, ?_, hlen, ?_⟩
    · rw [f5w24_one_tx.equality_tables_f5_loop0, loop]
      simp only [f5w24_one_tx.equality_tables_f5_loop0.body, range_next_ge b 6#usize hstop,
        Aeneas.Std.uncurry, bind_ok]
    · intro k hk
      rw [hb6] at hn hpre
      exact hpre k (by omega)
  | succ rem ih =>
    have hlt : b.val < (6#usize).val := by simp; omega
    obtain ⟨rb, erb, crb⟩ := cr b.val (by omega)
    have irb : Array.index_usize r b = Result.ok rb := by simp [Array.index_usize, erb]
    obtain ⟨pr, epr, prVal, hpr⟩ := build_multiplier rb crb
    let rVal : ℕ → F := fun i => (r.val[i]?.map absF).getD 0
    have hprVal : absF pr.value = rVal b.val := by rw [prVal]; simp [rVal, erb]
    obtain ⟨eq1, heq1, hlen1, hall1⟩ := eq_inner_run rVal b.val (by omega) n hn pr hpr hprVal
      0#usize (Nat.zero_le _) eq hlen (by intro k hk; simp at hk) (by intro k hk; simp at hk)
      (fun k _ hk => hpre k hk)
    have hnext_b : (inc b).val = b.val + 1 := next_val b 6#usize hlt
    have hn_le : 2 ^ b.val ≤ 32 := by
      have : b.val ≤ 5 := by omega
      exact Nat.pow_le_pow_right (by decide) this
    let n1 := Usize.wrapping_mul n 2#usize
    have hn1 : n1.val = 2 ^ (inc b).val := by
      have bound := UScalar.hSize 64#usize
      rw [show n1 = Usize.wrapping_mul n 2#usize from rfl, Usize.wrapping_mul_val_eq,
        UScalar.ofNatCore_val_eq, hn, hnext_b, Nat.pow_succ,
        Nat.mod_eq_of_lt (by change 64 < _ at bound; omega)]
    have hstep : f5w24_one_tx.equality_tables_f5_loop0.body r { start := b, «end» := 6#usize } eq n =
        Result.ok (.cont ({ start := inc b, «end» := 6#usize }, eq1, n1)) := by
      simp only [f5w24_one_tx.equality_tables_f5_loop0.body, range_next_lt b 6#usize hlt,
        Aeneas.Std.uncurry, bind_lift, bind_ok, irb, epr, heq1]
      rfl
    have hpre1 : ∀ k < n1.val, ∃ q, eq1.val[k]? = some q ∧ CanonF q ∧
        absF q = eqProd rVal (inc b).val k := by
      intro k hk
      rw [hnext_b]
      exact hall1 k (by rw [hn1, hnext_b, Nat.pow_succ] at hk; omega)
    obtain ⟨eq', heq', hlen', hall'⟩ := ih (inc b) (by omega) (by omega) n1 hn1 eq1 hlen1 hpre1 (by omega)
    refine ⟨eq', ?_, hlen', hall'⟩
    rw [f5w24_one_tx.equality_tables_f5_loop0, loop]
    simp only [hstep, bind_ok]
    exact heq'

theorem equality_tables_refines (hres : Reservation 64#usize) (r : DrawArray)
    (cr : ∀ i < 6, ∃ q, r.val[i]? = some q ∧ CanonF q)
    {buf : alloc.vec.Vec Quintic} {digits : Array (Array Quintic 4#usize) 3#usize}
    (heq : f5w24_one_tx.equality_tables_f5 r = Result.ok (.Ok (buf, digits))) :
    buf.val.length = 64 ∧
    (∀ k < 64, ∃ q, buf.val[k]? = some q ∧ CanonF q ∧
      absF q = eqProd (fun i => (r.val[i]?.map absF).getD 0) 6 k) ∧
    (∀ j < 3, ∃ d, digits.val[j]? = some d ∧
      ∀ c < 4, ∃ q, d.val[c]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c) := by
  obtain ⟨v0, ev0, hv0⟩ := reserved 64#usize _ hres
  have hfn : ∃ dig : Array (Array Quintic 4#usize) 3#usize,
      core.array.from_fn 3#usize
        f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 r =
        Result.ok dig ∧
      ∀ j < 3, ∃ d, dig.val[j]? = some d ∧
        ∀ c < 4, ∃ q, d.val[c]? = some q ∧ CanonF q ∧
          absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c := by
    let post : ℕ → Array Quintic 4#usize × DrawArray → Prop := fun j p =>
      p.2 = r ∧ ∀ c < 4, ∃ q, p.1.val[c]? = some q ∧ CanonF q ∧
        absF q = digitWeight (fun i => (r.val[i]?.map absF).getD 0) j c
    have hspec := core.array.from_fn.spec_stateless 3#usize
      f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 r
      (post := post)
      (by
        intro j hj
        obtain ⟨arr, earr, harr⟩ := digit_closure_refines r cr j hj
        change Aeneas.Std.WP.spec
          (f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut r j)
          (post j.val)
        rw [earr, Aeneas.Std.WP.spec_ok]
        exact ⟨rfl, harr⟩)
      (fun _ _ hp => hp.1)
    rcases outcome (core.array.from_fn 3#usize
      f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 r)
      with hdiv | ⟨e, hfail⟩ | ⟨dig, hok⟩
    · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
    · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
    · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
      refine ⟨dig, hok, ?_⟩
      intro j hj
      have hlt : j < dig.val.length := by rw [dig.property]; exact hj
      refine ⟨dig.val[j], List.getElem?_eq_getElem hlt, (hspec j hlt).2⟩
  obtain ⟨dig, edig, hdig⟩ := hfn
  obtain ⟨d0, ed0, hd0⟩ := hdig 0 (by decide)
  have id0 : Array.index_usize dig 0#usize = Result.ok d0 := by
    rw [List.getElem?_eq_getElem (by rw [dig.property]; decide), Option.some.injEq] at ed0
    simp [Array.index_usize, ed0]
  have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Quintic)
      v0 { «end» := 4#usize } =
      Result.ok (Slice.from (v0.val.slice 0 4) (by scalar_tac),
        fun s' => alloc.vec.Vec.from (List.setSlice! v0.val 0 s'.val) (by simp)) := by
    have hv0' : v0.slice.val.length = 64 := hv0
    simp [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      Slice.length, hv0', alloc.vec.Vec.from, Functor.map]
    exact ⟨rfl, rfl⟩
  have hcp : core.slice.Slice.copy_from_slice Quintic.Insts.CoreMarkerCopy
      (Slice.from (v0.val.slice 0 4) (by scalar_tac)) (Array.to_slice d0) =
      Result.ok (Array.to_slice d0) := by
    simp [core.slice.Slice.copy_from_slice, Slice.len, d0.property, hv0]
  let v1 : alloc.vec.Vec Quintic := alloc.vec.Vec.from (List.setSlice! v0.val 0 d0.val) (by simp)
  have hv1_len : v1.val.length = 64 := by simp [v1, List.length_setSlice!, hv0]
  have hv1_pre : ∀ k < 4, ∃ q, v1.val[k]? = some q ∧ CanonF q ∧
      absF q = eqProd (fun i => (r.val[i]?.map absF).getD 0) 2 k := by
    intro k hk
    obtain ⟨q, eq_q, cq, rq⟩ := hd0 k hk
    refine ⟨q, ?_, cq, ?_⟩
    · have hset := List.setSlice!_getElem?_middle v0.val d0.val 0 k
        ⟨Nat.zero_le _, by rw [d0.property]; simp only [UScalar.ofNatCore_val_eq]; omega,
          by rw [hv0]; simp only [UScalar.ofNatCore_val_eq]; omega⟩
      simpa [v1, hset] using eq_q
    · rw [rq, digitWeight, eqProd, eqProd, eqProd]
      simp
  obtain ⟨eq', heq', hlen', hall'⟩ := eq_outer_run r cr 2#usize (by decide) (by decide)
    4#usize (by decide) v1 hv1_len hv1_pre
  have hrun : f5w24_one_tx.equality_tables_f5 r = Result.ok (.Ok (eq', dig)) := by
    unfold allocateF at ev0
    simp only [f5w24_one_tx.equality_tables_f5, ev0, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, edig, id0, hmut, hcp,
      Aeneas.Std.uncurry, bind_ok, bind_lift, Array.val_to_slice]
    change (do
      let eq ← f5w24_one_tx.equality_tables_f5_loop0 { start := 2#usize, «end» := 6#usize } r v1 4#usize
      Result.ok (core.result.Result.Ok (eq, dig))) = _
    simp [heq']
  rw [hrun, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨hlen', hall', hdig⟩

/-! ### `final_message_at_g` refinement -/

private def DenseVal (s : DenseDot) (n : ℕ) (v : F) : Prop :=
  (∀ i < 5, (limb s.sums i).val ≤ n * Refine.cap) ∧
  eval5 (limb s.sums 0).val (limb s.sums 1).val (limb s.sums 2).val
    (limb s.sums 3).val (limb s.sums 4).val = v

private theorem dense_init : ∃ s, DenseDot.new = Result.ok s ∧ DenseVal s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0; simp [eval5]

private theorem dense_step {s : DenseDot} {n : ℕ} {v : F} (hs : DenseVal s n v)
    (room : (n + 1) * Refine.cap < 18446744073709551616)
    {x y : Quintic} (cx : CanonF x) (cy : CanonF y) :
    ∃ t, DenseDot.push s x y = Result.ok t ∧ DenseVal t (n + 1) (v + absF x * absF y) := by
  obtain ⟨r, er, a, b, c, d, e, ha, hb, hc, hd, he, val⟩ := raw_product x y cx cy
  let s0 := limb s.sums 0; let s1 := limb s.sums 1; let s2 := limb s.sums 2
  let s3 := limb s.sums 3; let s4 := limb s.sums 4
  let w0 := U64.wrapping_add s0 (limb r 0)
  let w1 := U64.wrapping_add s1 (limb r 1)
  let w2 := U64.wrapping_add s2 (limb r 2)
  let w3 := U64.wrapping_add s3 (limb r 3)
  let w4 := U64.wrapping_add s4 (limb r 4)
  have heta : s.sums = five s0 s1 s2 s3 s4 := (expand_five s.sums).symm
  have hrun : DenseDot.push s x y = Result.ok ⟨five w0 w1 w2 w3 w4⟩ := by
    simp only [DenseDot.push, er, bind_ok, bind_lift, idx0, idx1, idx2, idx3, idx4]
    rw [heta]
    simp [five, Array.update, Array.make, limb, s0, s1, s2, s3, s4, w0, w1, w2, w3, w4]
  have fits {i : ℕ} {z : M} (hi : i < 5) (h : Fits (limb r i) Refine.cap z) :
      Fits (U64.wrapping_add (limb s.sums i) (limb r i)) ((n + 1) * Refine.cap)
        ((limb s.sums i).val + z) := by
    rw [Nat.succ_mul] at room ⊢
    exact sum_fit ⟨hs.1 i hi, rfl⟩ h room
  have f0 := fits (by decide) ha
  have f1 := fits (by decide) hb
  have f2 := fits (by decide) hc
  have f3 := fits (by decide) hd
  have f4 := fits (by decide) he
  refine ⟨⟨five w0 w1 w2 w3 w4⟩, hrun, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact f0.1
    · exact f1.1
    · exact f2.1
    · exact f3.1
    · exact f4.1
  · change eval5 w0.val w1.val w2.val w3.val w4.val = v + absF x * absF y
    rw [f0.2, f1.2, f2.2, f3.2, f4.2, eval5_add, val, hs.2]

private theorem msg_field_read {msg : Slice U8} (good : wordsOK (bytes msg.val) 2560)
    (i : Usize) (hi : i.val < 128) :
    ∃ v, f5w24_weights.field_f msg i = Result.ok v ∧ CanonF v ∧
      absF v = readF (bytes msg.val) i.val := by
  have size := good.1
  rw [bytes_length] at size
  obtain ⟨v, ev, cv, rv⟩ := field_read msg i (by omega)
  refine ⟨v, ev, cv.mpr ?_, rv⟩
  intro j hj
  rw [show 20 * i.val + 4 * j = 4 * (5 * i.val + j) by omega]
  exact good.2 _ (by omega)

theorem final_msg_loop0_run (msg : Slice U8) (good : wordsOK (bytes msg.val) 2560)
    (table : Array Quintic 64#usize) (tF : ℕ → F)
    (ht : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q ∧ absF q = tF i)
    (dot : DenseDot) (j : Usize) (le : j.val ≤ 64) (v : F) (pre : DenseVal dot j.val v) :
    ∃ dot', f5w24_one_tx.final_message_at_g_loop0 msg table dot j = Result.ok dot' ∧
      DenseVal dot' 64 (v + ∑ k ∈ Finset.range (64 - j.val),
        readF (bytes msg.val) (2 * (j.val + k)) * tF (j.val + k)) := by
  generalize he : 64 - j.val = rem
  induction rem generalizing dot j v with
  | zero =>
    have hstop : j.val = 64 := by omega
    refine ⟨dot, ?_, ?_⟩
    · rw [f5w24_one_tx.final_message_at_g_loop0, loop]
      simp only [f5w24_one_tx.final_message_at_g_loop0.body,
        show ¬j < 64#usize from Nat.not_lt.mpr hstop.ge, ↓reduceIte, bind_ok]
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact hstop ▸ pre
  | succ rem ih =>
    have hlt : j.val < 64 := by omega
    have h2j : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
      have bound := UScalar.hSize 128#usize
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by change 128 < _ at bound; omega)]
    obtain ⟨q, eq_q, cq, rq⟩ := msg_field_read good (Usize.wrapping_mul 2#usize j) (by omega)
    obtain ⟨tq, etq, ctq, rtq⟩ := ht j.val hlt
    have itq : Array.index_usize table j = Result.ok tq := by simp [Array.index_usize, etq]
    have room : (j.val + 1) * Refine.cap < 18446744073709551616 := by unfold Refine.cap; omega
    obtain ⟨dot1, edot1, hdot1⟩ := dense_step pre room cq ctq
    have hstep : f5w24_one_tx.final_message_at_g_loop0.body msg table dot j =
        Result.ok (.cont (dot1, inc j)) := by
      simp only [f5w24_one_tx.final_message_at_g_loop0.body, show j < 64#usize from hlt,
        ↓reduceIte, eq_q, itq, edot1, bind_lift, bind_ok, inc]
    have hnext : (inc j).val = j.val + 1 := next_val j 64#usize hlt
    have hdot1' : DenseVal dot1 (inc j).val (v + readF (bytes msg.val) (2 * j.val) * tF j.val) := by
      rw [hnext, ← h2j, ← rq, ← rtq]
      exact hdot1
    obtain ⟨dot', edot', hdot'⟩ := ih dot1 (inc j) (by omega)
      (v + readF (bytes msg.val) (2 * j.val) * tF j.val) hdot1' (by omega)
    refine ⟨dot', ?_, ?_⟩
    · rw [f5w24_one_tx.final_message_at_g_loop0, loop]
      simp only [hstep, bind_ok]
      exact edot'
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum : ∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * ((inc j).val + k)) * tF ((inc j).val + k) =
          ∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * (j.val + (k + 1))) * tF (j.val + (k + 1)) := by
        apply Finset.sum_congr rfl; intro k _
        rw [hnext, Nat.add_assoc, Nat.add_comm 1 k]
      rw [hsum] at hdot'
      have heq : v + readF (bytes msg.val) (2 * j.val) * tF j.val +
          ∑ k ∈ Finset.range rem, readF (bytes msg.val) (2 * (j.val + (k + 1))) * tF (j.val + (k + 1)) =
          v + (∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * (j.val + (k + 1))) * tF (j.val + (k + 1)) +
            readF (bytes msg.val) (2 * j.val) * tF j.val) := by ring
      exact heq ▸ hdot'

theorem final_msg_loop1_run (msg : Slice U8) (good : wordsOK (bytes msg.val) 2560)
    (table : Array Quintic 64#usize) (tF : ℕ → F)
    (ht : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q ∧ absF q = tF i)
    (dot : DenseDot) (j : Usize) (le : j.val ≤ 64) (v : F) (pre : DenseVal dot j.val v) :
    ∃ dot', f5w24_one_tx.final_message_at_g_loop1 msg table dot j = Result.ok dot' ∧
      DenseVal dot' 64 (v + ∑ k ∈ Finset.range (64 - j.val),
        readF (bytes msg.val) (2 * (j.val + k) + 1) * tF (j.val + k)) := by
  generalize he : 64 - j.val = rem
  induction rem generalizing dot j v with
  | zero =>
    have hstop : j.val = 64 := by omega
    refine ⟨dot, ?_, ?_⟩
    · rw [f5w24_one_tx.final_message_at_g_loop1, loop]
      simp only [f5w24_one_tx.final_message_at_g_loop1.body,
        show ¬j < 64#usize from Nat.not_lt.mpr hstop.ge, ↓reduceIte, bind_ok]
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact hstop ▸ pre
  | succ rem ih =>
    have hlt : j.val < 64 := by omega
    have h2j : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
      have bound := UScalar.hSize 128#usize
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by change 128 < _ at bound; omega)]
    have h2j1 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val = 2 * j.val + 1 := by
      have bound := UScalar.hSize 128#usize
      rw [Usize.wrapping_add_val_eq, h2j, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by change 128 < _ at bound; omega)]
    obtain ⟨q, eq_q, cq, rq⟩ := msg_field_read good
      (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) (by omega)
    obtain ⟨tq, etq, ctq, rtq⟩ := ht j.val hlt
    have itq : Array.index_usize table j = Result.ok tq := by simp [Array.index_usize, etq]
    have room : (j.val + 1) * Refine.cap < 18446744073709551616 := by unfold Refine.cap; omega
    obtain ⟨dot1, edot1, hdot1⟩ := dense_step pre room cq ctq
    have hstep : f5w24_one_tx.final_message_at_g_loop1.body msg table dot j =
        Result.ok (.cont (dot1, inc j)) := by
      simp only [f5w24_one_tx.final_message_at_g_loop1.body, show j < 64#usize from hlt,
        ↓reduceIte, eq_q, itq, edot1, bind_lift, bind_ok, inc]
    have hnext : (inc j).val = j.val + 1 := next_val j 64#usize hlt
    have hdot1' : DenseVal dot1 (inc j).val (v + readF (bytes msg.val) (2 * j.val + 1) * tF j.val) := by
      rw [hnext, ← h2j1, ← rq, ← rtq]
      exact hdot1
    obtain ⟨dot', edot', hdot'⟩ := ih dot1 (inc j) (by omega)
      (v + readF (bytes msg.val) (2 * j.val + 1) * tF j.val) hdot1' (by omega)
    refine ⟨dot', ?_, ?_⟩
    · rw [f5w24_one_tx.final_message_at_g_loop1, loop]
      simp only [hstep, bind_ok]
      exact edot'
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum : ∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * ((inc j).val + k) + 1) * tF ((inc j).val + k) =
          ∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * (j.val + (k + 1)) + 1) * tF (j.val + (k + 1)) := by
        apply Finset.sum_congr rfl; intro k _
        rw [hnext, Nat.add_assoc, Nat.add_comm 1 k]
      rw [hsum] at hdot'
      have heq : v + readF (bytes msg.val) (2 * j.val + 1) * tF j.val +
          ∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * (j.val + (k + 1)) + 1) * tF (j.val + (k + 1)) =
          v + (∑ k ∈ Finset.range rem,
            readF (bytes msg.val) (2 * (j.val + (k + 1)) + 1) * tF (j.val + (k + 1)) +
            readF (bytes msg.val) (2 * j.val + 1) * tF j.val) := by ring
      exact heq ▸ hdot'

theorem readG_as_pair (x : Bytes) (i : ℕ) :
    readG x i = algebraMap F G (readF x (2 * i)) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (readF x (2 * i + 1)) := by
  have h1 := read_window x i
  have h2 := read_pair (slice x (40 * i) 40)
  rw [← h1, h2]
  have hlo : readF ((slice x (40 * i) 40).take 20) 0 = readF x (2 * i) := by
    unfold readF
    congr 1; funext k
    have htake : (slice x (40 * i) 40).take 20 = slice x (40 * i) 20 := by
      simp [slice, List.take_take]
    rw [htake, slice_word _ _ _ _ (by omega)]
    congr 2; omega
  have hhi : readF ((slice x (40 * i) 40).drop 20) 0 = readF x (2 * i + 1) := by
    unfold readF
    congr 1; funext k
    have hdrop : (slice x (40 * i) 40).drop 20 = slice x (40 * i + 20) 20 := by
      simp [slice, List.drop_take, List.drop_drop]
    rw [hdrop, slice_word _ _ _ _ (by omega)]
    congr 2; omega
  rw [hlo, hhi]

theorem final_message_at_g_refines (msg : Slice U8) (good : wordsOK (bytes msg.val) 2560)
    (table : Array Quintic 64#usize) (r : Fin 6 → F)
    (ht : ∀ i < 64, ∃ q, table.val[i]? = some q ∧ CanonF q ∧
      absF q = eqProd (fun k => if h : k < 6 then r ⟨k, h⟩ else 0) 6 i)
    {f : Decic} (hf : f5w24_one_tx.final_message_at_g msg table = Result.ok f) :
    CanonG f ∧
    absG f = Cube.evaluate 6 (Payload.decode (bytes msg.val)) (fun b => algebraMap F G (r b)) := by
  let tF : ℕ → F := fun i => eqProd (fun k => if h : k < 6 then r ⟨k, h⟩ else 0) 6 i
  obtain ⟨dot0, edot0, hdot0⟩ := dense_init
  obtain ⟨dotLo, edotLo, hdotLo⟩ := final_msg_loop0_run msg good table tF ht dot0 0#usize (by decide) 0 hdot0
  obtain ⟨lo, elo, clo, rlo⟩ := dense_finish dotLo
  obtain ⟨dotHi, edotHi, hdotHi⟩ := final_msg_loop1_run msg good table tF ht dot0 0#usize (by decide) 0 hdot0
  obtain ⟨hi, ehi, chi, rhi⟩ := dense_finish dotHi
  simp only [f5w24_one_tx.final_message_at_g, edot0, edotLo, elo, edotHi, ehi, Decic.new, bind_ok] at hf
  rw [Result.ok.injEq] at hf
  subst f
  refine ⟨⟨clo, chi⟩, ?_⟩
  rw [cube_evaluate_eq_sum 6]
  have hlo' : absF lo = ∑ j : Fin 64, readF (bytes msg.val) (2 * j.val) * tF j.val := by
    rw [rlo, hdotLo.2, zero_add, Fin.sum_univ_eq_sum_range (fun idx => readF (bytes msg.val) (2 * idx) * tF idx) 64]
    simp [UScalar.ofNatCore_val_eq]
  have hhi' : absF hi = ∑ j : Fin 64, readF (bytes msg.val) (2 * j.val + 1) * tF j.val := by
    rw [rhi, hdotHi.2, zero_add, Fin.sum_univ_eq_sum_range (fun idx => readF (bytes msg.val) (2 * idx + 1) * tF idx) 64]
    simp [UScalar.ofNatCore_val_eq]
  rw [absG, hlo', hhi']
  simp only [map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hdec : Payload.decode (bytes msg.val) i = readG (bytes msg.val) i.val := rfl
  have hpair := readG_as_pair (bytes msg.val) i.val
  have heq_t : eqProd (fun k => if h : k < 6 then (algebraMap F G) (r ⟨k, h⟩) else 0) 6 i.val =
      algebraMap F G (tF i.val) := by
    rw [eqProd_map (algebraMap F G)]
    apply eqProd_congr
    · intro k hk; simp [hk]
    · intro _ _; rfl
  rw [hdec, hpair, heq_t]
  ring

theorem source_final_message {D : Geometry M F G} (hEmb : D.e = algebraMap F G)
    (hSlice : SliceContents) (hres : Reservation 64#usize)
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest}
    {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (layout : Layout M F G Bytes) (pay : Payment.Public)
    (src : Source H pub o b s ks r)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes)
    (coins : SourceCoins D H b s ks r log success leaves)
    {pre mid : List Bytes}
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    {v : LastValues} (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet D (Refine.history (pin3H H) (pin3Ks ks))
      (Online.attempt basisF D (v2Packing D)
        (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)
    CanonG v.f ∧
    D.e (a.w .finalBatch) = algebraMap F G (absF v.coin) ∧
    lastPoint D m a.w = (fun j => algebraMap F G (atCoin v.qs j)) ∧
    (Payment.Pin3.completeAir pay.toStatement D).finalEval (messages D layout a).final (lastPoint D m a.w) =
      absG v.f := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let att := Online.attempt basisF D (v2Packing D) t log success leaves
  let a := packet D t att
  have hbatch : D.e (a.w .finalBatch) = algebraMap F G (absF v.coin) := by
    change D.e (att.w .finalBatch) = _
    rw [hEmb, coins.finalBatch pre mid order fin v lrun]
  have hrounds : lastPoint D m a.w = fun j => algebraMap F G (atCoin v.qs j) := by
    funext j
    change D.e ((att.w .finalRounds : Fin 6 → F) j) = _
    rw [hEmb, coins.finalRounds pre mid order fin v lrun j]
  obtain ⟨_, _, _, _, _, _, hprod, _⟩ := lrun
  obtain ⟨buf, digits, sdata, view, table, _, _, _, heq_tab, has_sl, htry, hmap, hf_run, _⟩ := hprod
  obtain ⟨hlen_buf, hbuf_val, _⟩ := equality_tables_refines hres v.qs cqs heq_tab
  obtain ⟨s', es', hs'⟩ := hSlice buf
  rw [has_sl, Result.ok.injEq] at es'
  subst s'
  have hlen_s : sdata.len = 64#usize := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, hs'] using hlen_buf
  simp only [core.array.TryFromSharedArraySlice.try_from, hlen_s, ↓reduceDIte, Result.ok.injEq] at htry
  subst view
  simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at hmap
  subst table
  let tab : Array Quintic 64#usize := Array.from sdata.val (by rw [hs', hlen_buf]; rfl)
  have htab_val : ∀ i < 64, ∃ q, tab.val[i]? = some q ∧
      CanonF q ∧ absF q = eqProd (fun k => if h : k < 6 then atCoin v.qs ⟨k, h⟩ else 0) 6 i := by
    intro i hi
    obtain ⟨q, eq_q, cq, rq⟩ := hbuf_val i hi
    refine ⟨q, by simpa [tab, hs'] using eq_q, cq, ?_⟩
    rw [rq]
    apply eqProd_congr
    · intro k hk
      have hlt : k < v.qs.val.length := by rw [v.qs.property]; exact hk
      simp only [hk, ↓reduceDIte, atCoin, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    · intro _ _; rfl
  have hmsg_bytes : bytes r.msg.val = slice (bytes b.val) 10392 2560 := by
    have len := src.wire.1.1
    rw [bytes_length] at len
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, emsg, _⟩ := src.rel
    obtain ⟨s0, es0, _, hbytes0⟩ := region b 10392#usize 12952#usize 2560 (by simp) (by simp; omega)
    unfold sectionAt at emsg
    rw [emsg, Result.ok.injEq] at es0
    subst s0
    simpa [UScalar.ofNatCore_val_eq] using hbytes0
  have hmsg_ok : wordsOK (bytes r.msg.val) 2560 := by
    rw [hmsg_bytes]
    have h1 := src.wire.2.2
    have h2 := checked_window _ _ 60 2560 h1 (by decide)
    simpa [slice, List.drop_take, List.drop_drop, List.take_take] using h2
  obtain ⟨cf, hfeval⟩ := final_message_at_g_refines r.msg hmsg_ok _ (atCoin v.qs) htab_val hf_run
  have hbody34 : a.body .queries 0 = bytes r.msg.val := by
    have hb34 := boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok 34
      [] 2560 (by decide) rfl (by decide)
    change bodies t (script log) .queries 0 = slice (Pin3Wire.swapMagic (bytes b.val)) 10392 2560 at hb34
    rw [show a.body .queries 0 = bodies t (script log) .queries 0 from rfl, hb34,
      Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide), hmsg_bytes]
  refine ⟨cf, hbatch, hrounds, ?_⟩
  change Cube.evaluate 6 (Payload.decode (a.body .queries 0)) (lastPoint D m a.w) = absG v.f
  rw [hbody34, hrounds, hfeval]

#print axioms cube_evaluate_eq_sum
#print axioms digit_closure_refines
#print axioms eq_inner_run
#print axioms eq_outer_run
#print axioms equality_tables_refines
#print axioms final_msg_loop0_run
#print axioms final_msg_loop1_run
#print axioms final_message_at_g_refines
#print axioms source_final_message
end
end V2.Refine.OnlineProof
