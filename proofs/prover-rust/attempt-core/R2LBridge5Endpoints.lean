import R2LAttemptCEarlyWeights
import R2LAttemptCEarlyModelRows
import R2LAttemptCWeightExtra
import SourceRawFactorEvaluation

noncomputable section
namespace PTOP.R2L.C
open scoped BigOperators
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Canonicality of both coordinates of a two-endpoint array. -/
def EndpointCanonical (z : Array aspis_core.circle.SecureCirclePoint 2#usize) : Prop :=
  ∀ (i : Nat) (hi : i < 2),
    ValueCanonical (z.val[i]'(by simpa using hi)).x ∧
    ValueCanonical (z.val[i]'(by simpa using hi)).y

/-- Iterated circle x-doubling map `x ↦ 2 * x * x - 1`. -/
def circleDouble {F : Type*} [Ring F] : Nat → F → F
  | 0, x => x
  | n + 1, x =>
    let y := circleDouble n x
    2 * y * y - 1

theorem circleDouble_add {F : Type*} [Ring F] (a b : Nat) (x : F) :
    circleDouble (a + b) x = circleDouble b (circleDouble a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change circleDouble ((a + b) + 1) x = _
    dsimp only [circleDouble]
    rw [ih]

theorem circleDouble_one {F : Type*} [Ring F] (x : F) :
    circleDouble 1 x = 2 * x * x - 1 := rfl

theorem map_circleDouble {F G : Type*} [Ring F] [Ring G] (f : F ≃+* G) (n : Nat) (x : F) :
    f (circleDouble n x) = circleDouble n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [circleDouble, map_sub, map_mul, map_ofNat, map_one, ih]

/-- Native `weights.double` returns canonically and evaluates to `2 * x * x - 1`. -/
theorem weight_double_refines (x : K) (hx : CanonQM31 x) :
    ∃ out, weights.double x = ok out ∧ CanonQM31 out ∧
      absQM31 out = 2 * absQM31 x * absQM31 x - 1 := by
  obtain ⟨sq, hsq, csq, esq⟩ := qm31_mul_refines x x hx hx
  obtain ⟨tw, htw, ctw, etw⟩ := qm31_add_refines sq sq csq csq
  obtain ⟨out, hout, cout, eout⟩ := qm31_sub_refines tw aspis_core.field.QM31.ONE ctw qm31_one_canon
  refine ⟨out, ?_, cout, ?_⟩
  · simp only [weights.double, hsq, htw, hout, bind_ok]
  · rw [eout, etw, esq, absQM31_one]
    ring

/-- The four-entry factor block at digit `d ∈ {0..4}` for endpoint `(x, y)`. -/
def endpointFactorVal {F : Type*} [Ring F] (x y : F) (d b : Nat) : F :=
  if d = 0 then
    match b with
    | 0 => 1
    | 1 => y
    | 2 => x
    | _ => x * y
  else
    let xd := circleDouble (2 * d - 1) x
    let yd := circleDouble (2 * d) x
    match b with
    | 0 => 1
    | 1 => xd
    | 2 => yd
    | _ => xd * yd

/-- Loop invariant for `weights.Weights.new_loop1_loop0`: writes canonical
doubling factor blocks at `factors[3 + k][d]` for `start ≤ d < 5`, preserving
earlier digits `d < start` and all other rows `i ≠ 3 + k`. -/
theorem endpoint_inner_factors_spec (platform : PlatformWord64)
    (k start : Usize) (initial : ValueFactors) (x0 x : K)
    (hk : k.val < 2) (hstart_lo : 1 ≤ start.val) (hstart_hi : start.val ≤ 5)
    (cx : CanonQM31 x)
    (hx : absQM31 x = circleDouble (2 * start.val - 1) (absQM31 x0)) :
    ∃ out, weights.Weights.new_loop1_loop0 { start := start, «end» := 5#usize } initial k x = ok out ∧
      (∀ i, i < 5 → i ≠ 3 + k.val → out.val[i]! = initial.val[i]!) ∧
      (∀ d, d < start.val → out.val[3 + k.val]!.val[d]! = initial.val[3 + k.val]!.val[d]!) ∧
      (∀ d b, start.val ≤ d → d < 5 → b < 4 →
        CanonQM31 out.val[3 + k.val]!.val[d]!.val[b]! ∧
        absQM31 out.val[3 + k.val]!.val[d]!.val[b]! =
          endpointFactorVal (absQM31 x0) (absQM31 x0) d b) := by
  let Inv : core.ops.range.Range Usize × ValueFactors × K → Prop := fun s =>
    s.1.«end» = 5#usize ∧ start.val ≤ s.1.start.val ∧ s.1.start.val ≤ 5 ∧
    CanonQM31 s.2.2 ∧
    absQM31 s.2.2 = circleDouble (2 * s.1.start.val - 1) (absQM31 x0) ∧
    (∀ i, i < 5 → i ≠ 3 + k.val → s.2.1.val[i]! = initial.val[i]!) ∧
    (∀ d, d < start.val → s.2.1.val[3 + k.val]!.val[d]! = initial.val[3 + k.val]!.val[d]!) ∧
    (∀ d b, start.val ≤ d → d < s.1.start.val → b < 4 →
      CanonQM31 s.2.1.val[3 + k.val]!.val[d]!.val[b]! ∧
      absQM31 s.2.1.val[3 + k.val]!.val[d]!.val[b]! =
        endpointFactorVal (absQM31 x0) (absQM31 x0) d b)
  let Post : ValueFactors → Prop := fun out =>
    (∀ i, i < 5 → i ≠ 3 + k.val → out.val[i]! = initial.val[i]!) ∧
    (∀ d, d < start.val → out.val[3 + k.val]!.val[d]! = initial.val[3 + k.val]!.val[d]!) ∧
    (∀ d b, start.val ≤ d → d < 5 → b < 4 →
      CanonQM31 out.val[3 + k.val]!.val[d]!.val[b]! ∧
      absQM31 out.val[3 + k.val]!.val[d]!.val[b]! =
        endpointFactorVal (absQM31 x0) (absQM31 x0) d b)
  have step : ∀ s, Inv s → ∃ cf,
      weights.Weights.new_loop1_loop0.body k s.1 s.2.1 s.2.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 5 - t.1.start.val < 5 - s.1.start.val
      | .done out => Post out := by
    rintro ⟨⟨d, stop⟩, factors, v⟩ ⟨hstop, hd_lo, hd_hi, cv, hv, hother, hprev, hdone⟩
    dsimp only at hstop hd_lo hd_hi cv hv hother hprev hdone
    subst stop
    by_cases hit : d.val < 5
    · obtain ⟨next, hnext, hrange⟩ := range_next_small platform d 5#usize (by scalar_tac) (by scalar_tac)
      obtain ⟨y, hy, cy, ey⟩ := weight_double_refines v cv
      obtain ⟨q, hq, cq, eq⟩ := qm31_mul_refines v y cv cy
      obtain ⟨v1, hv1, cv1, ev1⟩ := weight_double_refines y cy
      let idx := Usize.wrapping_add 3#usize k
      have hidx : idx.val = 3 + k.val := by
        simpa only [idx, show (3#usize).val = 3 from rfl] using add_val platform 3#usize k (by scalar_tac)
      have hfac := index_bang factors idx (by simp; omega)
      let block : Array K 4#usize := Array.make 4#usize [aspis_core.field.QM31.ONE, v, y, q]
      have hupdate := array_update factors.val[idx.val]! d block (by simp; exact hit)
      let factors1 := factors.set idx ((factors.val[idx.val]!).set d block)
      have hbody : weights.Weights.new_loop1_loop0.body k { start := d, «end» := 5#usize } factors v =
          ok (.cont ({ start := next, «end» := 5#usize }, factors1, v1)) := by
        dsimp only [idx] at hfac
        dsimp only [block, idx] at hupdate
        simp only [weights.Weights.new_loop1_loop0.body, hrange, bind_ok, uncurry_apply_pair,
          hy, hq, lift, Array.index_mut_usize, hfac, bind_tc_ok, hupdate, hv1]
        rfl
      have hset_row : ∀ i, i < 5 → factors1.val[i]! =
          if i = 3 + k.val then (factors.val[3 + k.val]!).set d block else factors.val[i]! := by
        intro i hi
        have hlen : factors1.val.length = 5 := by simp [factors1]
        rw [getElem!_pos factors1.val i (by omega)]
        simp only [factors1, Array.set_val_eq, List.getElem_set, hidx]
        by_cases heq : 3 + k.val = i
        · subst heq; simp only [ite_true]
        · have hne : i ≠ 3 + k.val := Ne.symm heq
          simp only [heq, hne, ite_false]
          exact (getElem!_pos factors.val i (by simp; omega)).symm
      have hset_d : ∀ d', d' < 5 → ((factors.val[3 + k.val]!).set d block).val[d']! =
          if d' = d.val then block else factors.val[3 + k.val]!.val[d']! := by
        intro d' hd'
        have hlen : ((factors.val[3 + k.val]!).set d block).val.length = 5 := by simp
        rw [getElem!_pos _ d' (by omega)]
        simp only [Array.set_val_eq, List.getElem_set]
        by_cases heq : d.val = d'
        · subst heq; simp only [ite_true]
        · have hne : d' ≠ d.val := Ne.symm heq
          simp only [heq, hne, ite_false]
          exact (getElem!_pos (factors.val[3 + k.val]!).val d' (by simp; omega)).symm
      have hnext_val : next.val = d.val + 1 := by omega
      have ey' : absQM31 y = circleDouble (2 * d.val) (absQM31 x0) := by
        have h2d : 2 * d.val = (2 * d.val - 1) + 1 := by omega
        rw [ey, hv, h2d]; rfl
      have ev1' : absQM31 v1 = circleDouble (2 * next.val - 1) (absQM31 x0) := by
        have h2n : 2 * next.val - 1 = 2 * d.val + 1 := by omega
        rw [ev1, ey', h2n]; rfl
      refine ⟨.cont ({ start := next, «end» := 5#usize }, factors1, v1), hbody, ?_, by dsimp only; omega⟩
      refine ⟨rfl, by dsimp only; omega, by dsimp only; omega, cv1, ev1', ?_, ?_, ?_⟩
      · intro i hi hne
        rw [hset_row i hi, if_neg hne]
        exact hother i hi hne
      · intro d' hd'
        rw [hset_row (3 + k.val) (by omega), if_pos rfl, hset_d d' (by omega),
          if_neg (by omega)]
        exact hprev d' hd'
      · intro d' b hd'_lo hd'_hi hb
        dsimp only at hd'_hi
        rw [hset_row (3 + k.val) (by omega), if_pos rfl, hset_d d' (by omega)]
        by_cases heq : d' = d.val
        · subst heq
          rw [if_pos rfl]
          have hd0 : d.val ≠ 0 := by omega
          have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact ⟨qm31_one_canon, by simp [block, endpointFactorVal, hd0, absQM31_one]⟩
          · exact ⟨cv, by simp [block, endpointFactorVal, hd0, hv]⟩
          · exact ⟨cy, by simp [block, endpointFactorVal, hd0, ey']⟩
          · exact ⟨cq, by simp [block, endpointFactorVal, hd0, eq, hv, ey']⟩
        · rw [if_neg heq]
          exact hdone d' b hd'_lo (by omega) hb
    · have hnot : ¬ d < 5#usize := by scalar_tac
      have hrange := range_next_done d 5#usize hnot
      have hd5 : d.val = 5 := by omega
      refine ⟨.done factors, by simp only [weights.Weights.new_loop1_loop0.body,
        hrange, bind_ok, uncurry_apply_pair], ?_⟩
      exact ⟨hother, hprev, fun d' b h1 h2 hb => hdone d' b h1 (by omega) hb⟩
  obtain ⟨out, hloop, hpost⟩ := loop_total
    (fun s : core.ops.range.Range Usize × ValueFactors × K =>
      weights.Weights.new_loop1_loop0.body k s.1 s.2.1 s.2.2)
    Inv (fun s => 5 - s.1.start.val) Post
    (fun s h => by
      obtain ⟨cf, hc, hv⟩ := step s h
      refine ⟨cf, hc, ?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv)
    ({ start := start, «end» := 5#usize }, initial, x)
    ⟨rfl, le_rfl, hstart_hi, cx, hx, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ h1 h2 _ => by dsimp only at h2; omega⟩
  exact ⟨out, hloop, hpost⟩

/-- Loop invariant for `weights.Weights.new_loop1`: installs canonical endpoint
factor tables at `factors[3]` and `factors[4]` for `z[0]` and `z[1]`. -/
theorem endpoint_outer_factors_spec (platform : PlatformWord64)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (initial : ValueFactors) (cz : EndpointCanonical z) :
    ∃ out, weights.Weights.new_loop1 { start := 0#usize, «end» := 2#usize } z initial = ok out ∧
      (∀ k : Nat, (hk : k < 2) → ∀ d b, d < 5 → b < 4 →
        CanonQM31 out.val[3 + k]!.val[d]!.val[b]! ∧
        absQM31 out.val[3 + k]!.val[d]!.val[b]! =
          endpointFactorVal
            (absQM31 (z.val[k]'(by simpa using hk)).x)
            (absQM31 (z.val[k]'(by simpa using hk)).y) d b) := by
  let Inv : core.ops.range.Range Usize × ValueFactors → Prop := fun s =>
    s.1.«end» = 2#usize ∧ s.1.start.val ≤ 2 ∧
    ∀ k : Nat, (hk : k < 2) → k < s.1.start.val → ∀ d b, d < 5 → b < 4 →
      CanonQM31 s.2.val[3 + k]!.val[d]!.val[b]! ∧
      absQM31 s.2.val[3 + k]!.val[d]!.val[b]! =
        endpointFactorVal
          (absQM31 (z.val[k]'(by simpa using hk)).x)
          (absQM31 (z.val[k]'(by simpa using hk)).y) d b
  let Post : ValueFactors → Prop := fun out =>
    ∀ k : Nat, (hk : k < 2) → ∀ d b, d < 5 → b < 4 →
      CanonQM31 out.val[3 + k]!.val[d]!.val[b]! ∧
      absQM31 out.val[3 + k]!.val[d]!.val[b]! =
        endpointFactorVal
          (absQM31 (z.val[k]'(by simpa using hk)).x)
          (absQM31 (z.val[k]'(by simpa using hk)).y) d b
  have step : ∀ s, Inv s → ∃ cf,
      weights.Weights.new_loop1.body z s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 2 - t.1.start.val < 2 - s.1.start.val
      | .done out => Post out := by
    rintro ⟨⟨k, stop⟩, factors⟩ ⟨hstop, hk, hdone⟩
    dsimp only at hstop hk hdone
    subst stop
    by_cases hit : k.val < 2
    · obtain ⟨next, hnext, hrange⟩ := range_next_small platform k 2#usize (by scalar_tac) (by scalar_tac)
      let point := z.val[k.val]'(by simpa using hit)
      have hz : Array.index_usize z k = ok point := array_index z k (by simpa using hit)
      have cx : CanonQM31 point.x := (cz k.val hit).1
      have cy : CanonQM31 point.y := (cz k.val hit).2
      obtain ⟨q, hq, cq, eq⟩ := qm31_mul_refines point.x point.y cx cy
      obtain ⟨x1, hx1, cx1, ex1⟩ := weight_double_refines point.x cx
      let idx := Usize.wrapping_add 3#usize k
      have hidx : idx.val = 3 + k.val := by
        simpa only [idx, show (3#usize).val = 3 from rfl] using add_val platform 3#usize k (by scalar_tac)
      have hfac := index_bang factors idx (by simp; omega)
      let block0 : Array K 4#usize := Array.make 4#usize [aspis_core.field.QM31.ONE, point.y, point.x, q]
      have hupdate := array_update factors.val[idx.val]! 0#usize block0 (by simp)
      let factors0 := factors.set idx ((factors.val[idx.val]!).set 0#usize block0)
      obtain ⟨factors1, hinner, hother, hprev0, hrest⟩ :=
        endpoint_inner_factors_spec platform k 1#usize factors0 point.x x1 hit
          (by change 1 ≤ 1; omega) (by change 1 ≤ 5; omega) cx1
          (by change absQM31 x1 = circleDouble (2 * 1 - 1) (absQM31 point.x); exact ex1)
      have hbody : weights.Weights.new_loop1.body z { start := k, «end» := 2#usize } factors =
          ok (.cont ({ start := next, «end» := 2#usize }, factors1)) := by
        dsimp only [idx] at hfac
        dsimp only [block0, idx] at hupdate
        dsimp only [factors0, block0, idx] at hinner
        simp only [weights.Weights.new_loop1.body, hrange, bind_ok, uncurry_apply_pair,
          hz, hq, lift, Array.index_mut_usize, hfac, bind_tc_ok, hupdate, hx1, hinner]
      have hset0 : ∀ i, i < 5 → factors0.val[i]! =
          if i = 3 + k.val then (factors.val[3 + k.val]!).set 0#usize block0 else factors.val[i]! := by
        intro i hi
        have hlen : factors0.val.length = 5 := by simp [factors0]
        rw [getElem!_pos factors0.val i (by omega)]
        simp only [factors0, Array.set_val_eq, List.getElem_set, hidx]
        by_cases heq : 3 + k.val = i
        · subst heq; simp only [ite_true]
        · have hne : i ≠ 3 + k.val := Ne.symm heq
          simp only [heq, hne, ite_false]
          exact (getElem!_pos factors.val i (by simp; omega)).symm
      refine ⟨.cont ({ start := next, «end» := 2#usize }, factors1), hbody, ?_, by dsimp only; omega⟩
      refine ⟨rfl, by dsimp only; omega, ?_⟩
      intro j hj2 hj d b hd hb
      dsimp only at hj
      by_cases heq : j = k.val
      · subst heq
        by_cases hd0 : d = 0
        · subst hd0
          rw [hprev0 0 (by decide), hset0 (3 + k.val) (by omega), if_pos rfl]
          have hb0 : ((factors.val[3 + k.val]!).set 0#usize block0).val[0]! = block0 := by
            rw [getElem!_pos _ 0 (by simp)]
            simp [Array.set_val_eq]
          rw [hb0]
          have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact ⟨qm31_one_canon, by simp [block0, endpointFactorVal, absQM31_one]⟩
          · exact ⟨cy, by simp [block0, endpointFactorVal, point]⟩
          · exact ⟨cx, by simp [block0, endpointFactorVal, point]⟩
          · exact ⟨cq, by simp [block0, endpointFactorVal, eq, point]⟩
        · have h := hrest d b (by change 1 ≤ d; omega) hd hb
          simpa only [endpointFactorVal, hd0, ite_false] using h
      · rw [hother (3 + j) (by omega) (by omega), hset0 (3 + j) (by omega), if_neg (by omega)]
        exact hdone j hj2 (by omega) d b hd hb
    · have hnot : ¬ k < 2#usize := by scalar_tac
      have hrange := range_next_done k 2#usize hnot
      have hk2 : k.val = 2 := by omega
      refine ⟨.done factors, by simp only [weights.Weights.new_loop1.body,
        hrange, bind_ok, uncurry_apply_pair], ?_⟩
      intro j hj d b hd hb
      exact hdone j hj (by omega) d b hd hb
  obtain ⟨out, hloop, hpost⟩ := loop_total
    (fun s : core.ops.range.Range Usize × ValueFactors =>
      weights.Weights.new_loop1.body z s.1 s.2)
    Inv (fun s => 2 - s.1.start.val) Post
    (fun s h => by
      obtain ⟨cf, hc, hv⟩ := step s h
      refine ⟨cf, hc, ?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv)
    ({ start := 0#usize, «end» := 2#usize }, initial)
    ⟨rfl, by change 0 ≤ 2; omega, fun _ _ h _ _ _ _ => by change _ < 0 at h; omega⟩
  exact ⟨out, hloop, hpost⟩

/-- `lineBasis` on `m < 2^(2*n)` equals the `n`-step base-4 product of doubled coordinates. -/
theorem lineBasis_eq_prod_quad {F : Type*} [Field F] (n : Nat) :
    ∀ (m : Nat) (x : F), m < 4 ^ n →
      PTOP.ProtocolRecords.lineBasis m x =
        ∏ d ∈ Finset.range n,
          (match m / 4 ^ d % 4 with
           | 0 => (1 : F)
           | 1 => circleDouble (2 * d) x
           | 2 => circleDouble (2 * d + 1) x
           | _ => circleDouble (2 * d) x * circleDouble (2 * d + 1) x) := by
  induction n with
  | zero =>
    intro m x hm
    have hm0 : m = 0 := by omega
    subst hm0
    unfold PTOP.ProtocolRecords.lineBasis
    simp
  | succ n ih =>
    intro m x hm
    rw [Finset.prod_range_succ']
    have hdiv_lt : m / 4 < 4 ^ n := by
      have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
      omega
    have hshift : ∀ d, m / 4 ^ (d + 1) % 4 = (m / 4) / 4 ^ d % 4 := by
      intro d
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hstep : ∀ d,
        circleDouble (2 * (d + 1)) x = circleDouble (2 * d) (circleDouble 2 x) ∧
        circleDouble (2 * (d + 1) + 1) x = circleDouble (2 * d + 1) (circleDouble 2 x) := by
      intro d
      constructor
      · rw [show 2 * (d + 1) = 2 + 2 * d by omega, circleDouble_add]
      · rw [show 2 * (d + 1) + 1 = 2 + (2 * d + 1) by omega, circleDouble_add]
    have hprod_eq :
        (∏ d ∈ Finset.range n,
          (match m / 4 ^ (d + 1) % 4 with
           | 0 => (1 : F)
           | 1 => circleDouble (2 * (d + 1)) x
           | 2 => circleDouble (2 * (d + 1) + 1) x
           | _ => circleDouble (2 * (d + 1)) x * circleDouble (2 * (d + 1) + 1) x)) =
        PTOP.ProtocolRecords.lineBasis (m / 4) (circleDouble 2 x) := by
      rw [ih (m / 4) (circleDouble 2 x) hdiv_lt]
      apply Finset.prod_congr rfl
      intro d _
      rw [hshift d, (hstep d).1, (hstep d).2]
    rw [hprod_eq]
    have hc2 : circleDouble 2 x = 2 * (2 * x * x - 1) * (2 * x * x - 1) - 1 := rfl
    rw [hc2]
    simp only [pow_zero, Nat.div_one, Nat.mul_zero, Nat.zero_add, circleDouble, circleDouble_one]
    have hzero : ∀ t : F, PTOP.ProtocolRecords.lineBasis 0 t = 1 := fun t => by
      unfold PTOP.ProtocolRecords.lineBasis; simp
    have h1 : PTOP.ProtocolRecords.lineBasis m x =
        (if m % 2 = 0 then 1 else x) *
          PTOP.ProtocolRecords.lineBasis (m / 2) (2 * x * x - 1) := by
      by_cases hm0 : m = 0
      · subst hm0
        rw [hzero, hzero]
        simp
      · conv_lhs => rw [PTOP.ProtocolRecords.lineBasis.eq_1]
        simp only [hm0, ite_false]
    have h2 : PTOP.ProtocolRecords.lineBasis (m / 2) (2 * x * x - 1) =
        (if (m / 2) % 2 = 0 then 1 else 2 * x * x - 1) *
          PTOP.ProtocolRecords.lineBasis (m / 4) (2 * (2 * x * x - 1) * (2 * x * x - 1) - 1) := by
      have hdiv2 : (m / 2) / 2 = m / 4 := by rw [Nat.div_div_eq_div_mul]
      by_cases h0 : m / 2 = 0
      · have h4 : m / 4 = 0 := by omega
        rw [h0, h4, hzero, hzero]
        simp
      · conv_lhs => rw [PTOP.ProtocolRecords.lineBasis.eq_1]
        simp only [h0, ite_false, hdiv2]
    rw [h1, h2]
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have ha : m % 2 = 0 := by omega
      have hb : (m / 2) % 2 = 0 := by omega
      rw [h, ha, hb]; simp
    · have ha : m % 2 = 1 := by omega
      have hb : (m / 2) % 2 = 0 := by omega
      rw [h, ha, hb]; simp; ring
    · have ha : m % 2 = 0 := by omega
      have hb : (m / 2) % 2 = 1 := by omega
      rw [h, ha, hb]; simp; ring
    · have ha : m % 2 = 1 := by omega
      have hb : (m / 2) % 2 = 1 := by omega
      rw [h, ha, hb]; simp; ring

/-- Circle evaluation on a unit coefficient vector equals the 5-digit factor product. -/
theorem circleEval_unit_eq_prod {F : Type*} [Field F]
    (x y : F) (j : Fin 1024) :
    PTOP.ProtocolRecords.circleEval (n := 256) (Pi.single (M := fun _ : Fin (4 * 256) => F) j (1 : F)) x y =
      ∏ d ∈ Finset.range 5, endpointFactorVal x y d (j.val / 4 ^ d % 4) := by
  have hchan : ∀ s : Fin 4,
      PTOP.ProtocolRecords.circleChannels (n := 256) (Pi.single (M := fun _ : Fin (4 * 256) => F) j (1 : F)) x s =
        if s.val = j.val % 4 then
          PTOP.ProtocolRecords.lineBasis (j.val / 4) (2 * x * x - 1)
        else 0 := by
    intro s
    unfold PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
    have hwire : ∀ d : Fin 256,
        Pi.single (M := fun _ : Fin (4 * 256) => F) j (1 : F) (PTOP.ProtocolRecords.wire d s) =
          if d = ⟨j.val / 4, by omega⟩ ∧ s.val = j.val % 4 then 1 else 0 := by
      intro d
      rw [Pi.single_apply]
      by_cases h : PTOP.ProtocolRecords.wire d s = j
      · have hv : 4 * d.val + s.val = j.val := by
          have := congrArg Fin.val h
          simpa only [PTOP.ProtocolRecords.wire] using this
        have hd : d = ⟨j.val / 4, by have := j.isLt; omega⟩ := by
          apply Fin.ext
          change d.val = j.val / 4
          rw [← hv]
          have hs := s.isLt
          omega
        have hs : s.val = j.val % 4 := by
          rw [← hv]
          have hs := s.isLt
          omega
        rw [if_pos h, if_pos ⟨hd, hs⟩]
      · have hnot : ¬ (d = ⟨j.val / 4, by omega⟩ ∧ s.val = j.val % 4) := by
          rintro ⟨hd, hs⟩
          apply h
          apply Fin.ext
          simp only [PTOP.ProtocolRecords.wire, hd, hs]
          omega
        rw [if_neg h, if_neg hnot]
    simp_rw [hwire]
    by_cases hs : s.val = j.val % 4
    · simp [hs]
    · simp [hs]
  rw [PTOP.ProtocolRecords.circleEval]
  simp_rw [hchan]
  rw [Finset.prod_range_succ']
  have htail :
      (∏ d ∈ Finset.range 4, endpointFactorVal x y (d + 1) (j.val / 4 ^ (d + 1) % 4)) =
        PTOP.ProtocolRecords.lineBasis (j.val / 4) (2 * x * x - 1) := by
    rw [lineBasis_eq_prod_quad 4 (j.val / 4) (2 * x * x - 1) (by omega)]
    apply Finset.prod_congr rfl
    intro d _
    have hdiv : j.val / 4 ^ (d + 1) % 4 = (j.val / 4) / 4 ^ d % 4 := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hc1 : circleDouble (2 * (d + 1) - 1) x = circleDouble (2 * d) (2 * x * x - 1) := by
      rw [show 2 * (d + 1) - 1 = 1 + 2 * d by omega, circleDouble_add, circleDouble_one]
    have hc2 : circleDouble (2 * (d + 1)) x = circleDouble (2 * d + 1) (2 * x * x - 1) := by
      rw [show 2 * (d + 1) = 1 + (2 * d + 1) by omega, circleDouble_add, circleDouble_one]
    simp only [endpointFactorVal, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      hdiv, hc1, hc2]
  rw [htail]
  simp only [pow_zero, Nat.div_one, endpointFactorVal, ite_true]
  have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h] <;> ring

/-- For a constructed `Weights` record on canonical `alpha` and `z`, the endpoint
kinds `kind = 5` and `kind = 6` return canonically and decode to `circleEval`
at `z[0]` and `z[1]`. -/
theorem endpoint_weights_raw_eval (platform : PlatformWord64)
    (variant : transport.Variant)
    (alpha : Array K 10#usize) (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (w : weights.Weights)
    (ca : ValuePointCanonical alpha) (cz : EndpointCanonical z)
    (hw : weights.Weights.new variant alpha z = ok (.Ok w))
    (k : Fin 2) (j : Usize) (hj : j.val < 1024) :
    ∃ out, weights.Weights.raw w (Usize.ofNatCore (5 + k.val) (by scalar_tac)) j = ok out ∧
      CanonQM31 out ∧
      iota (absQM31 out) =
        PTOP.ProtocolRecords.circleEval (n := 256)
          (Pi.single (⟨j.val, hj⟩ : Fin 1024) (1 : FieldInstance54.QM31))
          (iota (absQM31 (z.val[k.val]'(by simpa using k.isLt)).x))
          (iota (absQM31 (z.val[k.val]'(by simpa using k.isLt)).y)) := by
  obtain ⟨points, hpoints, cp⟩ := statement_points_canonical platform PVSim.SourceGuard.D
    concrete_qm31_add concrete_qm31_mul alpha ca
  let initial : ValueFactors := Array.repeat 5#usize (Array.repeat 5#usize
    (Array.repeat 4#usize aspis_core.field.QM31.ZERO))
  obtain ⟨semantic, hsemantic, _⟩ := constructor_semantic_factors platform PVSim.SourceGuard.D
    concrete_qm31_mul points initial cp
  obtain ⟨final, hfinal, hfacs⟩ := endpoint_outer_factors_spec platform z semantic cz
  have h8 := index_bang alpha 8#usize (by simp)
  have h9 := index_bang alpha 9#usize (by simp)
  simp only [show (8#usize).val = 8 from rfl] at h8
  simp only [show (9#usize).val = 9 from rfl] at h9
  have hnew : weights.Weights.new variant alpha z =
      ok (.Ok { variant := variant, factors := final, points := points,
                extra := Array.make 2#usize [alpha.val[8]!, alpha.val[9]!] }) := by
    simp only [weights.Weights.new, hpoints, bind_ok, h8, h9, hsemantic, hfinal,
      weights.Weights.box_from_parts, initial]
  rw [hnew, Result.ok.injEq, core.result.Result.Ok.injEq] at hw
  subst hw
  let kind : Usize := Usize.ofNatCore (5 + k.val) (by scalar_tac)
  have hkind_val : kind.val = 5 + k.val := by simp [kind]
  have hraw_eq : weights.Weights.raw
      { variant := variant, factors := final, points := points,
        extra := Array.make 2#usize [alpha.val[8]!, alpha.val[9]!] } kind j =
      weights.raw_factor_product final.val[3 + k.val]! j := by
    have hidx : Usize.wrapping_sub kind 2#usize = Usize.ofNatCore (3 + k.val) (by scalar_tac) := by
      apply UScalar.eq_of_val_eq
      have hsub : (Usize.wrapping_sub kind 2#usize).val = kind.val - 2 := by
        have := BitVec.toNat_sub_of_le (x := kind.bv) (y := (2#usize).bv)
          (by rw [BitVec.le_def]; change 2 ≤ kind.val; omega)
        simpa only [Usize.wrapping_sub, UScalar.wrapping_sub, UScalar.val,
          show (2#usize).bv.toNat = 2 from rfl] using this
      rw [hsub, hkind_val, Usize.ofNatCore_val_eq]
      omega
    have hget : Array.index_usize final (Usize.ofNatCore (3 + k.val) (by scalar_tac)) =
        ok final.val[3 + k.val]! := by
      have h := index_bang final (Usize.ofNatCore (3 + k.val) (by scalar_tac)) (by simp; omega)
      simpa only [Usize.ofNatCore_val_eq] using h
    have hk_cases : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk_cases with h0 | h1
    · have hk5 : kind = 5#usize := UScalar.eq_of_val_eq (by rw [hkind_val, h0]; rfl)
      rw [hk5]
      unfold weights.Weights.raw
      simp only [show (5#usize).val = 5 from rfl, show (1#usize ≤ 5#usize) from by scalar_tac,
        show ¬ (5#usize ≤ 3#usize) from by scalar_tac, show ¬ (5#usize < 4#usize) from by scalar_tac,
        ite_true, ite_false, bind_ok]
      have hsub5 : Usize.wrapping_sub 5#usize 2#usize = Usize.ofNatCore (3 + k.val) (by scalar_tac) := by
        rw [← hk5]; exact hidx
      rw [hsub5, hget, bind_ok]
    · have hk6 : kind = 6#usize := UScalar.eq_of_val_eq (by rw [hkind_val, h1]; rfl)
      rw [hk6]
      unfold weights.Weights.raw
      simp only [show (6#usize).val = 6 from rfl, show (1#usize ≤ 6#usize) from by scalar_tac,
        show ¬ (6#usize ≤ 3#usize) from by scalar_tac, show ¬ (6#usize < 4#usize) from by scalar_tac,
        ite_true, ite_false, bind_ok]
      have hsub6 : Usize.wrapping_sub 6#usize 2#usize = Usize.ofNatCore (3 + k.val) (by scalar_tac) := by
        rw [← hk6]; exact hidx
      rw [hsub6, hget, bind_ok]
  obtain ⟨out, hout, cout, eout⟩ := raw_factor_product_evaluation platform ValueCanonical
    PVSim.SourceGuard.D concrete_qm31_mul final.val[3 + k.val]! j
    value_one_canonical concrete_D_one (fun d b hd hb => (hfacs k.val k.isLt d b hd hb).1)
  refine ⟨out, by rw [hraw_eq]; exact hout, cout, ?_⟩
  rw [circleEval_unit_eq_prod]
  change iota (PVSim.SourceGuard.D out) = _
  rw [eout, map_prod]
  apply Finset.prod_congr rfl
  intro d hd
  have hd5 : d < 5 := Finset.mem_range.mp hd
  have hb4 : j.val / 4 ^ d % 4 < 4 := Nat.mod_lt _ (by decide)
  have hval := (hfacs k.val k.isLt d (j.val / 4 ^ d % 4) hd5 hb4).2
  change iota (absQM31 _) = _
  rw [hval]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [endpointFactorVal, ite_true]
    have hcases : j.val / 4 ^ 0 % 4 = 0 ∨ j.val / 4 ^ 0 % 4 = 1 ∨
        j.val / 4 ^ 0 % 4 = 2 ∨ j.val / 4 ^ 0 % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;> simp [map_one, map_mul]
  · simp only [endpointFactorVal, hd0, ite_false]
    have hcases : j.val / 4 ^ d % 4 = 0 ∨ j.val / 4 ^ d % 4 = 1 ∨
        j.val / 4 ^ d % 4 = 2 ∨ j.val / 4 ^ d % 4 = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;>
      simp [map_one, map_mul, map_circleDouble]

#print axioms weight_double_refines
#print axioms endpoint_inner_factors_spec
#print axioms endpoint_outer_factors_spec
#print axioms lineBasis_eq_prod_quad
#print axioms circleEval_unit_eq_prod
#print axioms endpoint_weights_raw_eval
end PTOP.R2L.C
end
