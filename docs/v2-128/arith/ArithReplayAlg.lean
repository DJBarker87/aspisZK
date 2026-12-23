import ArithOpeningLog
import ArithCertTrace
import ReplayGeo
import ReplayJoint
import ReplayLine
import ReplayInject

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Concrete V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign.Seeded
open V2.Coupling.Fifteen.Arith.Replay
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest
  c1Col32 c2Col10 foldedCol10 certSumcheckTrace

private theorem zk3_mul_eq' (a b : M × M) :
    V2.ZK3.Honest.Trial.Domain.mul a b = V2.ZK.Honest.Trial.Domain.mul a b := rfl

private theorem zk3_power_eq' (n : ℕ) :
    V2.ZK3.Honest.Trial.Domain.power n = V2.ZK.Honest.Trial.Domain.power n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [V2.ZK3.Honest.Trial.Domain.power, V2.ZK.Honest.Trial.Domain.power, ih, zk3_mul_eq']
    rfl

theorem zk3_factored_eq' (u : ℕ) :
    V2.ZK3.Honest.Trial.Domain.factored u = V2.ZK.Honest.Trial.Domain.factored u := by
  unfold V2.ZK3.Honest.Trial.Domain.factored V2.ZK.Honest.Trial.Domain.factored
  simp only [zk3_mul_eq', zk3_power_eq']
  rfl

theorem zk3_node_eq' (i : Line₁) :
    V2.ZK3.Honest.Trial.Domain.node i = V2.ZK.Honest.Trial.Domain.node i := by
  unfold V2.ZK3.Honest.Trial.Domain.node V2.ZK.Honest.Trial.Domain.node
  rw [zk3_factored_eq']

/-! ### 1. Symbolic `Concrete.line` splitting and `replayNode` agreement -/

theorem line_zero {K : Type} [Field K] (x : K) (j : ℕ) :
    Concrete.line x j 0 = 1 := by
  simp [Concrete.line]

theorem line_succ_div2 {K : Type} [Field K] (x : K) (j b : ℕ) :
    Concrete.line x j (b + 1) =
      (if j.testBit 0 then x else 1) * Concrete.line (2 * x ^ 2 - 1) (j / 2) b := by
  unfold Concrete.line
  rw [Finset.prod_range_succ']
  simp only [Function.iterate_zero, id_eq, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Function.iterate_succ_apply, Nat.testBit_succ]

theorem line_split_four {K : Type} [Field K] (x : K) (m : ℕ) (r : Fin 4) :
    Concrete.line x (4 * m + r.val) 8 =
      (match r.val with
        | 0 => 1
        | 1 => x
        | 2 => 2 * x ^ 2 - 1
        | _ => x * (2 * x ^ 2 - 1)) *
      Concrete.line (2 * (2 * x ^ 2 - 1) ^ 2 - 1) m 6 := by
  rw [line_succ_div2 x (4 * m + r.val) 7, line_succ_div2 (2 * x ^ 2 - 1) ((4 * m + r.val) / 2) 6]
  have hdiv2 : (4 * m + r.val) / 2 = 2 * m + r.val / 2 := by omega
  have hdiv4 : ((4 * m + r.val) / 2) / 2 = m := by omega
  rw [hdiv4]
  have hb0 : (4 * m + r.val).testBit 0 = decide (r.val % 2 = 1) := by
    rw [Nat.testBit_zero]; simp [show (4 * m + r.val) % 2 = r.val % 2 by omega]
  have hb1 : ((4 * m + r.val) / 2).testBit 0 = decide (r.val / 2 = 1) := by
    rw [hdiv2, Nat.testBit_zero]; simp [show (2 * m + r.val / 2) % 2 = r.val / 2 by omega]
  rw [hb0, hb1]
  fin_cases r <;> (simp; try ring)

theorem replayLineZ_eq_lineZ (li : Line₁) :
    replayLineZ (Exchange.line li).val = V2.Sound.Geom.lineZ li.1 := by
  have hq : (Exchange.line li).val / 4 * 4 = (Exchange.line (li.1, 0)).val := by
    simp [Exchange.line, finProdFinEquiv]; omega
  unfold replayLineZ V2.Sound.Geom.lineZ V2.Sound.Geom.lineX
  rw [hq, V2.Sound.Geom.yNode_eq_domain_node, ← zk3_node_eq']
  rfl

theorem replayNode_eq_zNode (li : Line₁) :
    replayNode (Exchange.line li).val = V2.Sound.Geom.zNode li.1 := by
  unfold replayNode V2.Sound.Geom.zNode
  rw [replayLineZ_eq_lineZ]

theorem line_node_4m_eq_replayNode (li : Line₁) (m : ℕ) :
    Concrete.line (Trial.Domain.node li) (4 * m) 8 =
      Concrete.line (replayNode (Exchange.line li).val) m 6 := by
  have h := line_split_four (Trial.Domain.node li) m 0
  simp only [Fin.val_zero, Nat.add_zero, one_mul] at h
  rw [h, replayNode_eq_zNode, zk3_node_eq' li, ← V2.Sound.Geom.yNode_eq_domain_node li]
  have hphi := V2.Sound.Geom.phi_eval_yNode li.1 li.2
  have hring : 2 * (2 * V2.Sound.Geom.yNode li ^ 2 - 1) ^ 2 - 1 =
      8 * (V2.Sound.Geom.yNode (li.1, li.2)) ^ 4 - 8 * (V2.Sound.Geom.yNode (li.1, li.2)) ^ 2 + 1 := by
    cases li; ring
  rw [hring, hphi]

/-! ### 2. Circle 4-to-1 and Line 4-to-1 algebraic inversion identities -/

def circleChannel (li : Line₁) (batch : Fin 1024 → G) (k : Fin 4) : G :=
  ∑ j : Fin 256, batch ⟨4 * j.val + k.val, by omega⟩ *
    algebraMap M G (Concrete.line (Trial.Domain.node li) j.val 8)

def circleLaneEval (li : Line₁) (batch : Fin 1024 → G) (l : Lane) : G :=
  let pt := Trial.Domain.factored (Exchange.line li).val
  let x : G := algebraMap M G pt.1
  let y : G := algebraMap M G pt.2
  let h := circleChannel li batch
  match l.val with
  | 0 => h 0 + y * h 1 + x * h 2 + (x * y) * h 3
  | 1 => h 0 - y * h 1 + x * h 2 - (x * y) * h 3
  | 2 => h 0 - y * h 1 - x * h 2 + (x * y) * h 3
  | _ => h 0 + y * h 1 - x * h 2 - (x * y) * h 3

private theorem algebraMap_M_G_eq (a : M) :
    algebraMap F G (algebraMap M F a) = algebraMap M G a :=
  (IsScalarTower.algebraMap_apply M F G a).symm

private theorem circle_inv_alg (x y ix iy h0 h1 h2 h3 q4 : G)
    (h4 : q4 * 4 = 1) (hx : ix * x = 1) (hy : iy * y = 1) :
    let B0 := h0 + y * h1 + x * h2 + (x * y) * h3
    let B1 := h0 - y * h1 + x * h2 - (x * y) * h3
    let B2 := h0 - y * h1 - x * h2 + (x * y) * h3
    let B3 := h0 + y * h1 - x * h2 - (x * y) * h3
    q4 * (B0 + B1 + B2 + B3) = h0 ∧
    q4 * iy * (B0 - B1 - B2 + B3) = h1 ∧
    q4 * ix * (B0 + B1 - B2 - B3) = h2 ∧
    q4 * (ix * iy) * (B0 - B1 + B2 - B3) = h3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc q4 * ((h0 + y * h1 + x * h2 + x * y * h3) + (h0 - y * h1 + x * h2 - x * y * h3) +
          (h0 - y * h1 - x * h2 + x * y * h3) + (h0 + y * h1 - x * h2 - x * y * h3))
        = (q4 * 4) * h0 := by ring
      _ = h0 := by rw [h4, one_mul]
  · calc q4 * iy * ((h0 + y * h1 + x * h2 + x * y * h3) - (h0 - y * h1 + x * h2 - x * y * h3) -
          (h0 - y * h1 - x * h2 + x * y * h3) + (h0 + y * h1 - x * h2 - x * y * h3))
        = (q4 * 4) * (iy * y) * h1 := by ring
      _ = h1 := by rw [h4, hy, one_mul, one_mul]
  · calc q4 * ix * ((h0 + y * h1 + x * h2 + x * y * h3) + (h0 - y * h1 + x * h2 - x * y * h3) -
          (h0 - y * h1 - x * h2 + x * y * h3) - (h0 + y * h1 - x * h2 - x * y * h3))
        = (q4 * 4) * (ix * x) * h2 := by ring
      _ = h2 := by rw [h4, hx, one_mul, one_mul]
  · calc q4 * (ix * iy) * ((h0 + y * h1 + x * h2 + x * y * h3) - (h0 - y * h1 + x * h2 - x * y * h3) +
          (h0 - y * h1 - x * h2 + x * y * h3) - (h0 + y * h1 - x * h2 - x * y * h3))
        = (q4 * 4) * (ix * x) * (iy * y) * h3 := by ring
      _ = h3 := by rw [h4, hx, hy, one_mul, one_mul, one_mul]

theorem circle_inv_cancel (li : Line₁) (batch : Fin 1024 → G) (k : Fin 4) :
    let B := circleLaneEval li batch
    let ix : G := algebraMap M G (divisor li 0)⁻¹
    let iy : G := algebraMap M G (divisor li 1)⁻¹
    (match k.val with
      | 0 => (4 : G)⁻¹ * hadamardG 0 (B 0) (B 1) (B 2) (B 3)
      | 1 => (4 : G)⁻¹ * iy * hadamardG 1 (B 0) (B 1) (B 2) (B 3)
      | 2 => (4 : G)⁻¹ * ix * hadamardG 2 (B 0) (B 1) (B 2) (B 3)
      | _ => (4 : G)⁻¹ * (ix * iy) * hadamardG 3 (B 0) (B 1) (B 2) (B 3)) =
    circleChannel li batch k := by
  dsimp only
  have h4 : (4 : G) ≠ 0 := by
    have q := congrArg (algebraMap F G ∘ algebraMap M F) quarter_base
    simp only [Function.comp_apply, map_mul, map_ofNat, map_one] at q
    intro h; rw [h, mul_zero] at q; exact zero_ne_one q
  have hx0 : divisor li 0 ≠ 0 := V2.Sound.Geom.run_divisor_ne_zero li 0
  have hy0 : divisor li 1 ≠ 0 := V2.Sound.Geom.run_divisor_ne_zero li 1
  have hdx : divisor li 0 = (Trial.Domain.factored (Exchange.line li).val).1 := by
    rw [zk3_factored_eq']; rfl
  have hdy : divisor li 1 = (Trial.Domain.factored (Exchange.line li).val).2 := by
    rw [zk3_factored_eq']; rfl
  have hix : algebraMap M G (divisor li 0)⁻¹ * algebraMap M G (Trial.Domain.factored (Exchange.line li).val).1 = 1 := by
    rw [← hdx, ← map_mul, inv_mul_cancel₀ hx0, map_one]
  have hiy : algebraMap M G (divisor li 1)⁻¹ * algebraMap M G (Trial.Domain.factored (Exchange.line li).val).2 = 1 := by
    rw [← hdy, ← map_mul, inv_mul_cancel₀ hy0, map_one]
  have h4i : (4 : G)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  have halg := circle_inv_alg
    (algebraMap M G (Trial.Domain.factored (Exchange.line li).val).1)
    (algebraMap M G (Trial.Domain.factored (Exchange.line li).val).2)
    (algebraMap M G (divisor li 0)⁻¹) (algebraMap M G (divisor li 1)⁻¹)
    (circleChannel li batch 0) (circleChannel li batch 1)
    (circleChannel li batch 2) (circleChannel li batch 3)
    (4 : G)⁻¹ h4i hix hiy
  fin_cases k
  · exact halg.1
  · exact halg.2.1
  · exact halg.2.2.1
  · exact halg.2.2.2

theorem circle_cubic_eq_folded (li : Line₁) (batch : Fin 1024 → G) (α₀ : G) :
    circleChannel li batch 0 + α₀ * (circleChannel li batch 1 +
      α₀ * (circleChannel li batch 2 + α₀ * circleChannel li batch 3)) =
    ∑ j : Fin 256,
      foldGVal (fun n => if h : n < 1024 then batch ⟨n, h⟩ else 0) α₀ false j.val *
        algebraMap M G (Concrete.line (Trial.Domain.node li) j.val 8) := by
  unfold circleChannel foldGVal
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.add_zero,
    dite_eq_left (show 4 * j.val < 1024 by omega),
    dite_eq_left (show 4 * j.val + 1 < 1024 by omega),
    dite_eq_left (show 4 * j.val + 2 < 1024 by omega),
    dite_eq_left (show 4 * j.val + 3 < 1024 by omega)]
  ring

def foldedEvalAt (q1f : Fin 256 → G) (li : Line₁) : G :=
  ∑ j : Fin 256, q1f j * algebraMap M G (Concrete.line (Trial.Domain.node li) j.val 8)

def lineChannel (v : Line₂) (q1f : Fin 256 → G) (r : Fin 4) : G :=
  ∑ m : Fin 64, q1f ⟨4 * m.val + r.val, by omega⟩ *
    algebraMap M G (Concrete.line (V2.Sound.Geom.zNode v) m.val 6)

private def eq64x4' : Fin 64 × Fin 4 ≃ Fin 256 :=
  (finProdFinEquiv (m := 64) (n := 4)).trans (finCongr (by decide))

private theorem foldedEvalAt_split (q1f : Fin 256 → G) (v : Line₂) (s : Lane) :
    let x : G := algebraMap M G (V2.Sound.Geom.yNode (v, s))
    let z : G := algebraMap M G (2 * V2.Sound.Geom.yNode (v, s) ^ 2 - 1)
    let c := lineChannel v q1f
    foldedEvalAt q1f (v, s) = c 0 + x * c 1 + z * c 2 + (x * z) * c 3 := by
  dsimp only [foldedEvalAt, lineChannel]
  rw [← Equiv.sum_comp eq64x4', Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Finset.sum_add_distrib, Finset.mul_sum]
  have hidx : ∀ (m : Fin 64) (r : Fin 4), eq64x4' (m, r) = ⟨4 * m.val + r.val, by omega⟩ :=
    fun m r => Fin.ext (by simp [eq64x4', finProdFinEquiv]; omega)
  have hln : ∀ (m : Fin 64) (r : Fin 4),
      Concrete.line (Trial.Domain.node (v, s)) (4 * m.val + r.val) 8 =
        (match r.val with
          | 0 => 1
          | 1 => V2.Sound.Geom.yNode (v, s)
          | 2 => 2 * V2.Sound.Geom.yNode (v, s) ^ 2 - 1
          | _ => V2.Sound.Geom.yNode (v, s) * (2 * V2.Sound.Geom.yNode (v, s) ^ 2 - 1)) *
        Concrete.line (V2.Sound.Geom.zNode v) m.val 6 := by
    intro m r
    rw [zk3_node_eq' (v, s), ← V2.Sound.Geom.yNode_eq_domain_node (v, s), line_split_four]
    have hphi := V2.Sound.Geom.phi_eval_yNode v s
    have hr : 2 * (2 * V2.Sound.Geom.yNode (v, s) ^ 2 - 1) ^ 2 - 1 =
        8 * (V2.Sound.Geom.yNode (v, s)) ^ 4 - 8 * (V2.Sound.Geom.yNode (v, s)) ^ 2 + 1 := by ring
    rw [hr, hphi]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hidx m 0, hidx m 1, hidx m 2, hidx m 3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.add_zero]
  have h0 := hln m 0
  have h1 := hln m 1
  have h2 := hln m 2
  have h3 := hln m 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.add_zero] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  simp only [map_mul, one_mul]
  ring

private theorem line_inv_alg (lx ly lz ilx ily ilz c0 c1 c2 c3 q4 : G)
    (h4 : q4 * 4 = 1) (hx : ilx * lx = 1) (hy : ily * ly = 1) (hz : ilz * lz = 1) :
    let V0 := c0 + lx * c1 + lz * c2 + lx * lz * c3
    let V1 := c0 + -lx * c1 + lz * c2 + -lx * lz * c3
    let V2 := c0 + -ly * c1 + -lz * c2 + -ly * -lz * c3
    let V3 := c0 + ly * c1 + -lz * c2 + ly * -lz * c3
    q4 * (V0 + V1 + V2 + V3) = c0 ∧
    q4 * ((V0 - V1) * ilx + (V3 - V2) * ily) = c1 ∧
    q4 * ilz * (V0 + V1 - V2 - V3) = c2 ∧
    q4 * ilz * ((V0 - V1) * ilx - (V3 - V2) * ily) = c3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc q4 * ((c0 + lx * c1 + lz * c2 + lx * lz * c3) + (c0 + -lx * c1 + lz * c2 + -lx * lz * c3) +
          (c0 + -ly * c1 + -lz * c2 + -ly * -lz * c3) + (c0 + ly * c1 + -lz * c2 + ly * -lz * c3))
        = (q4 * 4) * c0 := by ring
      _ = c0 := by rw [h4, one_mul]
  · calc q4 * (((c0 + lx * c1 + lz * c2 + lx * lz * c3) - (c0 + -lx * c1 + lz * c2 + -lx * lz * c3)) * ilx +
          ((c0 + ly * c1 + -lz * c2 + ly * -lz * c3) - (c0 + -ly * c1 + -lz * c2 + -ly * -lz * c3)) * ily)
        = q4 * (2 * (ilx * lx) * (c1 + lz * c3) + 2 * (ily * ly) * (c1 - lz * c3)) := by ring
      _ = (q4 * 4) * c1 := by rw [hx, hy]; ring
      _ = c1 := by rw [h4, one_mul]
  · calc q4 * ilz * ((c0 + lx * c1 + lz * c2 + lx * lz * c3) + (c0 + -lx * c1 + lz * c2 + -lx * lz * c3) -
          (c0 + -ly * c1 + -lz * c2 + -ly * -lz * c3) - (c0 + ly * c1 + -lz * c2 + ly * -lz * c3))
        = (q4 * 4) * (ilz * lz) * c2 := by ring
      _ = c2 := by rw [h4, hz, one_mul, one_mul]
  · calc q4 * ilz * (((c0 + lx * c1 + lz * c2 + lx * lz * c3) - (c0 + -lx * c1 + lz * c2 + -lx * lz * c3)) * ilx -
          ((c0 + ly * c1 + -lz * c2 + ly * -lz * c3) - (c0 + -ly * c1 + -lz * c2 + -ly * -lz * c3)) * ily)
        = q4 * ilz * (2 * (ilx * lx) * (c1 + lz * c3) - 2 * (ily * ly) * (c1 - lz * c3)) := by ring
      _ = (q4 * 4) * (ilz * lz) * c3 := by rw [hx, hy]; ring
      _ = c3 := by rw [h4, hz, one_mul, one_mul]

theorem line_inv_cancel (li : Line₁) (q1f : Fin 256 → G) :
    let v := li.1
    let V0 := foldedEvalAt q1f (v, 0)
    let V1 := foldedEvalAt q1f (v, 1)
    let V2 := foldedEvalAt q1f (v, 2)
    let V3 := foldedEvalAt q1f (v, 3)
    let lx : G := algebraMap M G (divisor li 2)⁻¹
    let ly : G := algebraMap M G (divisor li 3)⁻¹
    let iz : G := algebraMap M G (divisor li 4)⁻¹
    (4 : G)⁻¹ * (V0 + V1 + V2 + V3) = lineChannel v q1f 0 ∧
    (4 : G)⁻¹ * ((V0 - V1) * lx + (V3 - V2) * ly) = lineChannel v q1f 1 ∧
    (4 : G)⁻¹ * iz * (V0 + V1 - V2 - V3) = lineChannel v q1f 2 ∧
    (4 : G)⁻¹ * iz * ((V0 - V1) * lx - (V3 - V2) * ly) = lineChannel v q1f 3 := by
  dsimp only
  have h4 : (4 : G) ≠ 0 := by
    have q := congrArg (algebraMap F G ∘ algebraMap M F) quarter_base
    simp only [Function.comp_apply, map_mul, map_ofNat, map_one] at q
    intro h; rw [h, mul_zero] at q; exact zero_ne_one q
  have h4i : (4 : G)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  have hlx0 : divisor li 2 ≠ 0 := V2.Sound.Geom.run_divisor_ne_zero li 2
  have hly0 : divisor li 3 ≠ 0 := V2.Sound.Geom.run_divisor_ne_zero li 3
  have hlz0 : divisor li 4 ≠ 0 := V2.Sound.Geom.run_divisor_ne_zero li 4
  have hdx : divisor li 2 = V2.Sound.Geom.lineX li.1 := by
    unfold divisor V2.Sound.Geom.lineX; rw [V2.Sound.Geom.yNode_eq_domain_node]; rfl
  have hdy : divisor li 3 = V2.Sound.Geom.lineY li.1 := by
    unfold divisor V2.Sound.Geom.lineY; rw [V2.Sound.Geom.yNode_eq_domain_node]; rfl
  have hdz : divisor li 4 = V2.Sound.Geom.lineZ li.1 := by
    unfold divisor V2.Sound.Geom.lineZ V2.Sound.Geom.lineX; rw [V2.Sound.Geom.yNode_eq_domain_node]; rfl
  have hilx : algebraMap M G (divisor li 2)⁻¹ * algebraMap M G (V2.Sound.Geom.lineX li.1) = 1 := by
    rw [← hdx, ← map_mul, inv_mul_cancel₀ hlx0, map_one]
  have hily : algebraMap M G (divisor li 3)⁻¹ * algebraMap M G (V2.Sound.Geom.lineY li.1) = 1 := by
    rw [← hdy, ← map_mul, inv_mul_cancel₀ hly0, map_one]
  have hilz : algebraMap M G (divisor li 4)⁻¹ * algebraMap M G (V2.Sound.Geom.lineZ li.1) = 1 := by
    rw [← hdz, ← map_mul, inv_mul_cancel₀ hlz0, map_one]
  have hV0 := foldedEvalAt_split q1f li.1 0
  have hV1 := foldedEvalAt_split q1f li.1 1
  have hV2 := foldedEvalAt_split q1f li.1 2
  have hV3 := foldedEvalAt_split q1f li.1 3
  rw [V2.Sound.Geom.yNode_fibre_0] at hV0
  rw [V2.Sound.Geom.yNode_fibre_1, neg_sq] at hV1
  rw [V2.Sound.Geom.yNode_fibre_2, neg_sq, V2.Sound.Geom.double_lineY] at hV2
  rw [V2.Sound.Geom.yNode_fibre_3, V2.Sound.Geom.double_lineY] at hV3
  change foldedEvalAt q1f (li.1, 0) = _ at hV0
  change foldedEvalAt q1f (li.1, 1) = _ at hV1
  change foldedEvalAt q1f (li.1, 2) = _ at hV2
  change foldedEvalAt q1f (li.1, 3) = _ at hV3
  have hzdef : 2 * V2.Sound.Geom.lineX li.1 ^ 2 - 1 = V2.Sound.Geom.lineZ li.1 := rfl
  rw [hzdef] at hV0 hV1
  simp only [map_neg] at hV1 hV2 hV3
  rw [hV0, hV1, hV2, hV3]
  exact line_inv_alg
    (algebraMap M G (V2.Sound.Geom.lineX li.1))
    (algebraMap M G (V2.Sound.Geom.lineY li.1))
    (algebraMap M G (V2.Sound.Geom.lineZ li.1))
    (algebraMap M G (divisor li 2)⁻¹)
    (algebraMap M G (divisor li 3)⁻¹)
    (algebraMap M G (divisor li 4)⁻¹)
    (lineChannel li.1 q1f 0) (lineChannel li.1 q1f 1)
    (lineChannel li.1 q1f 2) (lineChannel li.1 q1f 3)
    (4 : G)⁻¹ h4i hilx hily hilz

theorem line_cubic_eq_final_msg (v : Line₂) (q1f : Fin 256 → G) (α₁ : G) :
    lineChannel v q1f 0 + α₁ * (lineChannel v q1f 1 +
      α₁ * (lineChannel v q1f 2 + α₁ * lineChannel v q1f 3)) =
    ∑ m : Fin 64,
      foldGVal (fun n => if h : n < 256 then q1f ⟨n, h⟩ else 0) α₁ false m.val *
        algebraMap M G (Concrete.line (V2.Sound.Geom.zNode v) m.val 6) := by
  unfold lineChannel foldGVal
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.add_zero,
    dite_eq_left (show 4 * m.val < 256 by omega),
    dite_eq_left (show 4 * m.val + 1 < 256 by omega),
    dite_eq_left (show 4 * m.val + 2 < 256 by omega),
    dite_eq_left (show 4 * m.val + 3 < 256 by omega)]
  ring

/-! ### 3. `cubic_g`, `Decic.ne`, and `line_sums_and_cubic_g` refinement -/

theorem decic_eq_of_absG_eq {x y : Decic} (hx : CanonG x) (hy : CanonG y)
    (heq : absG x = absG y) : x = y := by
  have hd : decicBasis (absG x) = decicBasis (absG y) := congrArg decicBasis heq
  have hdb : ∀ d : Decic, decicBasis (absG d) = (absF d.lo, absF d.hi) := fun d => by
    apply decicBasis.symm.injective
    rw [Equiv.symm_apply_apply, decicBasis, Equiv.symm_trans_apply]
    have hq0 : quadratic F ≠ 0 := field_tower.1.ne_zero
    have hqd : (quadratic F).natDegree = 2 := by
      rw [quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    rw [basis_value hq0 hqd]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, absG]
    dsimp only [Equiv.coe_fn_symm_mk]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    ring
  rw [hdb x, hdb y] at hd
  have hlo : x.lo = y.lo := absF_injective hx.1 hy.1 (congrArg Prod.fst hd)
  have hhi : x.hi = y.hi := absF_injective hx.2 hy.2 (congrArg Prod.snd hd)
  cases x; cases y; simp only at hlo hhi; rw [hlo, hhi]

theorem decic_ne_false_of_absG_eq {x y : Decic} (hx : CanonG x) (hy : CanonG y)
    (heq : absG x = absG y) :
    core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic x y = Result.ok false := by
  have hxy : x = y := decic_eq_of_absG_eq hx hy heq
  subst hxy
  have hall : ∀ l : List U32,
      List.allM (fun p : U32 × U32 => do
        let b ← liftFun2 core.cmp.impls.PartialEqU32.ne p.1 p.2
        Result.ok (decide ¬b = true)) (List.zip l l) = Result.ok true := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.zip_cons_cons, List.allM_cons]
      have ha : (do let b ← liftFun2 core.cmp.impls.PartialEqU32.ne a a; Result.ok (decide ¬b = true)) = Result.ok true := by
        simp [liftFun2, core.cmp.impls.PartialEqU32.ne]
      rw [ha, bind_tc_ok]; simp only [↓reduceIte]; exact ih
  have hq : ∀ q : Quintic, Quintic.Insts.CoreCmpPartialEqQuintic.eq q q = Result.ok true := fun q => by
    unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
    simp only [↓reduceIte, core.cmp.PartialEqU32]
    exact hall q.val
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Decic.Insts.CoreCmpPartialEqDecic.eq, hq]

theorem cubic_g_refines (alpha : Decic) (h : Array Decic 4#usize)
    (ha : CanonG alpha)
    (h0 h1 h2 h3 : Decic)
    (hi0 : h.val[0]? = some h0) (hi1 : h.val[1]? = some h1)
    (hi2 : h.val[2]? = some h2) (hi3 : h.val[3]? = some h3)
    (c0 : CanonG h0) (c1 : CanonG h1) (c2 : CanonG h2) (c3 : CanonG h3) :
    ∃ out : Decic,
      f5w24_one_tx.cubic_g alpha h = Result.ok out ∧
      CanonG out ∧
      absG out = absG h0 + absG alpha * (absG h1 + absG alpha * (absG h2 + absG alpha * absG h3)) := by
  obtain ⟨d2, hd2, cd2, ad2⟩ := g_mul_add h3 alpha h2 c3 ha c2
  obtain ⟨d4, hd4, cd4, ad4⟩ := g_mul_add d2 alpha h1 cd2 ha c1
  obtain ⟨d6, hd6, cd6, ad6⟩ := g_mul_add d4 alpha h0 cd4 ha c0
  refine ⟨d6, ?_, cd6, ?_⟩
  · unfold f5w24_one_tx.cubic_g
    rw [array_index_of_getElem? h 3#usize hi3, bind_ok,
        array_index_of_getElem? h 2#usize hi2, bind_ok, hd2, bind_ok,
        array_index_of_getElem? h 1#usize hi1, bind_ok, hd4, bind_ok,
        array_index_of_getElem? h 0#usize hi0, bind_ok, hd6]
  · rw [ad6, ad4, ad2]; ring

theorem line_sums_and_cubic_g_refines
    (openings : Slice U8) (queries : Array U32 21#usize)
    (geo : QueryGeometryF5) (w : Array Quintic 21#usize)
    (line : alloc.vec.Vec (Array Quintic 2#usize))
    (alpha_g : Array Decic 2#usize) (merged : Array Decic 4#usize)
    (lines : Fin 21 → Line₁)
    (hlen : openings.val.length = 19488)
    (hok : ∀ i : Fin 21, wordsOK (slice (ProverRefine2.bytes openings.val) (928 * i.val + 736) 160) 160)
    (hids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (hgeo : GeoValid lines geo)
    (hw : ∀ i < 21, ∃ wi, w.val[i]? = some wi ∧ CanonF wi)
    (hline : LineProjOK lines w line 21)
    (a0 a1 : Decic)
    (ha0 : alpha_g.val[0]? = some a0) (ha1 : alpha_g.val[1]? = some a1)
    (ca0 : CanonG a0) (ca1 : CanonG a1)
    (m0 m1 m2 m3 : Decic)
    (hm0 : merged.val[0]? = some m0) (hm1 : merged.val[1]? = some m1)
    (hm2 : merged.val[2]? = some m2) (hm3 : merged.val[3]? = some m3)
    (cm0 : CanonG m0) (cm1 : CanonG m1) (cm2 : CanonG m2) (cm3 : CanonG m3) :
    let V (i : Fin 21) (l : Lane) : G :=
      algebraMap F G (foldedHalfF (ProverRefine2.bytes openings.val) i l 0) +
      algebraMap F G (foldedHalfF (ProverRefine2.bytes openings.val) i l 1) * AdjoinRoot.root (quadratic F)
    ∃ lhs1 rhs1 qclaim : Decic,
      f5w24_one_tx.line_sums_and_cubic_g openings queries geo w (alloc.vec.Vec.deref line)
        alpha_g merged = Result.ok (lhs1, rhs1, qclaim) ∧
      CanonG lhs1 ∧ CanonG rhs1 ∧ CanonG qclaim ∧
      absG lhs1 = absG m0 + absG a0 * (absG m1 + absG a0 * (absG m2 + absG a0 * absG m3)) ∧
      absG rhs1 = ∑ i : Fin 21,
        algebraMap F G (absF (w.val[i.val]?.getD Quintic.ZERO)) * V i (lines i).2 ∧
      absG qclaim = ∑ i : Fin 21,
        let wi := algebraMap F G (absF (w.val[i.val]?.getD Quintic.ZERO))
        let lx := algebraMap M G (divisor (lines i) 2)⁻¹
        let ly := algebraMap M G (divisor (lines i) 3)⁻¹
        let iz := algebraMap M G (divisor (lines i) 4)⁻¹
        let c0 := (4 : G)⁻¹ * (V i 0 + V i 1 + V i 2 + V i 3)
        let c1 := (4 : G)⁻¹ * ((V i 0 - V i 1) * lx + (V i 3 - V i 2) * ly)
        let c2 := (4 : G)⁻¹ * iz * (V i 0 + V i 1 - V i 2 - V i 3)
        let c3 := (4 : G)⁻¹ * iz * ((V i 0 - V i 1) * lx - (V i 3 - V i 2) * ly)
        wi * (c0 + absG a1 * (c1 + absG a1 * (c2 + absG a1 * c3))) := by
  dsimp only
  obtain ⟨lhs1, hlhs1, clhs1, alhs1⟩ := cubic_g_refines a0 merged ca0 m0 m1 m2 m3 hm0 hm1 hm2 hm3 cm0 cm1 cm2 cm3
  obtain ⟨lo, hlo, hlo_v⟩ := line_sums_half_g_refines openings queries geo w line 0#usize lines
    hlen hok hids hgeo hw hline (by decide)
  obtain ⟨hi, hhi, hhi_v⟩ := line_sums_half_g_refines openings queries geo w line 1#usize lines
    hlen hok hids hgeo hw hline (by decide)
  obtain ⟨lo0, hlo0, clo0, vlo0⟩ := hlo_v 0
  obtain ⟨lo1, hlo1, clo1, vlo1⟩ := hlo_v 1
  obtain ⟨lo2, hlo2, clo2, vlo2⟩ := hlo_v 2
  obtain ⟨lo3, hlo3, clo3, vlo3⟩ := hlo_v 3
  obtain ⟨lo4, hlo4, clo4, vlo4⟩ := hlo_v 4
  obtain ⟨hi0, hhi0, chi0, vhi0⟩ := hhi_v 0
  obtain ⟨hi1, hhi1, chi1, vhi1⟩ := hhi_v 1
  obtain ⟨hi2, hhi2, chi2, vhi2⟩ := hhi_v 2
  obtain ⟨hi3, hhi3, chi3, vhi3⟩ := hhi_v 3
  obtain ⟨hi4, hhi4, chi4, vhi4⟩ := hhi_v 4
  let d0 : Decic := ⟨lo0, hi0⟩
  let d1 : Decic := ⟨lo1, hi1⟩
  let d2 : Decic := ⟨lo2, hi2⟩
  let d3 : Decic := ⟨lo3, hi3⟩
  let rhs1 : Decic := ⟨lo4, hi4⟩
  obtain ⟨qclaim, hqc, cqc, aqc⟩ := cubic_g_refines a1 (Array.make 4#usize [d0, d1, d2, d3]) ca1
    d0 d1 d2 d3 rfl rfl rfl rfl ⟨clo0, chi0⟩ ⟨clo1, chi1⟩ ⟨clo2, chi2⟩ ⟨clo3, chi3⟩
  refine ⟨lhs1, rhs1, qclaim, ?_, clhs1, ⟨clo4, chi4⟩, cqc, alhs1, ?_, ?_⟩
  · unfold f5w24_one_tx.line_sums_and_cubic_g
    rw [array_index_of_getElem? alpha_g 0#usize ha0, bind_ok, hlhs1, bind_ok,
        hlo, bind_ok, hhi, bind_ok,
        array_index_of_getElem? lo 0#usize hlo0, bind_ok, array_index_of_getElem? hi 0#usize hhi0, bind_ok,
        Decic.new, bind_ok,
        array_index_of_getElem? lo 1#usize hlo1, bind_ok, array_index_of_getElem? hi 1#usize hhi1, bind_ok,
        Decic.new, bind_ok,
        array_index_of_getElem? lo 2#usize hlo2, bind_ok, array_index_of_getElem? hi 2#usize hhi2, bind_ok,
        Decic.new, bind_ok,
        array_index_of_getElem? lo 3#usize hlo3, bind_ok, array_index_of_getElem? hi 3#usize hhi3, bind_ok,
        Decic.new, bind_ok,
        array_index_of_getElem? lo 4#usize hlo4, bind_ok, array_index_of_getElem? hi 4#usize hhi4, bind_ok,
        Decic.new, bind_ok,
        array_index_of_getElem? alpha_g 1#usize ha1, bind_ok]
    change (do let d7 ← f5w24_one_tx.cubic_g a1 (Array.make 4#usize [d0, d1, d2, d3]); Result.ok (lhs1, rhs1, d7)) = _
    simp [hqc]
  · change algebraMap F G (absF lo4) + AdjoinRoot.root (quadratic F) * algebraMap F G (absF hi4) = _
    rw [vlo4, vhi4, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [UScalar.ofNatCore_val_eq, map_mul]; ring
  · have hcomb : ∀ (k : Fin 4) (l h : Quintic),
        absF l = (∑ i : Fin 21,
          let wi := absF (w.val[i.val]?.getD Quintic.ZERO)
          let v0 := foldedHalfF (ProverRefine2.bytes openings.val) i 0 0
          let v1 := foldedHalfF (ProverRefine2.bytes openings.val) i 1 0
          let v2 := foldedHalfF (ProverRefine2.bytes openings.val) i 2 0
          let v3 := foldedHalfF (ProverRefine2.bytes openings.val) i 3 0
          let lx : F := algebraMap M F (divisor (lines i) 2)⁻¹
          let ly : F := algebraMap M F (divisor (lines i) 3)⁻¹
          let iz : F := algebraMap M F (divisor (lines i) 4)⁻¹
          match k.val with
          | 0 => (v0 + v1 + v2 + v3) * (wi * (4 : F)⁻¹)
          | 1 => ((v0 - v1) * lx + (v3 - v2) * ly) * (wi * (4 : F)⁻¹)
          | 2 => (v0 + v1 - v2 - v3) * (wi * (4 : F)⁻¹ * iz)
          | _ => ((v0 - v1) * lx - (v3 - v2) * ly) * (wi * (4 : F)⁻¹ * iz)) →
        absF h = (∑ i : Fin 21,
          let wi := absF (w.val[i.val]?.getD Quintic.ZERO)
          let v0 := foldedHalfF (ProverRefine2.bytes openings.val) i 0 1
          let v1 := foldedHalfF (ProverRefine2.bytes openings.val) i 1 1
          let v2 := foldedHalfF (ProverRefine2.bytes openings.val) i 2 1
          let v3 := foldedHalfF (ProverRefine2.bytes openings.val) i 3 1
          let lx : F := algebraMap M F (divisor (lines i) 2)⁻¹
          let ly : F := algebraMap M F (divisor (lines i) 3)⁻¹
          let iz : F := algebraMap M F (divisor (lines i) 4)⁻¹
          match k.val with
          | 0 => (v0 + v1 + v2 + v3) * (wi * (4 : F)⁻¹)
          | 1 => ((v0 - v1) * lx + (v3 - v2) * ly) * (wi * (4 : F)⁻¹)
          | 2 => (v0 + v1 - v2 - v3) * (wi * (4 : F)⁻¹ * iz)
          | _ => ((v0 - v1) * lx - (v3 - v2) * ly) * (wi * (4 : F)⁻¹ * iz)) →
        absG ⟨l, h⟩ = ∑ i : Fin 21,
          let wi := algebraMap F G (absF (w.val[i.val]?.getD Quintic.ZERO))
          let V := fun lane => algebraMap F G (foldedHalfF (ProverRefine2.bytes openings.val) i lane 0) +
            algebraMap F G (foldedHalfF (ProverRefine2.bytes openings.val) i lane 1) * AdjoinRoot.root (quadratic F)
          let lx := algebraMap M G (divisor (lines i) 2)⁻¹
          let ly := algebraMap M G (divisor (lines i) 3)⁻¹
          let iz := algebraMap M G (divisor (lines i) 4)⁻¹
          wi * (match k.val with
            | 0 => (4 : G)⁻¹ * (V 0 + V 1 + V 2 + V 3)
            | 1 => (4 : G)⁻¹ * ((V 0 - V 1) * lx + (V 3 - V 2) * ly)
            | 2 => (4 : G)⁻¹ * iz * (V 0 + V 1 - V 2 - V 3)
            | _ => (4 : G)⁻¹ * iz * ((V 0 - V 1) * lx - (V 3 - V 2) * ly)) := by
      intro k l h hl hh
      unfold absG
      rw [hl, hh, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases k <;>
        (dsimp only; simp only [map_mul, map_add, map_sub, map_inv₀, map_ofNat, algebraMap_M_G_eq]; ring)
    have hd0 := hcomb 0 lo0 hi0 (by simpa [UScalar.ofNatCore_val_eq] using vlo0) (by simpa [UScalar.ofNatCore_val_eq] using vhi0)
    have hd1 := hcomb 1 lo1 hi1 (by simpa [UScalar.ofNatCore_val_eq] using vlo1) (by simpa [UScalar.ofNatCore_val_eq] using vhi1)
    have hd2 := hcomb 2 lo2 hi2 (by simpa [UScalar.ofNatCore_val_eq] using vlo2) (by simpa [UScalar.ofNatCore_val_eq] using vhi2)
    have hd3 := hcomb 3 lo3 hi3 (by simpa [UScalar.ofNatCore_val_eq] using vlo3) (by simpa [UScalar.ofNatCore_val_eq] using vhi3)
    dsimp only at hd0 hd1 hd2 hd3
    rw [aqc]
    change absG ⟨lo0, hi0⟩ + absG a1 * (absG ⟨lo1, hi1⟩ + absG a1 * (absG ⟨lo2, hi2⟩ + absG a1 * absG ⟨lo3, hi3⟩)) = _
    rw [hd0, hd1, hd2, hd3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    ring

/-! ### 4. Decoding `openingBytes` to `openingWord`, `foldedHalfF`, and `wordsOK` -/

private theorem octet_word_val (a : M) :
    (Online.octet a 0).toNat + 256 * (Online.octet a 1).toNat +
      65536 * (Online.octet a 2).toNat + 16777216 * (Online.octet a 3).toNat = a.val := by
  have hlt : a.val < 2 ^ 31 := lt_trans a.val_lt (by decide)
  unfold Online.octet
  simp only [show 0 % 4 = 0 by decide, show 1 % 4 = 1 by decide,
    show 2 % 4 = 2 by decide, show 3 % 4 = 3 by decide,
    show 256 ^ 0 = 1 by decide, show 256 ^ 1 = 256 by decide,
    show 256 ^ 2 = 65536 by decide, show 256 ^ 3 = 16777216 by decide,
    Nat.div_one, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

private theorem le32_word_val (a : M) :
    Payload.word (le32 a.val) 0 = a.val := by
  have hlt : a.val < 2 ^ 31 := lt_trans a.val_lt (by decide)
  unfold Payload.word le32
  simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Nat.toUInt8, UInt8.toNat_ofNat']
  omega

private theorem payload_word_ofFn {n : ℕ} (f : Fin n → UInt8) (off : ℕ) (h : off + 4 ≤ n) :
    Payload.word (List.ofFn f) off =
      (f ⟨off, by omega⟩).toNat + 256 * (f ⟨off + 1, by omega⟩).toNat +
      65536 * (f ⟨off + 2, by omega⟩).toNat + 16777216 * (f ⟨off + 3, by omega⟩).toNat := by
  unfold Payload.word
  simp only [List.getElem?_ofFn, show off < n by omega, show off + 1 < n by omega,
    show off + 2 < n by omega, show off + 3 < n by omega, ↓reduceDIte, Option.getD_some]

private theorem c1LeafBytes_word (col32 : Fin 32 → Online.Column) (u : ℕ) (hu : u < V2.Sound.N)
    (k : ℕ) (hk : k < 128) :
    Payload.word (c1LeafBytes col32 u hu) (4 * k) =
      (Online.valueAt ⟨u, hu⟩ (col32 (Fin.ofNat 32 k)) (k / 32)).val := by
  unfold c1LeafBytes
  rw [payload_word_ofFn _ (4 * k) (by omega)]
  have h0 : (4 * k) / 4 = k := by omega
  have h1 : (4 * k + 1) / 4 = k := by omega
  have h2 : (4 * k + 2) / 4 = k := by omega
  have h3 : (4 * k + 3) / 4 = k := by omega
  have l0 : (4 * k) / 128 = k / 32 := by omega
  have l1 : (4 * k + 1) / 128 = k / 32 := by omega
  have l2 : (4 * k + 2) / 128 = k / 32 := by omega
  have l3 : (4 * k + 3) / 128 = k / 32 := by omega
  have m0 : (4 * k) % 4 = 0 := by omega
  have m1 : (4 * k + 1) % 4 = 1 := by omega
  have m2 : (4 * k + 2) % 4 = 2 := by omega
  have m3 : (4 * k + 3) % 4 = 3 := by omega
  rw [h0, h1, h2, h3, l0, l1, l2, l3]
  have ha := octet_word_val (Online.valueAt ⟨u, hu⟩ (col32 (Fin.ofNat 32 k)) (k / 32))
  unfold Online.octet at ha ⊢
  simp only [m0, m1, m2, m3] at ha ⊢
  exact ha

private theorem c2LeafBytes_word (col10 : Fin 10 → Online.Column) (u : ℕ) (hu : u < V2.Sound.N)
    (k : ℕ) (hk : k < 40) :
    Payload.word (c2LeafBytes col10 u hu) (4 * k) =
      (Online.valueAt ⟨u, hu⟩ (col10 (Fin.ofNat 10 k)) (k / 10)).val := by
  unfold c2LeafBytes
  rw [payload_word_ofFn _ (4 * k) (by omega)]
  have h0 : (4 * k) / 4 = k := by omega
  have h1 : (4 * k + 1) / 4 = k := by omega
  have h2 : (4 * k + 2) / 4 = k := by omega
  have h3 : (4 * k + 3) / 4 = k := by omega
  have l0 : (4 * k) / 40 = k / 10 := by omega
  have l1 : (4 * k + 1) / 40 = k / 10 := by omega
  have l2 : (4 * k + 2) / 40 = k / 10 := by omega
  have l3 : (4 * k + 3) / 40 = k / 10 := by omega
  have m0 : (4 * k) % 4 = 0 := by omega
  have m1 : (4 * k + 1) % 4 = 1 := by omega
  have m2 : (4 * k + 2) % 4 = 2 := by omega
  have m3 : (4 * k + 3) % 4 = 3 := by omega
  rw [h0, h1, h2, h3, l0, l1, l2, l3]
  have ha := octet_word_val (Online.valueAt ⟨u, hu⟩ (col10 (Fin.ofNat 10 k)) (k / 10))
  unfold Online.octet at ha ⊢
  simp only [m0, m1, m2, m3] at ha ⊢
  exact ha

private theorem word_take_drop_eq {xs : Bytes} {off len k : ℕ} (hk : k + 4 ≤ len) :
    Payload.word ((xs.drop off).take len) k = Payload.word xs (off + k) := by
  have hg : ∀ d < 4, ((xs.drop off).take len)[k + d]? = xs[off + k + d]? := fun d hd => by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  have h0 := hg 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [Payload.word, h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]

private theorem word_append_left' {u v : Bytes} {k : ℕ} (hk : k + 4 ≤ u.length) :
    Payload.word (u ++ v) k = Payload.word u k := by
  simp only [Payload.word, List.getElem?_append_left (show k < u.length by omega),
    List.getElem?_append_left (show k + 1 < u.length by omega),
    List.getElem?_append_left (show k + 2 < u.length by omega),
    List.getElem?_append_left (show k + 3 < u.length by omega)]

private theorem word_append_right' {u v : Bytes} {k : ℕ} (hk : u.length ≤ k) :
    Payload.word (u ++ v) k = Payload.word v (k - u.length) := by
  have hg : ∀ d < 4, (u ++ v)[k + d]? = v[k - u.length + d]? := fun d _ => by
    rw [List.getElem?_append_right (by omega)]
    congr 1; omega
  have h0 := hg 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [Payload.word, h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]

private theorem openingBytes_len_eq (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (u : ℕ) (hu : u < V2.Sound.N) :
    (openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf u hu).length = 928 := by
  unfold openingBytes
  have h1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) u hu).length = 512 := by
    unfold c1LeafBytes; exact List.length_ofFn
  have h2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) u hu).length = 160 := by
    unfold c2LeafBytes; exact List.length_ofFn
  have hfl : ((List.ofFn fun s : Fin 4 =>
      let evalG : G := ∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (Concrete.line (2 * (Domain.factored (4 * (u / 4) + s.val)).1 ^ 2 - 1) j.val 8))
      (List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 i).val).flatten ++
      (List.ofFn fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 i).val).flatten).flatten).length = 160 := by
    exact Online.Wire.lengthOf _ 40 (fun _ => by simp [le32])
  rw [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append,
    h1, h2, hfl]
  simp [octets]

private theorem foldedLeaf_word (q1f : Fin 256 → G) (v : Line₂) (s : Fin 4) (half : Fin 2) (i : Fin 5) :
    let fl := (List.ofFn fun l : Fin 4 =>
      let evalG : G := foldedEvalAt q1f (v, l)
      (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 j).val).flatten ++
      (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 j).val).flatten).flatten
    Payload.word fl (40 * s.val + 20 * half.val + 4 * i.val) =
      (Payload.quinticBasis (if half.val = 0 then (decicBasis (foldedEvalAt q1f (v, s))).1
        else (decicBasis (foldedEvalAt q1f (v, s))).2) i).val := by
  intro fl
  have hrow : ((fl.drop (40 * s.val)).take 40) =
      (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis (foldedEvalAt q1f (v, s))).1 j).val).flatten ++
      (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis (foldedEvalAt q1f (v, s))).2 j).val).flatten :=
    cut _ 40 (fun _ => by simp [le32]) s
  rw [Nat.add_assoc, ← word_take_drop_eq (xs := fl) (off := 40 * s.val) (len := 40) (k := 20 * half.val + 4 * i.val) (by omega)]
  rw [hrow]
  have hl1 : ((List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis (foldedEvalAt q1f (v, s))).1 j).val).flatten).length = 20 := by
    simp [le32]
  fin_cases half
  · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, ↓reduceIte]
    rw [word_append_left' (by rw [hl1]; omega)]
    rw [← Nat.add_zero (4 * i.val), ← word_take_drop_eq (off := 4 * i.val) (len := 4) (k := 0) (by decide)]
    rw [cut _ 4 (fun _ => rfl) i, le32_word_val]
  · simp only [Fin.val_one, Nat.mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [word_append_right' (by rw [hl1]; omega)]
    rw [hl1, show 20 + 4 * i.val - 20 = 4 * i.val by omega]
    rw [← Nat.add_zero (4 * i.val), ← word_take_drop_eq (off := 4 * i.val) (len := 4) (k := 0) (by decide)]
    rw [cut _ 4 (fun _ => rfl) i, le32_word_val]

theorem openingBytes_slice_eq (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (lines : Fin 21 → Line₁) (i : Fin 21) :
    let all := (List.ofFn fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten
    slice all (928 * i.val) 928 =
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt :=
  cut _ 928 (fun j => openingBytes_len_eq O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf _ _) i

theorem openingBytes_wordsOK_c1c2 (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (lines : Fin 21 → Line₁)
    (bs : Bytes)
    (hbs : bs = (List.ofFn fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten)
    (i : Fin 21) :
    wordsOK (slice bs (928 * i.val) 672) 672 := by
  have hlen_bs : bs.length = 19488 := by
    rw [hbs]; exact Online.Wire.lengthOf _ 928 (fun j => openingBytes_len_eq _ _ _ _ _ _ _ _ _ _ _)
  refine ⟨by simp [slice, hlen_bs]; omega, fun k hk => ?_⟩
  have h928 : slice bs (928 * i.val) 928 =
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt := by
    rw [hbs]; exact openingBytes_slice_eq _ _ _ _ _ _ _ _ _ lines i
  have htake : slice bs (928 * i.val) 672 = (slice bs (928 * i.val) 928).take 672 := by
    simp [slice, List.take_take]
  rw [htake, h928]
  have h1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 512 := by
    unfold c1LeafBytes; exact List.length_ofFn
  have h2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 160 := by
    unfold c2LeafBytes; exact List.length_ofFn
  have hpre : (openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
      (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).take 672 =
      c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
      c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt := by
    unfold openingBytes
    simp only [List.append_assoc]
    rw [← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, h1, h2])
  rw [hpre]
  by_cases h128 : k < 128
  · rw [word_append_left' (by rw [h1]; omega)]
    have hw := c1LeafBytes_word (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt k h128
    rw [hw]; exact ZMod.val_lt _
  · rw [word_append_right' (by rw [h1]; omega), h1, show 4 * k - 512 = 4 * (k - 128) by omega]
    have hw := c2LeafBytes_word (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt (k - 128) (by omega)
    rw [hw]; exact ZMod.val_lt _

theorem openingBytes_wordsOK_folded (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (lines : Fin 21 → Line₁)
    (bs : Bytes)
    (hbs : bs = (List.ofFn fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten)
    (i : Fin 21) :
    wordsOK (slice bs (928 * i.val + 736) 160) 160 := by
  have h928 : slice bs (928 * i.val) 928 =
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt := by
    rw [hbs]; exact openingBytes_slice_eq _ _ _ _ _ _ _ _ _ lines i
  have hsub : slice bs (928 * i.val + 736) 160 = ((slice bs (928 * i.val) 928).drop 736).take 160 := by
    simp only [slice, List.drop_take, List.drop_drop, List.take_take]; rfl
  have hfl_eq : ((openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
      (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).drop 736).take 160 =
      (List.ofFn fun l : Fin 4 =>
        let evalG : G := foldedEvalAt q1f ((lines i).1, l)
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 j).val).flatten ++
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 j).val).flatten).flatten := by
    unfold openingBytes
    have hl1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 512 := by
      unfold c1LeafBytes; exact List.length_ofFn
    have hl2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 160 := by
      unfold c2LeafBytes; exact List.length_ofFn
    have hl736 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        octets (value (O (octets (value s1) ++ le32 (Exchange.line (lines i)).val))) ++
        octets (value (O (octets (value s2) ++ le32 (Exchange.line (lines i)).val)))).length = 736 := by
      simp [hl1, hl2, octets]
    change (((c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        octets (value (O (octets (value s1) ++ le32 (Exchange.line (lines i)).val))) ++
        octets (value (O (octets (value s2) ++ le32 (Exchange.line (lines i)).val)))) ++
        _ ++ _).drop 736).take 160 = _
    rw [List.append_assoc, List.drop_left' hl736]
    have hfl160 : ((List.ofFn fun s : Fin 4 =>
        let evalG : G := ∑ j : Fin 256, q1f j *
          algebraMap F G (algebraMap M F (Concrete.line (2 * (Domain.factored (4 * ((Exchange.line (lines i)).val / 4) + s.val)).1 ^ 2 - 1) j.val 8))
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 j).val).flatten ++
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 j).val).flatten).flatten).length = 160 :=
      Online.Wire.lengthOf _ 40 (fun _ => by simp [le32])
    rw [List.take_left' hfl160]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext l
    have hidx : 4 * ((Exchange.line (lines i)).val / 4) + l.val = (Exchange.line ((lines i).1, l)).val := by
      simp [Exchange.line, finProdFinEquiv]; omega
    have hev : (∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (Concrete.line (2 * (Domain.factored (4 * ((Exchange.line (lines i)).val / 4) + l.val)).1 ^ 2 - 1) j.val 8))) =
        foldedEvalAt q1f ((lines i).1, l) := by
      unfold foldedEvalAt Trial.Domain.node
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hidx, algebraMap_M_G_eq]
    dsimp only; rw [hev]
  rw [hsub, h928, hfl_eq]
  refine ⟨Online.Wire.lengthOf _ 40 (fun _ => by simp [le32]), fun k hk => ?_⟩
  have h4k : 4 * k = 40 * (k / 10) + 20 * ((k % 10) / 5) + 4 * (k % 5) := by omega
  rw [h4k]
  have hw := foldedLeaf_word q1f (lines i).1 ⟨k / 10, by omega⟩ ⟨(k % 10) / 5, by omega⟩ ⟨k % 5, by omega⟩
  rw [hw]
  exact ZMod.val_lt _

theorem openingBytes_foldedHalfF_eq (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (lines : Fin 21 → Line₁)
    (bs : Bytes)
    (hbs : bs = (List.ofFn fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten)
    (i : Fin 21) (l : Lane) :
    algebraMap F G (foldedHalfF bs i l 0) +
      algebraMap F G (foldedHalfF bs i l 1) * AdjoinRoot.root (quadratic F) =
    foldedEvalAt q1f ((lines i).1, l) := by
  have h928 : slice bs (928 * i.val) 928 =
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt := by
    rw [hbs]; exact openingBytes_slice_eq _ _ _ _ _ _ _ _ _ lines i
  have hsub : slice bs (928 * i.val + 736) 160 = ((slice bs (928 * i.val) 928).drop 736).take 160 := by
    simp only [slice, List.drop_take, List.drop_drop, List.take_take]; rfl
  have hfl_eq : ((openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
      (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).drop 736).take 160 =
      (List.ofFn fun s : Fin 4 =>
        let evalG : G := foldedEvalAt q1f ((lines i).1, s)
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 j).val).flatten ++
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 j).val).flatten).flatten := by
    unfold openingBytes
    have hl1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 512 := by
      unfold c1LeafBytes; exact List.length_ofFn
    have hl2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 160 := by
      unfold c2LeafBytes; exact List.length_ofFn
    have hl736 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        octets (value (O (octets (value s1) ++ le32 (Exchange.line (lines i)).val))) ++
        octets (value (O (octets (value s2) ++ le32 (Exchange.line (lines i)).val)))).length = 736 := by
      simp [hl1, hl2, octets]
    change (((c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt ++
        octets (value (O (octets (value s1) ++ le32 (Exchange.line (lines i)).val))) ++
        octets (value (O (octets (value s2) ++ le32 (Exchange.line (lines i)).val)))) ++
        _ ++ _).drop 736).take 160 = _
    rw [List.append_assoc, List.drop_left' hl736]
    have hfl160 : ((List.ofFn fun s : Fin 4 =>
        let evalG : G := ∑ j : Fin 256, q1f j *
          algebraMap F G (algebraMap M F (Concrete.line (2 * (Domain.factored (4 * ((Exchange.line (lines i)).val / 4) + s.val)).1 ^ 2 - 1) j.val 8))
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).1 j).val).flatten ++
        (List.ofFn fun j : Fin 5 => le32 (Payload.quinticBasis (decicBasis evalG).2 j).val).flatten).flatten).length = 160 :=
      Online.Wire.lengthOf _ 40 (fun _ => by simp [le32])
    rw [List.take_left' hfl160]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext s
    have hidx : 4 * ((Exchange.line (lines i)).val / 4) + s.val = (Exchange.line ((lines i).1, s)).val := by
      simp [Exchange.line, finProdFinEquiv]; omega
    have hev : (∑ j : Fin 256, q1f j *
        algebraMap F G (algebraMap M F (Concrete.line (2 * (Domain.factored (4 * ((Exchange.line (lines i)).val / 4) + s.val)).1 ^ 2 - 1) j.val 8))) =
        foldedEvalAt q1f ((lines i).1, s) := by
      unfold foldedEvalAt Trial.Domain.node
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hidx, algebraMap_M_G_eq]
    dsimp only; rw [hev]
  have hhalf : ∀ (h : Fin 2), foldedHalfF bs i l h.val =
      if h.val = 0 then (decicBasis (foldedEvalAt q1f ((lines i).1, l))).1
      else (decicBasis (foldedEvalAt q1f ((lines i).1, l))).2 := fun h => by
    unfold foldedHalfF readF
    rw [hsub, h928, hfl_eq]
    apply Payload.quinticBasis.injective
    rw [Equiv.apply_symm_apply]
    funext k
    have hpos : 20 * (2 * l.val + h.val) + 4 * k.val = 40 * l.val + 20 * h.val + 4 * k.val := by omega
    rw [hpos, foldedLeaf_word q1f (lines i).1 l h k, ZMod.natCast_zmod_val]
  have h0 := hhalf 0
  have h1 := hhalf 1
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h0 h1
  rw [h0, h1]
  have hrec := (decicBasis).symm_apply_apply (foldedEvalAt q1f ((lines i).1, l))
  conv_rhs => rw [← hrec]
  simp only [decicBasis, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  have hq0 : quadratic F ≠ 0 := field_tower.1.ne_zero
  have hqd : (quadratic F).natDegree = 2 := by
    rw [quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  rw [basis_value hq0 hqd]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]

theorem openingBytes_openingWord_eq (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (lines : Fin 21 → Line₁)
    (bs : Bytes)
    (hbs : bs = (List.ofFn fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten)
    (i : Fin 21) (l : Lane) (col : Col) :
    openingWord bs i l col =
      let u := Exchange.line (lines i)
      if hc : col.val < 27 then
        algebraMap M F (Online.valueAt u (c1Col32 base_coeffs d_coeffs ⟨col.val, by omega⟩) l.val)
      else if hc2 : col.val < 29 then
        eval5
          (Online.valueAt u (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 0, by omega⟩) l.val)
          (Online.valueAt u (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 1, by omega⟩) l.val)
          (Online.valueAt u (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 2, by omega⟩) l.val)
          (Online.valueAt u (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 3, by omega⟩) l.val)
          (Online.valueAt u (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 4, by omega⟩) l.val)
      else
        eval5
          (Online.valueAt u (c1Col32 base_coeffs d_coeffs ⟨27, by decide⟩) l.val)
          (Online.valueAt u (c1Col32 base_coeffs d_coeffs ⟨28, by decide⟩) l.val)
          (Online.valueAt u (c1Col32 base_coeffs d_coeffs ⟨29, by decide⟩) l.val)
          (Online.valueAt u (c1Col32 base_coeffs d_coeffs ⟨30, by decide⟩) l.val)
          (Online.valueAt u (c1Col32 base_coeffs d_coeffs ⟨31, by decide⟩) l.val) := by
  have h928 : slice bs (928 * i.val) 928 =
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt := by
    rw [hbs]; exact openingBytes_slice_eq _ _ _ _ _ _ _ _ _ lines i
  have h1 : (c1LeafBytes (c1Col32 base_coeffs d_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 512 := by
    unfold c1LeafBytes; exact List.length_ofFn
  have h2 : (c2LeafBytes (c2Col10 h1_coeffs h2_coeffs) (Exchange.line (lines i)).val (Exchange.line (lines i)).isLt).length = 160 := by
    unfold c2LeafBytes; exact List.length_ofFn
  have hwc1 : ∀ (k : ℕ) (hk : k < 128),
      Payload.word bs (928 * i.val + 4 * k) =
        (Online.valueAt (Exchange.line (lines i)) (c1Col32 base_coeffs d_coeffs (Fin.ofNat 32 k)) (k / 32)).val := by
    intro k hk
    rw [← word_take_drop_eq (xs := bs) (off := 928 * i.val) (len := 928) (k := 4 * k) (by omega)]
    change Payload.word (slice bs (928 * i.val) 928) (4 * k) = _
    rw [h928]; unfold openingBytes
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [word_append_left' (by rw [h1]; omega)]
    exact c1LeafBytes_word _ _ _ k hk
  have hwc2 : ∀ (k : ℕ) (hk : k < 40),
      Payload.word bs (928 * i.val + 512 + 4 * k) =
        (Online.valueAt (Exchange.line (lines i)) (c2Col10 h1_coeffs h2_coeffs (Fin.ofNat 10 k)) (k / 10)).val := by
    intro k hk
    rw [Nat.add_assoc, ← word_take_drop_eq (xs := bs) (off := 928 * i.val) (len := 928) (k := 512 + 4 * k) (by omega)]
    change Payload.word (slice bs (928 * i.val) 928) (512 + 4 * k) = _
    rw [h928]; unfold openingBytes
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [word_append_right' (by rw [h1]; omega), h1, show 512 + 4 * k - 512 = 4 * k by omega]
    rw [word_append_left' (by rw [h2]; omega)]
    exact c2LeafBytes_word _ _ _ k hk
  unfold openingWord
  by_cases hc : col.val < 27
  · simp only [hc, ↓reduceIte, ↓reduceDIte]
    have hpos : 928 * i.val + 128 * l.val + 4 * col.val = 928 * i.val + 4 * (32 * l.val + col.val) := by omega
    rw [hpos, hwc1 (32 * l.val + col.val) (by omega)]
    have hfn : Fin.ofNat 32 (32 * l.val + col.val) = ⟨col.val, by omega⟩ := Fin.ext (by simp [Fin.ofNat]; omega)
    have hdv : (32 * l.val + col.val) / 32 = l.val := by omega
    rw [hfn, hdv, ZMod.natCast_zmod_val]
  · by_cases hc2 : col.val < 29
    · simp only [hc, hc2, ↓reduceIte, ↓reduceDIte, readExtAt]
      have hterm : ∀ (r : ℕ) (hr : r < 5),
          (Payload.word bs (928 * i.val + 512 + 40 * l.val + 20 * (col.val - 27) + 4 * r) : M) =
            Online.valueAt (Exchange.line (lines i))
              (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + r, by omega⟩) l.val := fun r hr => by
        have hpos : 928 * i.val + 512 + 40 * l.val + 20 * (col.val - 27) + 4 * r =
            928 * i.val + 512 + 4 * (10 * l.val + 5 * (col.val - 27) + r) := by omega
        rw [hpos, hwc2 (10 * l.val + 5 * (col.val - 27) + r) (by omega), ZMod.natCast_zmod_val]
        have hfn : Fin.ofNat 10 (10 * l.val + 5 * (col.val - 27) + r) = ⟨5 * (col.val - 27) + r, by omega⟩ :=
          Fin.ext (by simp [Fin.ofNat]; omega)
        have hdv : (10 * l.val + 5 * (col.val - 27) + r) / 10 = l.val := by omega
        rw [hfn, hdv]
      have h0 := hterm 0 (by decide)
      have h1' := hterm 1 (by decide)
      have h2' := hterm 2 (by decide)
      have h3' := hterm 3 (by decide)
      have h4' := hterm 4 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      rw [h0, h1', h2', h3', h4']
      rfl
    · simp only [hc, hc2, ↓reduceIte, ↓reduceDIte, readExtAt]
      have hterm : ∀ (r : ℕ) (hr : r < 5),
          (Payload.word bs (928 * i.val + 108 + 128 * l.val + 4 * r) : M) =
            Online.valueAt (Exchange.line (lines i))
              (c1Col32 base_coeffs d_coeffs ⟨27 + r, by omega⟩) l.val := fun r hr => by
        have hpos : 928 * i.val + 108 + 128 * l.val + 4 * r =
            928 * i.val + 4 * (32 * l.val + (27 + r)) := by omega
        rw [hpos, hwc1 (32 * l.val + (27 + r)) (by omega), ZMod.natCast_zmod_val]
        have hfn : Fin.ofNat 32 (32 * l.val + (27 + r)) = ⟨27 + r, by omega⟩ :=
          Fin.ext (by simp [Fin.ofNat]; omega)
        have hdv : (32 * l.val + (27 + r)) / 32 = l.val := by omega
        rw [hfn, hdv]
      have h0 := hterm 0 (by decide)
      have h1' := hterm 1 (by decide)
      have h2' := hterm 2 (by decide)
      have h3' := hterm 3 (by decide)
      have h4' := hterm 4 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      rw [h0, h1', h2', h3', h4']

/-! ### 5. Batch column linearity: `openingWord` linear combination = `circleLaneEval` -/

private theorem valueAt_eval5_eq (u : Fin V2.Sound.N) (a0 a1 a2 a3 a4 : Online.Column) (l : Lane) :
    let colF : Fin 1024 → F := fun j => eval5 (a0 j) (a1 j) (a2 j) (a3 j) (a4 j)
    let pt := Trial.Domain.factored u.val
    let x : F := algebraMap M F pt.1
    let y : F := algebraMap M F pt.2
    let h (k : Fin 4) : F := ∑ j : Fin 256, colF ⟨4 * j.val + k.val, by omega⟩ *
      algebraMap M F (Concrete.line (2 * pt.1 ^ 2 - 1) j.val 8)
    eval5 (Online.valueAt u a0 l.val) (Online.valueAt u a1 l.val) (Online.valueAt u a2 l.val)
      (Online.valueAt u a3 l.val) (Online.valueAt u a4 l.val) =
      match l.val with
      | 0 => h 0 + y * h 1 + x * h 2 + (x * y) * h 3
      | 1 => h 0 - y * h 1 + x * h 2 - (x * y) * h 3
      | 2 => h 0 - y * h 1 - x * h 2 + (x * y) * h 3
      | _ => h 0 + y * h 1 - x * h 2 - (x * y) * h 3 := by
  intro colF pt x y h
  have hch : ∀ k : Fin 4,
      eval5 (Online.channel u a0 k) (Online.channel u a1 k) (Online.channel u a2 k)
        (Online.channel u a3 k) (Online.channel u a4 k) = h k := fun k => by
    unfold eval5 Online.channel h colF
    simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = eval5 _ _ _ _ _ * _
    unfold eval5; ring
  have hlin : ∀ (s0 s1 s2 s3 : M),
      eval5 (s0 * Online.channel u a0 0 + s1 * Online.channel u a0 1 + s2 * Online.channel u a0 2 + s3 * Online.channel u a0 3)
        (s0 * Online.channel u a1 0 + s1 * Online.channel u a1 1 + s2 * Online.channel u a1 2 + s3 * Online.channel u a1 3)
        (s0 * Online.channel u a2 0 + s1 * Online.channel u a2 1 + s2 * Online.channel u a2 2 + s3 * Online.channel u a2 3)
        (s0 * Online.channel u a3 0 + s1 * Online.channel u a3 1 + s2 * Online.channel u a3 2 + s3 * Online.channel u a3 3)
        (s0 * Online.channel u a4 0 + s1 * Online.channel u a4 1 + s2 * Online.channel u a4 2 + s3 * Online.channel u a4 3) =
      algebraMap M F s0 * h 0 + algebraMap M F s1 * h 1 + algebraMap M F s2 * h 2 + algebraMap M F s3 * h 3 := by
    intro s0 s1 s2 s3
    rw [← hch 0, ← hch 1, ← hch 2, ← hch 3]
    unfold eval5
    simp only [map_add, map_mul]
    ring
  have hval : ∀ (a : Online.Column) (n : ℕ),
      Online.valueAt u a n =
        (if n = 0 then 1 * Online.channel u a 0 + pt.2 * Online.channel u a 1 + pt.1 * Online.channel u a 2 + (pt.1 * pt.2) * Online.channel u a 3
        else if n = 1 then 1 * Online.channel u a 0 + (-pt.2) * Online.channel u a 1 + pt.1 * Online.channel u a 2 + (-(pt.1 * pt.2)) * Online.channel u a 3
        else if n = 2 then 1 * Online.channel u a 0 + (-pt.2) * Online.channel u a 1 + (-pt.1) * Online.channel u a 2 + (pt.1 * pt.2) * Online.channel u a 3
        else 1 * Online.channel u a 0 + pt.2 * Online.channel u a 1 + (-pt.1) * Online.channel u a 2 + (-(pt.1 * pt.2)) * Online.channel u a 3) := by
    intro a n; unfold Online.valueAt; dsimp only [pt]; split_ifs <;> ring
  rw [hval a0, hval a1, hval a2, hval a3, hval a4]
  fin_cases l
  · simp only [Fin.val_zero, ↓reduceIte]; rw [hlin]; simp only [map_one, map_mul, x, y]; ring
  · simp only [Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; rw [hlin]; simp only [map_one, map_neg, map_mul, x, y]; ring
  · simp only [Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rw [hlin]; simp only [map_one, map_neg, map_mul, x, y]; ring
  · simp only [show (3 : Lane).val = 3 from rfl, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rw [hlin]; simp only [map_one, map_neg, map_mul, x, y]; ring

theorem opening_batch_eq_circleLaneEval (O : Bytes → Block)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1f : Fin 256 → G) (s1 s2 sf : Block) (lines : Fin 21 → Line₁)
    (bs : Bytes)
    (hbs : bs = (List.ofFn fun j : Fin 21 =>
      openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf
        (Exchange.line (lines j)).val (Exchange.line (lines j)).isLt).flatten)
    (g : Array Decic 30#usize)
    (hg0 : absG (g.val[0]'(by rw [g.property]; decide)) = 1)
    (batch : Fin 1024 → G)
    (hbatch : ∀ j : Fin 1024,
      batch j =
        (∑ c : Fin 27, absG (g.val[c.val]'(by rw [g.property]; change c.val < 30; omega)) *
          algebraMap M G (absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
            rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))) +
        absG (g.val[27]'(by rw [g.property]; decide)) * algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt))) +
        absG (g.val[28]'(by rw [g.property]; decide)) * algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt))) +
        absG (g.val[29]'(by rw [g.property]; decide)) * algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))))
    (i : Fin 21) (l : Lane) :
    algebraMap F G (openingWord bs i l 0) +
      ∑ j : Fin 29, absG (g.val[j.val + 1]?.getD Decic.ZERO) * algebraMap F G (openingWord bs i l j.succ) =
    circleLaneEval (lines i) batch l := by
  have hcol_eval : ∀ (col : Col),
      algebraMap F G (openingWord bs i l col) =
        circleLaneEval (lines i)
          (fun j : Fin 1024 =>
            if hc : col.val < 27 then
              algebraMap M G (absM31 ((base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
                rw [(base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)))
            else if col.val = 27 then
              algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
            else if col.val = 28 then
              algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
            else
              algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))) l := by
    intro col
    rw [openingBytes_openingWord_eq O base_coeffs h1_coeffs h2_coeffs d_coeffs q1f s1 s2 sf lines bs hbs i l col]
    dsimp only
    by_cases hc : col.val < 27
    · simp only [hc, ↓reduceDIte, algebraMap_M_G_eq]
      have hc1 : ∀ j : Fin 1024, c1Col32 base_coeffs d_coeffs ⟨col.val, by omega⟩ j =
          absM31 ((base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
            rw [(base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)) := by
        intro j; unfold c1Col32; simp [hc]
      have hch : ∀ k : Fin 4,
          algebraMap M G (Online.channel (Exchange.line (lines i)) (c1Col32 base_coeffs d_coeffs ⟨col.val, by omega⟩) k) =
            circleChannel (lines i) (fun j => algebraMap M G (c1Col32 base_coeffs d_coeffs ⟨col.val, by omega⟩ j)) k := fun k => by
        unfold Online.channel circleChannel Trial.Domain.node
        simp only [map_sum, map_mul]
      have hfn : (fun j : Fin 1024 => algebraMap M G (c1Col32 base_coeffs d_coeffs ⟨col.val, by omega⟩ j)) =
          (fun j : Fin 1024 => algebraMap M G (absM31 ((base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
            rw [(base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)))) := by
        funext j; rw [hc1 j]
      fin_cases l <;>
        simp only [Online.valueAt, circleLaneEval, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Lane).val = 3 from rfl, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          map_add, map_sub, map_mul, hch, hfn]
    · by_cases hc2 : col.val < 29
      · simp only [hc, hc2, ↓reduceDIte]
        have hve := valueAt_eval5_eq (Exchange.line (lines i))
          (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 0, by omega⟩)
          (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 1, by omega⟩)
          (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 2, by omega⟩)
          (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 3, by omega⟩)
          (c2Col10 h1_coeffs h2_coeffs ⟨5 * (col.val - 27) + 4, by omega⟩) l
        rw [hve]
        have hcol27_or_28 : col.val = 27 ∨ col.val = 28 := by omega
        rcases hcol27_or_28 with h27 | h28
        · simp only [h27, ↓reduceIte]
          have hf_eq : ∀ j : Fin 1024,
              eval5 (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 0, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 1, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 2, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 3, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 4, by omega⟩ j) =
              absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)) := fun j => by
            unfold c2Col10 absF limb; simp
          have hch : ∀ k : Fin 4,
              algebraMap F G (∑ j : Fin 256,
                eval5 (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 0, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 1, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 2, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 3, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (27 - 27) + 4, by omega⟩ ⟨4 * j.val + k.val, by omega⟩) *
                algebraMap M F (Concrete.line (2 * (Domain.factored (Exchange.line (lines i)).val).1 ^ 2 - 1) j.val 8)) =
              circleChannel (lines i) (fun j => algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))) k := fun k => by
            unfold circleChannel Trial.Domain.node
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, hf_eq, algebraMap_M_G_eq]
          fin_cases l <;>
            (dsimp only; simp only [circleLaneEval, map_add, map_sub, map_mul, algebraMap_M_G_eq]; rw [hch 0, hch 1, hch 2, hch 3])
        · simp only [h28, show (28 : ℕ) ≠ 27 by decide, ↓reduceIte]
          have hf_eq : ∀ j : Fin 1024,
              eval5 (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 0, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 1, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 2, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 3, by omega⟩ j)
                (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 4, by omega⟩ j) =
              absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)) := fun j => by
            unfold c2Col10 absF limb; simp
          have hch : ∀ k : Fin 4,
              algebraMap F G (∑ j : Fin 256,
                eval5 (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 0, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 1, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 2, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 3, by omega⟩ ⟨4 * j.val + k.val, by omega⟩)
                  (c2Col10 h1_coeffs h2_coeffs ⟨5 * (28 - 27) + 4, by omega⟩ ⟨4 * j.val + k.val, by omega⟩) *
                algebraMap M F (Concrete.line (2 * (Domain.factored (Exchange.line (lines i)).val).1 ^ 2 - 1) j.val 8)) =
              circleChannel (lines i) (fun j => algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))) k := fun k => by
            unfold circleChannel Trial.Domain.node
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, hf_eq, algebraMap_M_G_eq]
          fin_cases l <;>
            (dsimp only; simp only [circleLaneEval, map_add, map_sub, map_mul, algebraMap_M_G_eq]; rw [hch 0, hch 1, hch 2, hch 3])
      · have h29 : col.val = 29 := by omega
        simp only [hc, hc2, ↓reduceDIte]
        have hve := valueAt_eval5_eq (Exchange.line (lines i))
          (c1Col32 base_coeffs d_coeffs ⟨27, by decide⟩)
          (c1Col32 base_coeffs d_coeffs ⟨28, by decide⟩)
          (c1Col32 base_coeffs d_coeffs ⟨29, by decide⟩)
          (c1Col32 base_coeffs d_coeffs ⟨30, by decide⟩)
          (c1Col32 base_coeffs d_coeffs ⟨31, by decide⟩) l
        rw [hve]
        have hf_eq : ∀ j : Fin 1024,
            eval5 (c1Col32 base_coeffs d_coeffs ⟨27, by decide⟩ j)
              (c1Col32 base_coeffs d_coeffs ⟨28, by decide⟩ j)
              (c1Col32 base_coeffs d_coeffs ⟨29, by decide⟩ j)
              (c1Col32 base_coeffs d_coeffs ⟨30, by decide⟩ j)
              (c1Col32 base_coeffs d_coeffs ⟨31, by decide⟩ j) =
            absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)) := fun j => by
          unfold c1Col32 absF limb; simp
        have hch : ∀ k : Fin 4,
            algebraMap F G (∑ j : Fin 256,
              eval5 (c1Col32 base_coeffs d_coeffs ⟨27, by decide⟩ ⟨4 * j.val + k.val, by omega⟩)
                (c1Col32 base_coeffs d_coeffs ⟨28, by decide⟩ ⟨4 * j.val + k.val, by omega⟩)
                (c1Col32 base_coeffs d_coeffs ⟨29, by decide⟩ ⟨4 * j.val + k.val, by omega⟩)
                (c1Col32 base_coeffs d_coeffs ⟨30, by decide⟩ ⟨4 * j.val + k.val, by omega⟩)
                (c1Col32 base_coeffs d_coeffs ⟨31, by decide⟩ ⟨4 * j.val + k.val, by omega⟩) *
              algebraMap M F (Concrete.line (2 * (Domain.factored (Exchange.line (lines i)).val).1 ^ 2 - 1) j.val 8)) =
            circleChannel (lines i) (fun j => algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))) k := fun k => by
          unfold circleChannel Trial.Domain.node
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, hf_eq, algebraMap_M_G_eq]
        simp only [h29, show ¬(29 < 27) by decide, show (29 : ℕ) ≠ 27 by decide, show (29 : ℕ) ≠ 28 by decide, ↓reduceDIte, ↓reduceIte]
        fin_cases l <;>
          (dsimp only; simp only [circleLaneEval, map_add, map_sub, map_mul, algebraMap_M_G_eq]; rw [hch 0, hch 1, hch 2, hch 3])
  have hsum30 : algebraMap F G (openingWord bs i l 0) +
      ∑ j : Fin 29, absG (g.val[j.val + 1]?.getD Decic.ZERO) * algebraMap F G (openingWord bs i l j.succ) =
      ∑ col : Fin 30, absG (g.val[col.val]'(by rw [g.property]; exact col.isLt)) *
        algebraMap F G (openingWord bs i l col) := by
    symm
    rw [Fin.sum_univ_succ]
    have h0 : g.val[(0 : Fin 30).val]'(by rw [g.property]; exact (0 : Fin 30).isLt) =
        g.val[0]'(by rw [g.property]; decide) := rfl
    rw [h0, hg0, one_mul]
    apply congrArg (algebraMap F G (openingWord bs i l 0) + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    apply congrArg (· * algebraMap F G (openingWord bs i l j.succ))
    apply congrArg absG
    rw [List.getElem?_eq_getElem (by rw [g.property]; change j.val + 1 < 30; omega), Option.getD_some]
    rfl
  rw [hsum30]
  have hlin_lane : ∀ (f : Fin 30 → Fin 1024 → G) (c : Fin 30 → G),
      (∑ col : Fin 30, c col * circleLaneEval (lines i) (f col) l) =
        circleLaneEval (lines i) (fun j => ∑ col : Fin 30, c col * f col j) l := by
    intro f c
    have hch_lin : ∀ k : Fin 4,
        (∑ col : Fin 30, c col * circleChannel (lines i) (f col) k) =
          circleChannel (lines i) (fun j => ∑ col : Fin 30, c col * f col j) k := fun k => by
      unfold circleChannel
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun col _ => by ring
    have hpull : ∀ (s : G) (k : Fin 4),
        (∑ col : Fin 30, c col * (s * circleChannel (lines i) (f col) k)) =
          s * circleChannel (lines i) (fun j => ∑ col : Fin 30, c col * f col j) k := fun s k => by
      rw [← hch_lin k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    fin_cases l <;>
      simp only [circleLaneEval, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hch_lin, hpull]
  calc (∑ col : Fin 30, absG (g.val[col.val]'(by rw [g.property]; exact col.isLt)) *
          algebraMap F G (openingWord bs i l col))
      = ∑ col : Fin 30, absG (g.val[col.val]'(by rw [g.property]; exact col.isLt)) *
          circleLaneEval (lines i) (fun j =>
            if hc : col.val < 27 then
              algebraMap M G (absM31 ((base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
                rw [(base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)))
            else if col.val = 27 then
              algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
            else if col.val = 28 then
              algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
            else
              algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)))) l := by
        refine Finset.sum_congr rfl fun col _ => by rw [hcol_eval col]
    _ = circleLaneEval (lines i) (fun j => ∑ col : Fin 30,
          absG (g.val[col.val]'(by rw [g.property]; exact col.isLt)) *
          (if hc : col.val < 27 then
            algebraMap M G (absM31 ((base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
              rw [(base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)))
          else if col.val = 27 then
            algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
          else if col.val = 28 then
            algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
          else
            algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))))) l :=
        hlin_lane _ _
    _ = circleLaneEval (lines i) batch l := by
        congr 1; funext j; rw [hbatch j]
        let Fk (k : ℕ) : G :=
          if h30 : k < 30 then
            absG (g.val[k]'(by rw [g.property]; exact h30)) *
            (if hc : k < 27 then
              algebraMap M G (absM31 ((base_coeffs.val[k]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
                rw [(base_coeffs.val[k]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)))
            else if k = 27 then
              algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
            else if k = 28 then
              algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
            else
              algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))))
          else 0
        have hstep : (∑ col : Fin 30,
            absG (g.val[col.val]'(by rw [g.property]; exact col.isLt)) *
            (if hc : col.val < 27 then
              algebraMap M G (absM31 ((base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
                rw [(base_coeffs.val[col.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt)))
            else if col.val = 27 then
              algebraMap F G (absF (h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)))
            else if col.val = 28 then
              algebraMap F G (absF (h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)))
            else
              algebraMap F G (absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))))) =
            ∑ k ∈ Finset.range 30, Fk k := by
          rw [← Fin.sum_univ_eq_sum_range (n := 30) Fk]
          refine Finset.sum_congr rfl fun col _ => by simp only [Fk, col.isLt, ↓reduceDIte]
        rw [hstep, Finset.sum_range_succ (n := 29), Finset.sum_range_succ (n := 28), Finset.sum_range_succ (n := 27)]
        simp only [Fk, show 27 < 30 by decide, show 28 < 30 by decide, show 29 < 30 by decide,
          show ¬(27 < 27) by decide, show ¬(28 < 27) by decide, show ¬(29 < 27) by decide,
          show (28 : ℕ) ≠ 27 by decide, show (29 : ℕ) ≠ 27 by decide, show (29 : ℕ) ≠ 28 by decide,
          ↓reduceDIte, ↓reduceIte]
        rw [← Fin.sum_univ_eq_sum_range (n := 27)]
        apply congrArg (fun s => s + _ + _ + _)
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [show c.val < 30 by omega, c.isLt, ↓reduceDIte]

/-! ### 6. Relation-round polynomial recovery and certificate weights (`rel0`, `qry0`) -/

private theorem fin4_sum_zero_or_four (s t : Fin 4) :
    (s.val + (4 - t.val) % 4 = 0 ∨ s.val + (4 - t.val) % 4 = 4) ↔ s = t := by
  revert s t; decide

private theorem fin4_sum_not_both (s t : Fin 4) :
    ¬ (s.val + (4 - t.val) % 4 = 0 ∧ s.val + (4 - t.val) % 4 = 4) := by
  revert s t; decide

theorem roundPolyG_c0_add_c4 (m : ℕ) (q w : ℕ → G) :
    roundPolyG m q w 0 + roundPolyG m q w 4 =
      (∑ j ∈ Finset.range (4 * m), q j * w j) * (4 : G)⁻¹ := by
  unfold roundPolyG
  rw [← mul_add, ← Finset.sum_add_distrib, mul_comm _ (4 : G)⁻¹]
  congr 1
  have hsplit : ∑ j ∈ Finset.range (4 * m), q j * w j =
      ∑ k ∈ Finset.range m, ∑ s : Fin 4, q (4 * k + s.val) * w (4 * k + s.val) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, Finset.sum_range_add, Finset.sum_range_succ (n := m), ih,
        ← Fin.sum_univ_eq_sum_range (n := 4)]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single s]
  · by_cases h0 : s.val + (4 - s.val) % 4 = 0
    · have h4 : s.val + (4 - s.val) % 4 ≠ 4 := fun hc => fin4_sum_not_both s s ⟨h0, hc⟩
      simp only [h0, h4, show (0 : ℕ) ≠ 4 by decide, ↓reduceIte, add_zero]
    · have h4 : s.val + (4 - s.val) % 4 = 4 :=
        ((fin4_sum_zero_or_four s s).mpr rfl).resolve_left h0
      simp only [h0, h4, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
  · intro t _ hne
    have hboth : s.val + (4 - t.val) % 4 ≠ 0 ∧ s.val + (4 - t.val) % 4 ≠ 4 := by
      have h : ¬ (s.val + (4 - t.val) % 4 = 0 ∨ s.val + (4 - t.val) % 4 = 4) :=
        fun h => hne ((fin4_sum_zero_or_four s t).mp h).symm
      exact not_or.mp h
    simp only [hboth.1, hboth.2, ↓reduceIte, add_zero]
  · intro hm; exact absurd (Finset.mem_univ s) hm

theorem roundPolyG_horner_eval (m : ℕ) (q w : ℕ → G) (α : G) :
    roundPolyG m q w 0 + α * (roundPolyG m q w 1 + α * (roundPolyG m q w 2 +
      α * (roundPolyG m q w 3 + α * (roundPolyG m q w 4 + α * (roundPolyG m q w 5 +
        α * roundPolyG m q w 6))))) =
    ∑ k ∈ Finset.range m, foldGVal q α false k * foldGVal w α true k := by
  unfold roundPolyG foldGVal
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.add_zero]
  norm_num
  ring

theorem foldGVal_dualWeight_twice_eq_relationWeight (p : Points) (j : ℕ) :
    foldGVal (foldGVal (dualWeight p) p.alpha true) p.beta true j =
      Online.Wire.relationWeight p j := by
  unfold foldGVal Online.Wire.relationWeight
  simp only [↓reduceIte, div_eq_mul_inv]
  have h16 : (4 : G)⁻¹ * (4 : G)⁻¹ = (16 : G)⁻¹ := by
    rw [← mul_inv]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hidx : ∀ a b : ℕ, 4 * (4 * j + b) + a = 16 * j + (4 * b + a) := fun a b => by omega
  simp only [show 4 * (4 * j) = 16 * j by omega,
    show 4 * (4 * j) + 1 = 16 * j + 1 by omega,
    show 4 * (4 * j) + 2 = 16 * j + 2 by omega,
    show 4 * (4 * j) + 3 = 16 * j + 3 by omega,
    show 4 * (4 * j + 1) = 16 * j + 4 by omega,
    show 4 * (4 * j + 1) + 1 = 16 * j + 5 by omega,
    show 4 * (4 * j + 1) + 2 = 16 * j + 6 by omega,
    show 4 * (4 * j + 1) + 3 = 16 * j + 7 by omega,
    show 4 * (4 * j + 2) = 16 * j + 8 by omega,
    show 4 * (4 * j + 2) + 1 = 16 * j + 9 by omega,
    show 4 * (4 * j + 2) + 2 = 16 * j + 10 by omega,
    show 4 * (4 * j + 2) + 3 = 16 * j + 11 by omega,
    show 4 * (4 * j + 3) = 16 * j + 12 by omega,
    show 4 * (4 * j + 3) + 1 = 16 * j + 13 by omega,
    show 4 * (4 * j + 3) + 2 = 16 * j + 14 by omega,
    show 4 * (4 * j + 3) + 3 = 16 * j + 15 by omega]
  rw [← h16]
  norm_num
  ring

theorem rel0_eq_relationWeight (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, zs q = ((1 - p.t q ^ 2) / (1 + p.t q ^ 2), 2 * p.t q / (1 + p.t q ^ 2)))
    (j : ℕ) (hj : j < 64) :
    (∑ k : Fin 8, dualRawWeightG p.x zs k.val j p.alpha p.beta * algebraMap F G (p.kappa ^ k.val)) =
      Online.Wire.relationWeight p j := by
  unfold dualRawWeightG Online.Wire.relationWeight
  simp only [Finset.sum_mul, Finset.mul_sum, one_div]
  rw [Finset.sum_comm, div_eq_mul_inv, mul_comm _ (16 : G)⁻¹, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (n := 16)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs16 : 16 * j + s.val < 1024 := by omega
  have hperm : ∀ r : ℕ, r < 4 → permVal r = (4 - r) % 4 := fun r hr => by
    unfold permVal; interval_cases r <;> decide
  have hp1 : permVal (s.val % 4) = (4 - s.val % 4) % 4 := hperm (s.val % 4) (Nat.mod_lt _ (by decide))
  have hp2 : permVal (s.val / 4) = (4 - s.val / 4) % 4 := hperm (s.val / 4) (by omega)
  have hdw : dualWeight p (16 * j + s.val) =
      ∑ k : Fin 8, algebraMap F G (rawWeightF p.x zs k.val (16 * j + s.val)) * algebraMap F G (p.kappa ^ k.val) := by
    rw [← combinedWeightF_eq_dualWeight p zs hzs (16 * j + s.val) hs16]
    unfold combinedWeightF
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul]
  rw [hp1, hp2, hdw, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem qry0_eq_queryWeight (z : Trial.Pool) (e : Fin orderF ≃ F) (rawP : Online.Prefix)
    (lines : Fin 21 → Line₁) (hlines : ∀ i : Fin 21, lines i = Trial.Lines.sequence z i.rev)
    (j : ℕ) :
    (∑ i : Fin 21, algebraMap F G (Online.Wire.scalar e rawP 222 ^ i.val) *
      algebraMap M G (Concrete.line (replayNode (Exchange.line (lines i)).val) j 6)) =
    Online.Wire.queryWeight z e rawP j := by
  unfold Online.Wire.queryWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hlines i, line_node_4m_eq_replayNode (lines i) j]

#print axioms line_node_4m_eq_replayNode
#print axioms circle_inv_cancel
#print axioms line_inv_cancel
#print axioms line_sums_and_cubic_g_refines
#print axioms opening_batch_eq_circleLaneEval
#print axioms roundPolyG_c0_add_c4
#print axioms roundPolyG_horner_eval
#print axioms rel0_eq_relationWeight
#print axioms qry0_eq_queryWeight

end V2.Coupling.Fifteen.Arith
