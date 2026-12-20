import Cost.NonVacuity
import Geom.Soundness

/-!
# Independent Referee Probes for `docs/v2-128/lean436/Cost/*` and `XCOST.md`

Checks:
1. Full statements and axioms of all headline theorems in `Cost/`.
2. `Cost.NonVacuity.v2Geometry` cannot satisfy `Codes` (`cost_v2Geometry_not_codes`),
   and its `nodes.z 0` disagrees with the real `V2.Sound.Geom.v2Geometry.nodes.z 0`
   by one doubling (`nonvacuity_zNode_ne_geom`).
3. The real `V2.Sound.Geom.v2Geometry` (with proved `v2Codes`) cannot satisfy
   `RealizesGeometry` for ANY factor tables `tableA`, `tableB`
   (`geom_v2Geometry_not_realizes`), proving that `costed_transform` and
   `costed_byteOracle` cannot be instantiated on `V2.Sound.Geom.v2Geometry`.
4. Non-vacuity witnesses in `Cost/NonVacuity.lean` are degenerate / fail
   preconditions: `sampleWitness` fails `Payment.relation` (`nonvacuity_sampleWitness_invalid`),
   `log21`/`sampleRoots` fail `Paths` (`nonvacuity_log21_no_paths`), and `sampleAug`
   is the identity matrix on the left (`nonvacuity_sampleAug_left_identity`).
5. Exact `F5.mulM` and `G10.mulM` `(fieldAdd, fieldMul)` coordinates contradict
   the swapped figures printed in `XCOST.md` §1 (`xcost_table1_exact_costs`).
6. `ConcreteLayout` callbacks are completely unmetered in `CostM`
   (`concreteLayout_unmetered`).
-/

namespace V2.Cost.Referee

open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost.Security
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-! ### 1. Headline theorem signatures -/

#check @V2.Cost.extractCoreM_cost_le
#check @V2.Cost.extractCostM_bound
#check @V2.Cost.extractCostM_total_bound
#check @V2.Cost.perAcceptanceCost_exact
#check @V2.Cost.extractCoreM_eq_dense_run
#check @V2.Cost.extractCostM_eq_metered_recover
#check @V2.Cost.costed_excluded
#check @V2.Cost.costed_transform
#check @V2.Cost.costed_byteOracle
#check @V2.Cost.Security.fresh_submission_133_bits
#check @V2.Cost.Security.adaptive_power_bound
#check @V2.Cost.Security.adaptive_Q64_bound
#check @V2.Cost.Security.adaptive_Q80_bound
#check @V2.Cost.Security.adaptive_Q96_bound
#check @V2.Cost.Security.adaptive_Q120_bound
#check @V2.Cost.Security.adaptive_Q96_k40_bound
#check @V2.Cost.Security.multi_extraction_safe_below_crossing

/-! ### 2. `Cost.NonVacuity.v2Geometry` fails `Codes` and disagrees with `Geom.v2Geometry` -/

private theorem expand256M_zero_eq_one (fs : Fin 8 → M) :
    (expand256M fs).val 0 = 1 := by
  have hstep : ∀ (n : ℕ) (hn : 0 < n) (f : M) (prev : Fin n → M),
      prev ⟨0, hn⟩ = 1 → (expandLevelM n f prev).val ⟨0, by omega⟩ = 1 := by
    intro n hn f prev hprev
    simp only [expandLevelM, bind_val, mk_pure_val, hn, ↓reduceDIte, hprev]
  have hf0 : (finProdFinEquiv (0 : Mid)).val = 0 := rfl
  change (expand256M fs).val (0 : Mid) = 1
  unfold expand256M
  simp only [bind_val, mk_pure_val, readAt]
  have hcast : finProdFinEquiv (0 : Mid) = ⟨0, by decide⟩ := Fin.ext hf0
  rw [hcast]
  exact hstep 128 (by decide) _ _ (hstep 64 (by decide) _ _ (hstep 32 (by decide) _ _
    (hstep 16 (by decide) _ _ (hstep 8 (by decide) _ _ (hstep 4 (by decide) _ _
      (hstep 2 (by decide) _ _ (hstep 1 (by decide) _ _ rfl)))))))

theorem cost_v2Geometry_not_codes :
    ¬ Codes V2.Cost.NonVacuity.v2Geometry := by
  intro C
  let D := V2.Cost.NonVacuity.v2Geometry
  let c : IOP.Row → G := Pi.single ((0 : Mid), (0 : Lane)) (1 : G)
  have hloc := C.first.localEval c (0, 0) 0
  have hcircle : D.circle.poly c = 0 := rfl
  have hlhs : D.inv₀ (0, 0) (fun k => (D.circle.poly c).eval (D.nodes.x ((0, 0), k))) 0 = 0 := by
    rw [hcircle]
    simp only [eval_zero]
    have h0 := V2.Cost.NonVacuity.v2Geometry_realizes.inv0_base (0, 0) (fun _ => (0 : M)) 0
    have hz : (fun _ : Lane => algebraMap F G (algebraMap M F (0 : M))) = (fun _ => (0 : G)) := by
      funext _; simp
    rw [hz] at h0
    rw [h0]
    have hc0 : (circleInv4M (fibreGeomM V2.Cost.NonVacuity.v2TableA V2.Cost.NonVacuity.v2TableB (0, 0)).val.circleSc
        (fun _ => (0 : M))).val 0 = 0 := by
      rw [(circleInv4M_val _ _).1]; ring
    rw [hc0, map_zero, map_zero]
  have hfun : (fun t : Mid => c (t, 0)) = Pi.single (0 : Mid) (1 : G) := by
    funext t
    by_cases ht : t = 0
    · subst ht; simp [c]
    · have hne : (t, (0 : Lane)) ≠ ((0 : Mid), (0 : Lane)) := fun h => ht (congrArg Prod.fst h)
      simp [c, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ht]
  have hrhs : (D.line.poly (fun t => c (t, 0))).eval (D.nodes.y (0, 0)) = 1 := by
    rw [hfun, V2.Cost.NonVacuity.v2Geometry_realizes.linePoly_eq (0, 0) 0, expand256M_zero_eq_one,
      map_one, map_one]
  rw [hlhs, hrhs] at hloc
  exact zero_ne_one hloc

/-! ### 3. Real `V2.Sound.Geom.v2Geometry` cannot satisfy `RealizesGeometry` for ANY tables -/

private theorem sq_step {a b : M} (h : a * a = b) : a ^ 2 = b := by
  rw [sq, h]

private theorem pow512_of_sq9 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : M}
    (h1 : a0 * a0 = a1) (h2 : a1 * a1 = a2) (h3 : a2 * a2 = a3)
    (h4 : a3 * a3 = a4) (h5 : a4 * a4 = a5) (h6 : a5 * a5 = a6)
    (h7 : a6 * a6 = a7) (h8 : a7 * a7 = a8) (h9 : a8 * a8 = a9) :
    a0 ^ 512 = a9 := by
  have s1 : a0 ^ 2 = a1 := sq_step h1
  have s2 : a0 ^ 4 = a2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, s1]; exact sq_step h2
  have s3 : a0 ^ 8 = a3 := by rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, s2]; exact sq_step h3
  have s4 : a0 ^ 16 = a4 := by rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, s3]; exact sq_step h4
  have s5 : a0 ^ 32 = a5 := by rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, s4]; exact sq_step h5
  have s6 : a0 ^ 64 = a6 := by rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, s5]; exact sq_step h6
  have s7 : a0 ^ 128 = a7 := by rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, s6]; exact sq_step h7
  have s8 : a0 ^ 256 = a8 := by rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, s7]; exact sq_step h8
  rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, s8]; exact sq_step h9

private theorem geom_fibrePt_zero :
    V2.Sound.Geom.fibrePt (0, 0) = ((212706801 : M), (1223819887 : M)) := by
  have hexp : V2.Sound.Geom.fibreExp (0, 0) = 2 ^ 7 := by
    unfold V2.Sound.Geom.fibreExp V2.Sound.Geom.fibreIdx
    have h0 : (Exchange.line ((0 : Line₂), (0 : Lane))).val = 0 := rfl
    rw [h0]
    have hrev : V2.ZK.Honest.Trial.Domain.rev 21 0 = 0 := by decide
    rw [hrev]; norm_num
  rw [V2.Sound.Geom.fibrePt, hexp]
  have hsq (a b c d : M)
      (h1 : a * a - b * b = c) (h2 : a * b + b * a = d) :
      V2.Sound.Geom.sqPoint (a, b) = (c, d) := by
    ext <;> simp [V2.Sound.Geom.sqPoint, V2.ZK.Honest.Trial.Domain.mul, h1, h2]
  have p0 : V2.ZK.Honest.Trial.Domain.power (2 ^ 0) = ((2 : M), (1268011823 : M)) := by
    simpa [V2.ZK.Honest.Trial.Domain.g] using V2.Sound.Geom.power_one
  have p1 : V2.ZK.Honest.Trial.Domain.power (2 ^ 1) = ((7 : M), (777079998 : M)) := by
    rw [V2.Sound.Geom.power_two_pow_succ, p0]; exact hsq _ _ _ _ (by decide) (by decide)
  have p2 : V2.ZK.Honest.Trial.Domain.power (2 ^ 2) = ((97 : M), (141701737 : M)) := by
    rw [V2.Sound.Geom.power_two_pow_succ, p1]; exact hsq _ _ _ _ (by decide) (by decide)
  have p3 : V2.ZK.Honest.Trial.Domain.power (2 ^ 3) = ((18817 : M), (1720333214 : M)) := by
    rw [V2.Sound.Geom.power_two_pow_succ, p2]; exact hsq _ _ _ _ (by decide) (by decide)
  have p4 : V2.ZK.Honest.Trial.Domain.power (2 ^ 4) = ((708158977 : M), (683185920 : M)) := by
    rw [V2.Sound.Geom.power_two_pow_succ, p3]; exact hsq _ _ _ _ (by decide) (by decide)
  have p5 : V2.ZK.Honest.Trial.Domain.power (2 ^ 5) = ((334835419 : M), (1444967316 : M)) := by
    rw [V2.Sound.Geom.power_two_pow_succ, p4]; exact hsq _ _ _ _ (by decide) (by decide)
  have p6 : V2.ZK.Honest.Trial.Domain.power (2 ^ 6) = ((2042371533 : M), (1362265296 : M)) := by
    rw [V2.Sound.Geom.power_two_pow_succ, p5]; exact hsq _ _ _ _ (by decide) (by decide)
  rw [V2.Sound.Geom.power_two_pow_succ, p6]; exact hsq _ _ _ _ (by decide) (by decide)

private theorem geom_inv0_ones_0 :
    V2.Sound.Geom.v2Geometry.inv₀ (0, 0) (fun _ => (1 : G)) 0 ≠ 1 := by
  intro h
  set d0 : M := (1 + (V2.Sound.Geom.tNode ((0, 0), 0)) ^ 2) ^ 512
  set d1 : M := (1 + (V2.Sound.Geom.tNode ((0, 0), 1)) ^ 2) ^ 512
  set d2 : M := (1 + (V2.Sound.Geom.tNode ((0, 0), 2)) ^ 2) ^ 512
  set d3 : M := (1 + (V2.Sound.Geom.tNode ((0, 0), 3)) ^ 2) ^ 512
  have hds : ∀ s : Lane,
      (1 + (V2.Sound.Geom.toG (V2.Sound.Geom.tNode ((0, 0), s))) ^ 2) ^ 512 =
        V2.Sound.Geom.toG ((1 + (V2.Sound.Geom.tNode ((0, 0), s)) ^ 2) ^ 512) := by
    intro s; simp only [map_pow, map_add, map_one]
  have hval : V2.Sound.Geom.v2Geometry.inv₀ (0, 0) (fun _ => (1 : G)) 0 =
      V2.Sound.Geom.toG ((1 / d0 + 1 / d1 + 1 / d2 + 1 / d3) / (4 : M)) := by
    simp only [V2.Sound.Geom.v2Geometry, V2.Sound.Geom.v2Inv₀, V2.Sound.Geom.inv₀Equiv,
      Equiv.coe_fn_mk, V2.Sound.Geom.inv₀Fun, Fin.val_zero, ↓reduceIte, hds,
      map_div₀, map_add, map_one, map_ofNat]
    rfl
  rw [hval, ← map_one V2.Sound.Geom.toG] at h
  have hM : (1 / d0 + 1 / d1 + 1 / d2 + 1 / d3) / (4 : M) = 1 :=
    V2.Sound.Geom.toG.injective h
  have hst (s : Lane) :
      1 + (V2.Sound.Geom.tNode ((0, 0), s)) ^ 2 =
        (2 : M) / (1 + (V2.Sound.Geom.storedPt ((0, 0), s)).1) :=
    V2.Sound.Geom.one_add_stereo_sq
      (V2.Sound.Geom.storedPt_unit ((0, 0), s))
      (V2.Sound.Geom.one_add_storedPt_fst_ne_zero ((0, 0), s))
  have hx0 : (V2.Sound.Geom.storedPt ((0, 0), 0)).1 = (212706801 : M) := by
    simp [V2.Sound.Geom.storedPt, geom_fibrePt_zero]
  have hx1 : (V2.Sound.Geom.storedPt ((0, 0), 1)).1 = (212706801 : M) := by
    simp [V2.Sound.Geom.storedPt, geom_fibrePt_zero]
  have hx2 : (V2.Sound.Geom.storedPt ((0, 0), 2)).1 = -(212706801 : M) := by
    simp [V2.Sound.Geom.storedPt, geom_fibrePt_zero]
  have hx3 : (V2.Sound.Geom.storedPt ((0, 0), 3)).1 = -(212706801 : M) := by
    simp [V2.Sound.Geom.storedPt, geom_fibrePt_zero]
  have hd0 : d0 = ((2 : M) / (1 + (212706801 : M))) ^ 512 := by simp only [d0, hst 0, hx0]
  have hd1 : d1 = ((2 : M) / (1 + (212706801 : M))) ^ 512 := by simp only [d1, hst 1, hx1]
  have hd2 : d2 = ((2 : M) / (1 + -(212706801 : M))) ^ 512 := by simp only [d2, hst 2, hx2]
  have hd3 : d3 = ((2 : M) / (1 + -(212706801 : M))) ^ 512 := by simp only [d3, hst 3, hx3]
  have h2ne : (2 : M) ≠ 0 := by decide
  have h4ne : (4 : M) ≠ 0 := by decide
  have h2p : ((2 : M) ^ 512) ≠ 0 := pow_ne_zero 512 h2ne
  have hp1 : ((1 + (212706801 : M)) ^ 512) = (1795206593 : M) :=
    pow512_of_sq9 (a0 := 1 + 212706801)
      (a1 := 1709658996) (a2 := 263003731) (a3 := 1001458728) (a4 := 1538912856)
      (a5 := 2052452597) (a6 := 1584027520) (a7 := 1502398685) (a8 := 939028725) (a9 := 1795206593)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hp2 : ((1 + -(212706801 : M)) ^ 512) = (1519709385 : M) :=
    pow512_of_sq9 (a0 := 1 + -(212706801 : M))
      (a1 := 858831792) (a2 := 538149150) (a3 := 1939669771) (a4 := 99886219)
      (a5 := 477513727) (a6 := 1101503693) (a7 := 791515877) (a8 := 539986163) (a9 := 1519709385)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hp2_512 : ((2 : M) ^ 512) = (65536 : M) :=
    pow512_of_sq9 (a0 := 2)
      (a1 := 4) (a2 := 16) (a3 := 256) (a4 := 65536)
      (a5 := 2) (a6 := 4) (a7 := 16) (a8 := 256) (a9 := 65536)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hinv (a : M) : 1 / ((2 : M) / a) ^ 512 = a ^ 512 / (2 : M) ^ 512 := by
    rw [div_pow, one_div_div]
  rw [hd0, hd1, hd2, hd3, hinv, hinv, hp1, hp2, hp2_512] at hM
  have hclear : (4 : M) * (65536 : M) ≠ 0 := by decide
  have hM' := congrArg (fun t => t * ((4 : M) * (65536 : M))) hM
  have h65ne : (65536 : M) ≠ 0 := by decide
  have hL : ((1795206593 : M) / 65536 + 1795206593 / 65536 +
             1519709385 / 65536 + 1519709385 / 65536) / 4 * (4 * 65536) =
            2 * ((1795206593 : M) + 1519709385) := by
    field_simp [h4ne, h65ne]; ring
  rw [hL, one_mul] at hM'
  revert hM'
  decide

theorem geom_v2Geometry_not_realizes
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM) :
    ¬ RealizesGeometry V2.Sound.Geom.v2Geometry tableA tableB := by
  intro hG
  have h0 := hG.inv0_base (0, 0) (fun _ => (1 : M)) 0
  have h1 : (fun _ : Lane => algebraMap F G (algebraMap M F (1 : M))) = (fun _ => (1 : G)) := by
    funext _; simp
  rw [h1] at h0
  have hsc : (fibreGeomM tableA tableB (0, 0)).val.circleSc 0 = (4 : M)⁻¹ := rfl
  have h4ne : (4 : M) ≠ 0 := by decide
  have hc : (circleInv4M (fibreGeomM tableA tableB (0, 0)).val.circleSc (fun _ => (1 : M))).val 0 = 1 := by
    rw [(circleInv4M_val _ _).1, hsc]
    have h4 : ((1 : M) + 1 + (1 + 1)) = 4 := by ring
    rw [h4, mul_inv_cancel₀ h4ne]
  rw [hc, map_one, map_one] at h0
  exact geom_inv0_ones_0 h0

theorem nonvacuity_zNode_ne_geom :
    V2.Cost.NonVacuity.v2Geometry.nodes.z 0 ≠ V2.Sound.Geom.v2Geometry.nodes.z 0 := by
  intro h
  have hgeom : V2.Sound.Geom.zNode 0 = (1022251061 : M) := by
    unfold V2.Sound.Geom.zNode V2.Sound.Geom.lineZ V2.Sound.Geom.lineX V2.Sound.Geom.yNode
    rw [geom_fibrePt_zero]
    decide
  have hcost : V2.Cost.NonVacuity.v2Geometry.nodes.z 0 =
      V2.Sound.Geom.toG (6346213 : M) := by
    change V2.Sound.Geom.toG
      (V2.Cost.NonVacuity.pointPowM V2.Cost.NonVacuity.v2Gen
        (512 + 2048 * V2.Cost.NonVacuity.bitrev 19 0)).1 = _
    have hbr : V2.Cost.NonVacuity.bitrev 19 0 = 0 := by decide
    rw [hbr, Nat.mul_zero, Nat.add_zero]
    have hpow : ∀ n : ℕ, V2.Cost.NonVacuity.pointPowM V2.Cost.NonVacuity.v2Gen n =
        V2.ZK.Honest.Trial.Domain.power n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [V2.Cost.NonVacuity.pointPowM, ih, V2.ZK.Honest.Trial.Domain.power]
        ext <;> simp [V2.Cost.NonVacuity.pointMulM, V2.Cost.NonVacuity.v2Gen,
          V2.ZK.Honest.Trial.Domain.mul, V2.ZK.Honest.Trial.Domain.g]
    have h512 : V2.ZK.Honest.Trial.Domain.power (2 ^ 9) = ((6346213 : M), (905523693 : M)) := by
      have hsq (a b c d : M) (h1 : a * a - b * b = c) (h2 : a * b + b * a = d) :
          V2.Sound.Geom.sqPoint (a, b) = (c, d) := by
        ext <;> simp [V2.Sound.Geom.sqPoint, V2.ZK.Honest.Trial.Domain.mul, h1, h2]
      have p7 : V2.ZK.Honest.Trial.Domain.power (2 ^ 7) = ((212706801 : M), (1223819887 : M)) := by
        have := geom_fibrePt_zero
        unfold V2.Sound.Geom.fibrePt V2.Sound.Geom.fibreExp V2.Sound.Geom.fibreIdx at this
        have h0 : (Exchange.line ((0 : Line₂), (0 : Lane))).val = 0 := rfl
        have hrev : V2.ZK.Honest.Trial.Domain.rev 21 0 = 0 := by decide
        rw [h0, hrev] at this
        simpa using this
      have p8 : V2.ZK.Honest.Trial.Domain.power (2 ^ 8) = ((421007138 : M), (256177860 : M)) := by
        rw [V2.Sound.Geom.power_two_pow_succ, p7]; exact hsq _ _ _ _ (by decide) (by decide)
      rw [V2.Sound.Geom.power_two_pow_succ, p8]; exact hsq _ _ _ _ (by decide) (by decide)
    have h512eq : (512 : ℕ) = 2 ^ 9 := by decide
    rw [h512eq, hpow (2 ^ 9), h512]
  change V2.Cost.NonVacuity.v2Geometry.nodes.z 0 = V2.Sound.Geom.toG (V2.Sound.Geom.zNode 0) at h
  rw [hcost, hgeom] at h
  have hM : (6346213 : M) = (1022251061 : M) := V2.Sound.Geom.toG.injective h
  revert hM
  decide

/-! ### 4. Degeneracy / unsatisfied preconditions in `Cost/NonVacuity.lean` -/

theorem nonvacuity_sampleWitness_invalid :
    (checkWitnessM V2.Cost.NonVacuity.sampleStatement V2.Cost.NonVacuity.sampleWitness).val = false ∧
    ¬ Valid (Payment.relation V2.Cost.NonVacuity.sampleStatement V2.Cost.NonVacuity.v2Geometry)
        V2.Cost.NonVacuity.sampleWitness := by
  have hnv : ¬ Valid (Payment.relation V2.Cost.NonVacuity.sampleStatement
      V2.Cost.NonVacuity.v2Geometry) V2.Cost.NonVacuity.sampleWitness := by
    intro hvalid
    have hpay := (checkPaymentRowM_iff V2.Cost.NonVacuity.v2Geometry rfl
      V2.Cost.NonVacuity.sampleStatement V2.Cost.NonVacuity.sampleWitness 44).mpr
      (by
        intro g
        have h := hvalid.1 (Payment.number.symm ⟨44, by decide⟩) ⟨g.val + 7, by omega⟩
        have hr : (Payment.number (Payment.number.symm ⟨44, by decide⟩)).val = 44 := by
          simp [Equiv.apply_symm_apply]
        simp only [Payment.relation, Payment.lanes, hr, show ¬(g.val + 7 < 7) by omega,
          ↓reduceIte, Nat.add_sub_cancel] at h
        exact h)
    simp only [checkPaymentRowM, bind_val, mk_pure_val, tabM_val, mEq] at hpay
    have hmem : decide ((paymentSlotM V2.Cost.NonVacuity.sampleStatement
        V2.Cost.NonVacuity.sampleWitness 44 94).val = 0) ∈
        List.ofFn (fun j : Fin 96 =>
          decide ((paymentSlotM V2.Cost.NonVacuity.sampleStatement
            V2.Cost.NonVacuity.sampleWitness 44 j.val).val = 0)) :=
      List.mem_ofFn.mpr ⟨⟨94, by decide⟩, rfl⟩
    have hslot : (paymentSlotM V2.Cost.NonVacuity.sampleStatement
        V2.Cost.NonVacuity.sampleWitness 44 94).val = 0 :=
      of_decide_eq_true (List.all_eq_true.mp hpay _ hmem)
    revert hslot
    decide
  refine ⟨?_, hnv⟩
  cases hb : (checkWitnessM V2.Cost.NonVacuity.sampleStatement
      V2.Cost.NonVacuity.sampleWitness).val with
  | false => rfl
  | true =>
    exact (hnv ((checkWitnessM_iff_valid V2.Cost.NonVacuity.v2Geometry rfl _ _).mp hb)).elim

theorem nonvacuity_log21_no_paths (leaves : Leaves Exchange.Bytes) :
    ¬ Paths V2.Cost.NonVacuity.v2Geometry Record.excluded V2.Cost.NonVacuity.sampleCoins
        V2.Cost.NonVacuity.sampleLayout V2.Cost.NonVacuity.sampleRoots leaves
        V2.Cost.NonVacuity.log21 := by
  intro hp
  obtain ⟨nw, hnw⟩ := hp.first
  have hmem : (Key.ask .copy 0 V2.Cost.NonVacuity.sampleRoots.first.payload
      V2.Cost.NonVacuity.sampleRoots.first.state V2.Cost.NonVacuity.sampleRoots.first.digest,
      V2.Cost.NonVacuity.sampleRoots.first.answer) ∈ V2.Cost.NonVacuity.log21 := by
    rw [hnw]; simp
  have hno : ∀ n (e : Key Exchange.Bytes × Answer Unit),
      e ∈ V2.Cost.NonVacuity.sampleMerkleLog n →
      match e.1 with | .ask _ _ _ _ _ => False | _ => True := by
    intro n e he
    induction n with
    | zero =>
      simp [V2.Cost.NonVacuity.sampleMerkleLog] at he
      rw [he]; trivial
    | succ n ih =>
      simp [V2.Cost.NonVacuity.sampleMerkleLog] at he
      rcases he with rfl | hrest
      · trivial
      · exact ih hrest
  exact hno 21 _ hmem

theorem nonvacuity_sampleAug_left_identity (r k : Mid) :
    V2.Cost.NonVacuity.sampleAug r (.inl k) = if r = k then 1 else 0 := rfl

/-! ### 5. Exact `F5.mulM` / `G10.mulM` cost coordinates (catching `XCOST.md` §1 table swap) -/

theorem xcost_table1_exact_costs :
    (F5.mulM V2.Cost.NonVacuity.sampleF5A V2.Cost.NonVacuity.sampleF5B).cost = ⟨24, 29, 0, 0, 0, 0⟩ ∧
    (G10.mulM V2.Cost.NonVacuity.sampleG10A V2.Cost.NonVacuity.sampleG10B).cost = ⟨106, 116, 0, 0, 0, 0⟩ ∧
    (fibreGeomM V2.Cost.NonVacuity.v2TableA V2.Cost.NonVacuity.v2TableB (0, 0)).cost =
      ⟨26, 26, 6, 0, 6, 0⟩ :=
  ⟨F5.mulM_cost _ _, G10.mulM_cost _ _, fibreGeomM_cost _ _ _⟩

/-! ### 6. Unmetered `ConcreteLayout` callback demonstration -/

def heavyPureIter : ℕ → M → M
  | 0, x => x
  | n + 1, x => heavyPureIter n (x * x + 1)

def heavyLayout (iters : ℕ) : ConcreteLayout Exchange.Bytes where
  c1 _ _ := (fun _ => heavyPureIter iters 3, F5.zero)
  c2 _ _ _ := F5.zero
  fold _ _ := G10.zero

/-- Any pure computation hidden inside `ConcreteLayout` adds zero to `extractCostM`'s `OpCost`. -/
theorem concreteLayout_unmetered (iters : ℕ) :
    (extractCostM V2.Cost.NonVacuity.v2TableA V2.Cost.NonVacuity.v2TableB
      (PathSpec.ofLayout V2.Cost.NonVacuity.sampleLayout) (heavyLayout iters)
      V2.Cost.NonVacuity.log21 V2.Cost.NonVacuity.sampleRoots
      (fun _ => G10.zero) (fun _ => G10.zero) G10.zero G10.zero
      V2.Cost.NonVacuity.sampleStatement V2.Cost.NonVacuity.sampleScan).cost.total ≤
    513 * 22 + 94471424239 :=
  extractCostM_total_bound _ _ _ _ _ _ _ _ _ _ _ _

#print axioms cost_v2Geometry_not_codes
#print axioms geom_v2Geometry_not_realizes
#print axioms nonvacuity_zNode_ne_geom
#print axioms nonvacuity_sampleWitness_invalid
#print axioms nonvacuity_log21_no_paths
#print axioms xcost_table1_exact_costs
#print axioms concreteLayout_unmetered

#print axioms V2.Cost.extractCoreM_cost_le
#print axioms V2.Cost.extractCostM_bound
#print axioms V2.Cost.extractCostM_total_bound
#print axioms V2.Cost.extractCoreM_eq_dense_run
#print axioms V2.Cost.extractCostM_eq_metered_recover
#print axioms V2.Cost.costed_excluded
#print axioms V2.Cost.costed_transform
#print axioms V2.Cost.costed_byteOracle
#print axioms V2.Cost.Security.fresh_submission_133_bits
#print axioms V2.Cost.Security.adaptive_power_bound
#print axioms V2.Cost.Security.adaptive_Q120_bound
#print axioms V2.Cost.Security.adaptive_Q96_k40_bound
#print axioms V2.Cost.Security.multi_extraction_safe_below_crossing

end V2.Cost.Referee
