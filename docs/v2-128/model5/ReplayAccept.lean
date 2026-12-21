import model5.ReplaySemantic

/-!
# Frozen PIN-3 Withdrawal Final Sumcheck & Full `OrderedAccept` Replay (`V2Model.Model5.Replay`)

Proves:
1. `withdrawal_final`: 6-round final quadratic sumcheck `Chain` matching
   `Cube.evaluate 6 wMsg.final (lastPoint ...) * Cube.evaluate 6 (orderedLastWeight ...) (lastPoint ...)`,
   using the precomputed literal tables in `model5.ReplayTables`.
2. `withdrawal_orderedAccept`: all 6 fields of `OrderedAccept`.
3. `withdrawal_replay_proved : V2Model.Withdrawal.replay`.
4. `withdrawal_accepts_proved : V2.Campaign.Pin3.accepts 1287 Withdrawal.view.1 Withdrawal.offer`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Replay

open Polynomial Finset
open V2 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost2 V2.Refine.Fwd8 V2Model V2Model.Withdrawal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] Withdrawal.view

/-! ### 1. 6-round quadratic final sumcheck running value -/

def quadStepN (cur : G10N) (val : ℕ) (r : F5N) : G10N :=
  let c0 := readG10N val 0
  let c2 := readG10N val 40
  let c1 := G10N.sub cur (G10N.add (G10N.add c0 c0) c2)
  G10N.horner [c0, c1, c2] (G10N.ofF5 r)

theorem restore_quad_eval_packed (cur : G10N) (val : ℕ) (r : F5N) :
    (IOP.Sequential.restore (Sequential.quad (Withdrawal.packed 80 val).data) cur.toG).val.eval
      (algebraMap F G r.toF) = (quadStepN cur val r).toG := by
  unfold IOP.Sequential.restore Sequential.quad IOP.Sequential.skip quadStepN
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let g : Fin 3 → G10N := fun j =>
    match j.val with
    | 0 => readG10N val 0
    | 1 => G10N.zero
    | _ => readG10N val 40
  have hg : (fun j : Fin 3 =>
      if j.val = 1 then (0 : G)
      else Sequential.readG (Withdrawal.packed 80 val).data (j.val - 1)) =
      fun j : Fin 3 => (g j).toG := by
    funext j; fin_cases j
    · simpa [g] using readG_packed 80 val 0 (by decide)
    · simp [g, G10N.toG_zero]
    · simpa [g] using readG_packed 80 val 1 (by decide)
  rw [hg, ← G10N.toG_ofF5 r]
  have hev (z : G10N) : (Polynomial.ofFn 3 fun j => (g j).toG).eval z.toG =
      (readG10N val 0).toG + (readG10N val 40).toG * z.toG ^ 2 := by
    rw [G10N.toG_ofFn_eval]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, g,
      G10N.horner, List.foldr_cons, List.foldr_nil, G10N.toG_add, G10N.toG_mul, G10N.toG_zero]
    ring
  have hbnd : IOP.boundary (Polynomial.ofFn 3 fun j => (g j).toG) =
      (readG10N val 0).toG + (readG10N val 0).toG + (readG10N val 40).toG := by
    unfold IOP.boundary
    rw [← G10N.toG_zero, ← G10N.toG_one, hev G10N.zero, hev G10N.one, G10N.toG_zero, G10N.toG_one]
    ring
  rw [hbnd, hev (G10N.ofF5 r)]
  simp only [G10N.horner, List.foldr_cons, List.foldr_nil, G10N.toG_add, G10N.toG_mul,
    G10N.toG_sub, G10N.toG_zero]
  ring

def startLastN : G10N :=
  G10N.add (readG10N claimsValNat 0) (G10N.mulF5 (coinF5N 170) (readG10N claimsValNat 40))

theorem startLast_eq :
    Sequential.startLast v2Geometry
      ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩ =
      startLastN.toG := by
  unfold Sequential.startLast startLastN
  dsimp only
  rw [body_finalBatch, claimsBytes_eq_packed, readG_packed 80 claimsValNat 0 (by decide),
    readG_packed 80 claimsValNat 1 (by decide), show 40 * 1 = 40 by decide,
    v2Geometry_e_eq, w_finalBatch withdrawalLeaves, ← coinF5N_toF 170, G10N.toG_add, G10N.toG_mulF5]

def runningFinalAt : ℕ → G10N
  | 0 => startLastN
  | i + 1 => quadStepN (runningFinalAt i) (piecesValNat (50 + i) 80) (coinF5N (173 + 3 * i))

def runningFinalN : G10N := runningFinalAt 6

theorem running_final_eq (k : ℕ) (hk : k ≤ 6) :
    IOP.Sequential.running
      (fun j : Fin 6 => Sequential.quad (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .finalRounds j.val))
      (lastPoint v2Geometry Record.excluded wAtt.w)
      (Sequential.startLast v2Geometry
        ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩) k =
      (runningFinalAt k).toG := by
  induction k with
  | zero => exact startLast_eq
  | succ k ih =>
    have hlt : k < 6 := by omega
    rw [IOP.Sequential.running, runningFinalAt, dite_eq_left hlt, ih (by omega), body_finalRounds ⟨k, hlt⟩]
    have hlp : lastPoint v2Geometry Record.excluded wAtt.w ⟨k, hlt⟩ =
        algebraMap F G (coinF5N (173 + 3 * k)).toF := by
      unfold lastPoint
      rw [v2Geometry_e_eq, w_finalRounds withdrawalLeaves ⟨k, hlt⟩, ← coinF5N_toF]
    rw [hlp]
    exact restore_quad_eval_packed _ _ _

/-! ### 2. `Cube.evaluate 6 wMsg.final (lastPoint ...)` -/

def evalFinalPolyN : G10N :=
  let qVal := piecesValNat 34 2560
  G10N.sumList (List.ofFn fun t : Fin 64 =>
    G10N.mulF5 (eq6Lit.getD t.val F5N.zero) (readG10N qVal (40 * t.val)))

theorem evalFinalPolyN_toG :
    Cube.evaluate 6 wMsg.final (lastPoint v2Geometry Record.excluded wAtt.w) = evalFinalPolyN.toG := by
  rw [cube_evaluate_eq_sum]
  unfold evalFinalPolyN
  dsimp only
  rw [← G10N.toG_sum_fin]
  apply Finset.sum_congr rfl; intro t _
  have hfin : wMsg.final t = (readG10N (piecesValNat 34 2560) (40 * t.val)).toG := by
    change Payload.decode (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .queries 0) t = _
    rw [body_queries]
    exact payload_decode_packed 2560 (piecesValNat 34 2560) le_rfl t
  have heq : eqProd (fun k => if h : k < 6 then lastPoint v2Geometry Record.excluded wAtt.w ⟨k, h⟩ else 0) 6 t.val =
      algebraMap F G (eq6Lit.getD t.val F5N.zero).toF := by
    rw [eq6Lit_toF t.val t.isLt, eqProd_map]
    apply eqProd_congr
    · intro k hk; simp only [lastPoint, v2Geometry_e_eq, dite_eq_left hk]
    · intro _ _; rfl
  rw [hfin, heq, G10N.toG_mulF5, mul_comm]

/-! ### 3. `evalOrderedQueryN` (`Cube.evaluate 6 (orderedQuery ...) (lastPoint ...)`) -/

def iterDoubleN : ℕ → ℕ → ℕ
  | 0, x => x % pNat
  | k + 1, x =>
    let y := iterDoubleN k x
    (2 * y * y + (pNat - 1)) % pNat

private theorem iterDoubleN_cast (k x : ℕ) :
    (iterDoubleN k x : M) = iterDouble k (x : M) := by
  induction k with
  | zero => simp [iterDoubleN, iterDouble, pNat_eq, ZMod.natCast_mod]
  | succ k ih =>
    unfold iterDoubleN iterDouble
    rw [← ih]
    have hp1 : ((p - 1 : ℕ) : M) = -1 := by decide
    have heq : (2 * iterDoubleN k x * iterDoubleN k x + (pNat - 1)) % pNat =
        (2 * iterDoubleN k x * iterDoubleN k x + (p - 1)) % p := by rw [pNat_eq]
    rw [heq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hp1]
    ring

def evalOrderedQueryN : F5N :=
  let terms : List F5N := List.ofFn fun j : Fin 21 =>
    let z0 := divisorNat (positions.getD j.val 0) 4
    F5N.prodList (List.ofFn fun k : Fin 6 =>
      let fk := iterDoubleN (k.val + 1) z0
      F5N.add F5N.one (F5N.mul (wFinalN k) (F5N.sub (F5N.ofM fk) F5N.one)))
  F5N.horner terms (coinF5N 167)

theorem evalOrderedQueryN_toG :
    Cube.evaluate 6
      (orderedQuery v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
        Record.excluded wAtt.w Withdrawal.order)
      (lastPoint v2Geometry Record.excluded wAtt.w) =
    algebraMap F G evalOrderedQueryN.toF := by
  have hfun : orderedQuery v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
        Record.excluded wAtt.w Withdrawal.order =
      ∑ j : Fin 21, (rho v2Geometry Record.excluded wAtt.w) ^ j.val •
        (fun i : Tail => basisWeight v2Geometry.last (v2Geometry.nodes.z (Withdrawal.order j).1) i) := by
    funext i
    unfold orderedQuery orderedResidual Payment.Pin3.completeAir
    rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro j _
    simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfun, cube_evaluate_sum]
  unfold evalOrderedQueryN
  rw [F5N.toF_horner, List.length_ofFn, map_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro j _
  rw [cube_evaluate_smul]
  have hbm : (fun i : Tail => basisWeight v2Geometry.last (v2Geometry.nodes.z (Withdrawal.order j).1) i) =
      bitProdTable 6 (fun k : Fin 6 =>
        algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor ((Withdrawal.order j).1, 0) 4)))) :=
    funext fun t => v2Geometry_queryBasisMatch (Withdrawal.order j).1 t
  rw [hbm, cube_evaluate_bitProd]
  have hrho : rho v2Geometry Record.excluded wAtt.w = algebraMap F G (coinF5N 167).toF := by
    unfold rho; rw [v2Geometry_e_eq, w_residual withdrawalLeaves, ← coinF5N_toF 167]
  have hdiv : divisor ((Withdrawal.order j).1, 0) 4 = (divisorNat (positions.getD j.val 0) 4 : M) := by
    have h1 : divisor ((Withdrawal.order j).1, (0 : Fin 4)) 4 = divisor (Withdrawal.order j) 4 := rfl
    rw [h1]
    exact divisor_eq_divisorNat j 4
  have hprod :
      (∏ k : Fin 6, (1 + lastPoint v2Geometry Record.excluded wAtt.w k *
        (algebraMap F G (algebraMap M F (iterDouble (k.val + 1) (divisor ((Withdrawal.order j).1, 0) 4))) - 1))) =
      algebraMap F G (F5N.prodList (List.ofFn fun k : Fin 6 =>
        let fk := iterDoubleN (k.val + 1) (divisorNat (positions.getD j.val 0) 4)
        F5N.add F5N.one (F5N.mul (wFinalN k) (F5N.sub (F5N.ofM fk) F5N.one)))).toF := by
    rw [← F5N.toF_prod_fin, map_prod]
    apply Finset.prod_congr rfl; intro k _
    have hlp : lastPoint v2Geometry Record.excluded wAtt.w k = algebraMap F G (wFinalN k).toF := by
      unfold lastPoint wFinalN; rw [v2Geometry_e_eq, w_finalRounds withdrawalLeaves k, ← coinF5N_toF]
    rw [hlp, hdiv, ← iterDoubleN_cast]
    simp only [F5N.toF_add, F5N.toF_one, F5N.toF_mul, F5N.toF_sub, F5N.toF_ofM, map_add, map_one, map_mul, map_sub]
  rw [hprod, hrho]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
    map_mul, map_pow, mul_comm]

/-! ### 4. `evalFoldedN` (`Cube.evaluate 6 (folded v2Geometry (Pin3.completeAir ...) ...) (lastPoint ...)`) -/

private theorem cube_evaluate_folded_pin3 (pay : Payment.Public) (w : Coins v2Geometry Record.excluded) :
    let pts : V2.ZK.Concrete.Points := ⟨w .masked, 0, 0, 0, 0, 0, 0⟩
    let ood := points v2Geometry Record.excluded w
    let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
    let rVal : ℕ → F := fun i => if hi : i < 6 then (w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
    let a0 : G := w .fold₀
    let a1 : G := w .fold₁
    let kap : F := w .kappa
    Cube.evaluate 6 (folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w)
      (lastPoint v2Geometry Record.excluded w) =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
        ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
          ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
            algebraMap F G (
              (if Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
              kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
  intro pts ood ts rVal a0 a1 kap
  rw [cube_evaluate_eq_sum]
  have heq_map : ∀ t : Fin 64,
      eqProd (fun k => if h : k < 6 then lastPoint v2Geometry Record.excluded w ⟨k, h⟩ else 0) 6 t.val =
      algebraMap F G (eqProd rVal 6 t.val) := by
    intro t
    rw [eqProd_map]
    apply eqProd_congr
    · intro k hk; simp only [rVal, lastPoint, v2Geometry_e_eq, dite_eq_left hk]
    · intro _ _; rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [heq_map t]
  have hwt : ∀ v u : Lane,
      weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, v), u) =
      algebraMap F G (
        (if Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
        kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
    intro v u
    dsimp only [pts, ood, ts]
    have hC : ∀ (t0 : F) (i : IOP.Row),
        Payment.oodWeight v2Geometry t0 i = algebraMap F G (circleOodWeight t0 (Payment.number i).val) := by
      intro t0 i; rw [v2Geometry_circleBasisMatch t0 i, v2Geometry_e_eq]
    rw [weights, combined, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Polynomial.eval_monomial, Fin.cons_zero, Fin.cons_succ, Payment.Pin3.completeAir,
      Payment.pointWeights, hC, number_val_eq, v2Geometry_e_eq,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceLT, Nat.reduceEqDiff, pow_zero, pow_one, mul_one]
    simp only [map_add, map_mul, map_pow]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  have hfold_val : IOP.folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w t =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
        ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
          weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, v), u) := by
    unfold IOP.folded dual
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.reduceSub, Nat.reduceMod, pow_zero, pow_one, one_mul, div_eq_mul_inv]
    change (((weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 0), 0) +
        a0 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 0), 3) +
        a0 ^ 2 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 0), 2) +
        a0 ^ 3 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 0), 1)) * 4⁻¹ +
      a1 * ((weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 3), 0) +
        a0 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 3), 3) +
        a0 ^ 2 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 3), 2) +
        a0 ^ 3 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 3), 1)) * 4⁻¹) +
      a1 ^ 2 * ((weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 2), 0) +
        a0 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 2), 3) +
        a0 ^ 2 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 2), 2) +
        a0 ^ 3 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 2), 1)) * 4⁻¹) +
      a1 ^ 3 * ((weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 1), 0) +
        a0 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 1), 3) +
        a0 ^ 2 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 1), 2) +
        a0 ^ 3 * weights v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded w ((t, 1), 1)) * 4⁻¹)) * 4⁻¹) = _
    ring
  rw [hfold_val]
  simp_rw [hwt]
  ring

def kPowLit : List F5N :=
  [⟨1124365129,780622873,1499224821,2090973756,1064021980⟩,
   ⟨1385548549,86576411,4380447,2143789150,989277948⟩,
   ⟨144069135,1927722556,554664077,205499662,1127793780⟩,
   ⟨1218736596,1481388158,594650718,1552054273,758891422⟩,
   ⟨1439630886,1731960304,1638383200,1665190336,1316089707⟩,
   ⟨1171684124,869864843,318612260,1303343800,586257700⟩,
   ⟨1382463930,1029589658,1388402190,2096752842,701296463⟩]

def a0PowLit : List G10N :=
  [⟨⟨1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨⟨108508339,1806691057,1967414887,1976361026,1337910072⟩,⟨842021541,1981872898,505050312,1692378765,275542184⟩⟩,
   ⟨⟨1017376913,346094067,2084818821,1200422562,1436157996⟩,⟨58841587,780929579,1576615445,234105178,1220333752⟩⟩,
   ⟨⟨632838248,250873546,1196653914,2115206499,1682663117⟩,⟨1415964885,327654791,1948318466,2062552985,731926694⟩⟩]

def a1PowLit : List G10N :=
  [⟨⟨1,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨⟨947547334,976906246,770849989,781411107,426705956⟩,⟨891280664,988461885,198015913,1591860741,92483042⟩⟩,
   ⟨⟨1662762832,1332546178,1913321829,1283590164,1378787060⟩,⟨1177330076,792614918,1991907661,397890543,1942689409⟩⟩,
   ⟨⟨1142982099,1607843009,344811594,1690652121,2103364660⟩,⟨1760980664,2140508433,71321424,1391294535,431881157⟩⟩]

def wmLit : List F5N :=
  [⟨1830153873,863658533,1895166423,149022515,1460240747⟩,
   ⟨1534053336,1030406504,387658201,754492725,1327154606⟩,
   ⟨1581623226,1172655504,516944693,1696687523,1815690939⟩,
   ⟨2057642658,1153974970,8063084,1523878552,19033113⟩,
   ⟨992100140,1019980864,904702775,1355446688,1063060260⟩,
   ⟨189039663,445025821,769502647,354632733,219939215⟩,
   ⟨867060372,1588879915,1329960383,467720433,2127445296⟩,
   ⟨901436211,1840268051,1622255019,1543585768,363811491⟩,
   ⟨905097283,130852388,1488648298,332619081,2062462804⟩,
   ⟨446615564,137066682,1708910423,934390803,1210151373⟩]

private theorem eval_lits_ok :
    kPowLit = (let kap := coinF5N 149; [kap, kap.mul kap, (kap.mul kap).mul kap,
      ((kap.mul kap).mul kap).mul kap, (((kap.mul kap).mul kap).mul kap).mul kap,
      ((((kap.mul kap).mul kap).mul kap).mul kap).mul kap,
      (((((kap.mul kap).mul kap).mul kap).mul kap).mul kap).mul kap]) ∧
    a0PowLit = (List.ofFn fun u : Fin 4 => G10N.pow (coinG10N 152 153) ((4 - u.val) % 4)) ∧
    a1PowLit = (List.ofFn fun v : Fin 4 => G10N.pow (coinG10N 156 157) ((4 - v.val) % 4)) ∧
    wmLit = (List.ofFn fun i : Fin 10 => coinF5N (53 + 3 * i.val)) := by
  decide +kernel

private theorem wmLit_getD (i : Fin 10) : wmLit.getD i.val F5N.zero = coinF5N (53 + 3 * i.val) := by
  rw [eval_lits_ok.2.2.2]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

private theorem a0PowLit_getD (u : Fin 4) :
    a0PowLit.getD u.val G10N.zero = G10N.pow (coinG10N 152 153) ((4 - u.val) % 4) := by
  rw [eval_lits_ok.2.1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, u.isLt, ↓reduceDIte, Option.getD_some]

private theorem a1PowLit_getD (v : Fin 4) :
    a1PowLit.getD v.val G10N.zero = G10N.pow (coinG10N 156 157) ((4 - v.val) % 4) := by
  rw [eval_lits_ok.2.2.1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, v.isLt, ↓reduceDIte, Option.getD_some]

private theorem kPowLit_toF (k : Fin 7) :
    (kPowLit.getD k.val F5N.zero).toF = (coinF5N 149).toF ^ (k.val + 1) := by
  have hk := eval_lits_ok.1
  fin_cases k <;> (rw [hk]; simp only [List.getD_cons_zero, List.getD_cons_succ, F5N.toF_mul]; ring)

def w3AtN (idx : ℕ) : F5N :=
  if 64 ≤ idx ∧ idx < 320 then
    let i := (idx - 64) / 32
    let rem := (idx - 64) % 32
    if rem < 14 then F5N.pow (wmLit.getD i F5N.zero) rem
    else if 16 ≤ rem ∧ rem < 30 then F5N.pow (wmLit.getD i F5N.zero) (rem - 2)
    else F5N.zero
  else if 960 ≤ idx ∧ idx < 1024 then
    let i := (idx - 704) / 32
    let rem := (idx - 704) % 32
    if rem < 14 then F5N.pow (wmLit.getD i F5N.zero) rem
    else if 16 ≤ rem ∧ rem < 30 then F5N.pow (wmLit.getD i F5N.zero) (rem - 2)
    else F5N.zero
  else F5N.zero

private theorem maskIndex_iff (idx : ℕ) (i : Fin 10) (h : Fin 28) :
    idx = V2.ZK.Concrete.maskIndex i.val h.val ↔
      ((i.val < 8 ∧ 64 ≤ idx ∧ idx < 320 ∧ i.val = (idx - 64) / 32 ∧
        ((h.val < 14 ∧ h.val = (idx - 64) % 32) ∨ (14 ≤ h.val ∧ h.val + 2 = (idx - 64) % 32))) ∨
       (8 ≤ i.val ∧ 960 ≤ idx ∧ idx < 1024 ∧ i.val = (idx - 704) / 32 ∧
        ((h.val < 14 ∧ h.val = (idx - 704) % 32) ∨ (14 ≤ h.val ∧ h.val + 2 = (idx - 704) % 32)))) := by
  unfold V2.ZK.Concrete.maskIndex
  have hi := i.isLt; have hh := h.isLt
  constructor
  · intro heq
    by_cases h8 : i.val < 8
    · left; simp only [h8, ↓reduceIte] at heq
      by_cases h14 : h.val < 14
      · have hd : h.val / 14 = 0 := by omega
        omega
      · have hd : h.val / 14 = 1 := by omega
        omega
    · right; simp only [h8, ↓reduceIte] at heq
      by_cases h14 : h.val < 14
      · have hd : h.val / 14 = 0 := by omega
        omega
      · have hd : h.val / 14 = 1 := by omega
        omega
  · rintro (⟨h8, _, _, hi', ⟨h14, hh'⟩ | ⟨h14, hh'⟩⟩ | ⟨h8, _, _, hi', ⟨h14, hh'⟩ | ⟨h14, hh'⟩⟩)
    · have hd : h.val / 14 = 0 := by omega
      simp only [h8, ↓reduceIte, hd]; omega
    · have hd : h.val / 14 = 1 := by omega
      simp only [h8, ↓reduceIte, hd]; omega
    · have h8' : ¬ i.val < 8 := by omega
      have hd : h.val / 14 = 0 := by omega
      simp only [h8', ↓reduceIte, hd]; omega
    · have h8' : ¬ i.val < 8 := by omega
      have hd : h.val / 14 = 1 := by omega
      simp only [h8', ↓reduceIte, hd]; omega

theorem w3AtN_toF (idx : ℕ) :
    (w3AtN idx).toF = V2.ZK.Concrete.weights ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ 3 idx := by
  unfold w3AtN V2.ZK.Concrete.weights
  simp only [show ¬ (3 : ℕ) < 3 by decide, ↓reduceIte]
  have hsingle (i0 : Fin 10) (h0 : Fin 28) (heq : idx = V2.ZK.Concrete.maskIndex i0.val h0.val) :
      (∑ i : Fin 10, ∑ h : Fin 28,
        if idx = V2.ZK.Concrete.maskIndex i.val h.val then (wAtt.w .masked : Fin 10 → F) i ^ h.val else 0) =
      (coinF5N (53 + 3 * i0.val)).toF ^ h0.val := by
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single h0]
      · simp only [heq, ↓reduceIte, w_masked withdrawalLeaves i0, coinF5N_toF]
      · intro h _ hne
        have hne' : idx ≠ V2.ZK.Concrete.maskIndex i0.val h.val := by
          intro hm; exact hne (Fin.ext (by
            have h1 := (maskIndex_iff idx i0 h0).mp heq
            have h2 := (maskIndex_iff idx i0 h).mp hm
            omega))
        simp [hne']
      · intro ha; exact absurd (Finset.mem_univ h0) ha
    · intro i _ hne
      apply Finset.sum_eq_zero; intro h _
      have hne' : idx ≠ V2.ZK.Concrete.maskIndex i.val h.val := by
        intro hm; exact hne (Fin.ext (by
          have h1 := (maskIndex_iff idx i0 h0).mp heq
          have h2 := (maskIndex_iff idx i h).mp hm
          omega))
      simp [hne']
    · intro ha; exact absurd (Finset.mem_univ i0) ha
  have hnone (hno : ∀ (i : Fin 10) (h : Fin 28), idx ≠ V2.ZK.Concrete.maskIndex i.val h.val) :
      (∑ i : Fin 10, ∑ h : Fin 28,
        if idx = V2.ZK.Concrete.maskIndex i.val h.val then (wAtt.w .masked : Fin 10 → F) i ^ h.val else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro h _
    simp [hno i h]
  by_cases h1 : 64 ≤ idx ∧ idx < 320
  · simp only [h1, and_self, ↓reduceIte]
    let i0 : Fin 10 := ⟨(idx - 64) / 32, by omega⟩
    have hi0 : i0.val = (idx - 64) / 32 := rfl
    by_cases hr1 : (idx - 64) % 32 < 14
    · simp only [hr1, ↓reduceIte, F5N.toF_pow]
      rw [show wmLit.getD ((idx - 64) / 32) F5N.zero = coinF5N (53 + 3 * i0.val) from wmLit_getD i0]
      let h0 : Fin 28 := ⟨(idx - 64) % 32, by omega⟩
      exact (hsingle i0 h0
        ((maskIndex_iff idx i0 h0).mpr (Or.inl ⟨by dsimp [i0]; omega, h1.1, h1.2, hi0, Or.inl ⟨hr1, rfl⟩⟩))).symm
    · simp only [hr1, ↓reduceIte]
      by_cases hr2 : 16 ≤ (idx - 64) % 32 ∧ (idx - 64) % 32 < 30
      · simp only [hr2, and_self, ↓reduceIte, F5N.toF_pow]
        rw [show wmLit.getD ((idx - 64) / 32) F5N.zero = coinF5N (53 + 3 * i0.val) from wmLit_getD i0]
        let h0 : Fin 28 := ⟨(idx - 64) % 32 - 2, by omega⟩
        exact (hsingle i0 h0
          ((maskIndex_iff idx i0 h0).mpr (Or.inl ⟨by dsimp [i0]; omega, h1.1, h1.2, hi0,
            Or.inr ⟨by dsimp [h0]; omega, by dsimp [h0]; omega⟩⟩))).symm
      · simp only [hr2, ↓reduceIte, F5N.toF_zero]
        exact (hnone fun i h hm => by have := (maskIndex_iff idx i h).mp hm; omega).symm
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 960 ≤ idx ∧ idx < 1024
    · simp only [h2, and_self, ↓reduceIte]
      let i0 : Fin 10 := ⟨(idx - 704) / 32, by omega⟩
      have hi0 : i0.val = (idx - 704) / 32 := rfl
      by_cases hr1 : (idx - 704) % 32 < 14
      · simp only [hr1, ↓reduceIte, F5N.toF_pow]
        rw [show wmLit.getD ((idx - 704) / 32) F5N.zero = coinF5N (53 + 3 * i0.val) from wmLit_getD i0]
        let h0 : Fin 28 := ⟨(idx - 704) % 32, by omega⟩
        exact (hsingle i0 h0
          ((maskIndex_iff idx i0 h0).mpr (Or.inr ⟨by dsimp [i0]; omega, h2.1, h2.2, hi0, Or.inl ⟨hr1, rfl⟩⟩))).symm
      · simp only [hr1, ↓reduceIte]
        by_cases hr2 : 16 ≤ (idx - 704) % 32 ∧ (idx - 704) % 32 < 30
        · simp only [hr2, and_self, ↓reduceIte, F5N.toF_pow]
          rw [show wmLit.getD ((idx - 704) / 32) F5N.zero = coinF5N (53 + 3 * i0.val) from wmLit_getD i0]
          let h0 : Fin 28 := ⟨(idx - 704) % 32 - 2, by omega⟩
          exact (hsingle i0 h0
            ((maskIndex_iff idx i0 h0).mpr (Or.inr ⟨by dsimp [i0]; omega, h2.1, h2.2, hi0,
              Or.inr ⟨by dsimp [h0]; omega, by dsimp [h0]; omega⟩⟩))).symm
        · simp only [hr2, ↓reduceIte, F5N.toF_zero]
          exact (hnone fun i h hm => by have := (maskIndex_iff idx i h).mp hm; omega).symm
    · simp only [h2, ↓reduceIte, F5N.toF_zero]
      exact (hnone fun i h hm => by have := (maskIndex_iff idx i h).mp hm; omega).symm

def evalFoldedT (t : Fin 64) : G10N :=
  let k1 := kPowLit.getD 0 F5N.zero
  let k2 := kPowLit.getD 1 F5N.zero
  let k3 := kPowLit.getD 2 F5N.zero
  let k4 := kPowLit.getD 3 F5N.zero
  let k5 := kPowLit.getD 4 F5N.zero
  let k6 := kPowLit.getD 5 F5N.zero
  let k7 := kPowLit.getD 6 F5N.zero
  let innerV := G10N.sumList (List.ofFn fun v : Fin 4 =>
    let innerU := G10N.sumList (List.ofFn fun u : Fin 4 =>
      let idx := 16 * t.val + 4 * v.val + u.val
      let rp := V2.ZK.Concrete.row idx
      let wF :=
        F5N.add
          (F5N.add
            (F5N.add (if Pin3.inactive idx then F5N.one else F5N.zero)
                     (F5N.mul k1 (bucketAt w0BktLit rp)))
            (F5N.add (F5N.mul k2 (bucketAt w1BktLit rp))
                     (F5N.mul k3 (bucketAt w2BktLit rp))))
          (F5N.add
            (F5N.add (F5N.mul k4 (w3AtN idx))
                     (F5N.mul k5 (bucketAt ood0BktLit idx)))
            (F5N.add (F5N.mul k6 (bucketAt ood1BktLit idx))
                     (F5N.mul k7 (bucketAt ood2BktLit idx))))
      G10N.mulF5 wF (a0PowLit.getD u.val G10N.zero))
    G10N.mul (a1PowLit.getD v.val G10N.zero) innerU)
  G10N.mulF5 (eq6Lit.getD t.val F5N.zero) innerV

def evalFoldedChunk (c : Fin 8) : G10N :=
  G10N.sumList (List.ofFn fun j : Fin 8 => evalFoldedT ⟨8 * c.val + j.val, by omega⟩)

def foldedChunkLit0 : G10N := ⟨⟨826506882,845260602,1722112194,190331286,994627745⟩,⟨1463938652,976677285,609375917,1624454049,443769463⟩⟩
def foldedChunkLit1 : G10N := ⟨⟨1961396183,415401761,1361182928,547480036,2113410366⟩,⟨1751349261,634879018,260101627,7613206,1498838581⟩⟩
def foldedChunkLit2 : G10N := ⟨⟨1278063420,527695104,403686486,2069367134,1689310779⟩,⟨887277519,511775003,1207466905,1936528665,1283084745⟩⟩
def foldedChunkLit3 : G10N := ⟨⟨446375664,64980571,1094543942,1101964408,1051145462⟩,⟨1970270906,1795400535,1111776781,1372024703,283429218⟩⟩
def foldedChunkLit4 : G10N := ⟨⟨1049450408,898602036,1809112220,922498576,453700283⟩,⟨1408347798,339922128,1690689913,5201206,1625415727⟩⟩
def foldedChunkLit5 : G10N := ⟨⟨1876041762,151446614,2056420224,1551246051,782395530⟩,⟨115716935,377607619,2071271614,174943205,324100941⟩⟩
def foldedChunkLit6 : G10N := ⟨⟨1214792879,1237153751,1600615353,840627118,1689021186⟩,⟨483363389,2026685599,615387604,1962474826,825062462⟩⟩
def foldedChunkLit7 : G10N := ⟨⟨265347546,3877673,805144333,1269636667,459728131⟩,⟨1927032644,12831463,684718511,339253416,318656912⟩⟩

private theorem foldedChunk0_ok : evalFoldedChunk 0 = foldedChunkLit0 := by decide +kernel
private theorem foldedChunk1_ok : evalFoldedChunk 1 = foldedChunkLit1 := by decide +kernel
private theorem foldedChunk2_ok : evalFoldedChunk 2 = foldedChunkLit2 := by decide +kernel
private theorem foldedChunk3_ok : evalFoldedChunk 3 = foldedChunkLit3 := by decide +kernel
private theorem foldedChunk4_ok : evalFoldedChunk 4 = foldedChunkLit4 := by decide +kernel
private theorem foldedChunk5_ok : evalFoldedChunk 5 = foldedChunkLit5 := by decide +kernel
private theorem foldedChunk6_ok : evalFoldedChunk 6 = foldedChunkLit6 := by decide +kernel
private theorem foldedChunk7_ok : evalFoldedChunk 7 = foldedChunkLit7 := by decide +kernel

def evalFoldedN : G10N :=
  G10N.mulM (mMulN inv4Nat inv4Nat)
    (G10N.sumList [foldedChunkLit0, foldedChunkLit1, foldedChunkLit2, foldedChunkLit3,
                   foldedChunkLit4, foldedChunkLit5, foldedChunkLit6, foldedChunkLit7])

theorem evalFoldedN_toG :
    Cube.evaluate 6
      (folded v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry) Record.excluded wAtt.w)
      (lastPoint v2Geometry Record.excluded wAtt.w) = evalFoldedN.toG := by
  have hsumChunks :
      (G10N.sumList [foldedChunkLit0, foldedChunkLit1, foldedChunkLit2, foldedChunkLit3,
                     foldedChunkLit4, foldedChunkLit5, foldedChunkLit6, foldedChunkLit7]).toG =
      ∑ t : Fin 64, (evalFoldedT t).toG := by
    rw [← foldedChunk0_ok, ← foldedChunk1_ok, ← foldedChunk2_ok, ← foldedChunk3_ok,
      ← foldedChunk4_ok, ← foldedChunk5_ok, ← foldedChunk6_ok, ← foldedChunk7_ok]
    have h8 : [evalFoldedChunk 0, evalFoldedChunk 1, evalFoldedChunk 2, evalFoldedChunk 3,
               evalFoldedChunk 4, evalFoldedChunk 5, evalFoldedChunk 6, evalFoldedChunk 7] =
        List.ofFn evalFoldedChunk := rfl
    rw [h8, ← G10N.toG_sum_fin]
    have hch (c : Fin 8) : (evalFoldedChunk c).toG = ∑ j : Fin 8, (evalFoldedT ⟨8 * c.val + j.val, by omega⟩).toG := by
      unfold evalFoldedChunk; exact (G10N.toG_sum_fin _).symm
    simp_rw [hch]
    let e : Fin 8 × Fin 8 ≃ Fin 64 :=
      { toFun := fun p => ⟨8 * p.1.val + p.2.val, by omega⟩
        invFun := fun t => (⟨t.val / 8, by omega⟩, ⟨t.val % 8, by omega⟩)
        left_inv := fun p => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun t => Fin.ext (by dsimp; omega) }
    have hp := Fintype.sum_prod_type (fun p : Fin 8 × Fin 8 => (evalFoldedT ⟨8 * p.1.val + p.2.val, by omega⟩).toG)
    dsimp only at hp
    rw [← hp]
    exact Finset.sum_equiv e (fun _ => by simp) (fun _ _ => rfl)
  rw [cube_evaluate_folded_pin3 pay wAtt.w]
  unfold evalFoldedN
  have h16 : (4 : G)⁻¹ * (4 : G)⁻¹ = algebraMap F G (algebraMap M F ((mMulN inv4Nat inv4Nat : ℕ) : M)) := by
    simp only [mMulN_cast, ← inv4_eq_cast, map_mul, map_inv₀, map_ofNat]
  rw [G10N.toG_mulM, ← h16, hsumChunks]
  refine congrArg ((4 : G)⁻¹ * (4 : G)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl; intro t _
  unfold evalFoldedT; dsimp only
  rw [G10N.toG_mulF5, eq6Lit_toF t.val t.isLt]
  refine congrArg (algebraMap F G _ * ·) ?_
  rw [← G10N.toG_sum_fin]
  apply Finset.sum_congr rfl; intro v _
  rw [G10N.toG_mul, a1PowLit_getD v, G10N.toG_pow, w_fold1 withdrawalLeaves, ← coinG10N_toG 156 157]
  refine congrArg ((coinG10N 156 157).toG ^ ((4 - v.val) % 4) * ·) ?_
  rw [← G10N.toG_sum_fin]
  apply Finset.sum_congr rfl; intro u _
  rw [G10N.toG_mulF5, a0PowLit_getD u, G10N.toG_pow, w_fold0 withdrawalLeaves, ← coinG10N_toG 152 153,
    mul_comm ((coinG10N 152 153).toG ^ ((4 - u.val) % 4))]
  refine congrArg (· * (coinG10N 152 153).toG ^ ((4 - u.val) % 4)) ?_
  apply congrArg (algebraMap F G)
  have hidx : 16 * t.val + 4 * v.val + u.val < 1024 := by
    have := t.isLt; have := v.isLt; have := u.isLt; omega
  have hkap : (wAtt.w .kappa : F) = (coinF5N 149).toF := by rw [w_kappa withdrawalLeaves, ← coinF5N_toF]
  have hood0 : (points v2Geometry Record.excluded wAtt.w).1 = (coinF5N 83).toF := by
    unfold points; rw [w_ood withdrawalLeaves]; exact (coinF5N_toF 83).symm
  have hood1 : (points v2Geometry Record.excluded wAtt.w).2.1 = (coinF5N 84).toF := by
    unfold points; rw [w_ood withdrawalLeaves]; exact (coinF5N_toF 84).symm
  have hood2 : (points v2Geometry Record.excluded wAtt.w).2.2 = (coinF5N 85).toF := by
    unfold points; rw [w_ood withdrawalLeaves]; exact (coinF5N_toF 85).symm
  have hw0 : (bucketAt w0BktLit (V2.ZK.Concrete.row (16 * t.val + 4 * v.val + u.val))).toF =
      V2.ZK.Concrete.weights ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ 0 (16 * t.val + 4 * v.val + u.val) :=
    wBktLit_toF 0 _ hidx
  have hw1 : (bucketAt w1BktLit (V2.ZK.Concrete.row (16 * t.val + 4 * v.val + u.val))).toF =
      V2.ZK.Concrete.weights ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ 1 (16 * t.val + 4 * v.val + u.val) :=
    wBktLit_toF 1 _ hidx
  have hw2 : (bucketAt w2BktLit (V2.ZK.Concrete.row (16 * t.val + 4 * v.val + u.val))).toF =
      V2.ZK.Concrete.weights ⟨wAtt.w .masked, 0, 0, 0, 0, 0, 0⟩ 2 (16 * t.val + 4 * v.val + u.val) :=
    wBktLit_toF 2 _ hidx
  have hw3 := w3AtN_toF (16 * t.val + 4 * v.val + u.val)
  have ho0 : (bucketAt ood0BktLit (16 * t.val + 4 * v.val + u.val)).toF =
      circleOodWeight (coinF5N 83).toF (16 * t.val + 4 * v.val + u.val) := oodBktLit_toF 0 _ hidx
  have ho1 : (bucketAt ood1BktLit (16 * t.val + 4 * v.val + u.val)).toF =
      circleOodWeight (coinF5N 84).toF (16 * t.val + 4 * v.val + u.val) := oodBktLit_toF 1 _ hidx
  have ho2 : (bucketAt ood2BktLit (16 * t.val + 4 * v.val + u.val)).toF =
      circleOodWeight (coinF5N 85).toF (16 * t.val + 4 * v.val + u.val) := oodBktLit_toF 2 _ hidx
  have hk0 : (kPowLit.getD 0 F5N.zero).toF = (coinF5N 149).toF ^ 1 := kPowLit_toF 0
  have hk1 : (kPowLit.getD 1 F5N.zero).toF = (coinF5N 149).toF ^ 2 := kPowLit_toF 1
  have hk2 : (kPowLit.getD 2 F5N.zero).toF = (coinF5N 149).toF ^ 3 := kPowLit_toF 2
  have hk3 : (kPowLit.getD 3 F5N.zero).toF = (coinF5N 149).toF ^ 4 := kPowLit_toF 3
  have hk4 : (kPowLit.getD 4 F5N.zero).toF = (coinF5N 149).toF ^ 5 := kPowLit_toF 4
  have hk5 : (kPowLit.getD 5 F5N.zero).toF = (coinF5N 149).toF ^ 6 := kPowLit_toF 5
  have hk6 : (kPowLit.getD 6 F5N.zero).toF = (coinF5N 149).toF ^ 7 := kPowLit_toF 6
  simp only [Fin.val_zero, Fin.val_one, hkap, hood0, hood1, hood2,
    F5N.toF_add, F5N.toF_mul, hk0, hk1, hk2, hk3, hk4, hk5, hk6,
    hw0, hw1, hw2, hw3, ho0, ho1, ho2]
  split_ifs <;> simp only [F5N.toF_one, F5N.toF_zero] <;> ring

/-! ### 5. Close `withdrawal_final`, `OrderedAccept`, `replay`, and `Pin3.accepts` -/

def rhsFinalN : G10N :=
  G10N.mul evalFinalPolyN
    (G10N.add evalFoldedN (G10N.mulF5 (coinF5N 170) (G10N.ofF5 evalOrderedQueryN)))

private theorem final_endpoint_check : runningFinalN = rhsFinalN := by decide +kernel

theorem withdrawal_final :
    Chain (fun i => (wMsg.certificate i).val) (lastPoint v2Geometry Record.excluded wAtt.w)
      (orderedLastClaim v2Geometry Record.excluded wMsg wAtt.w Withdrawal.order)
      (Cube.evaluate 6 wMsg.final (lastPoint v2Geometry Record.excluded wAtt.w) *
        Cube.evaluate 6
          (orderedLastWeight v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
            Record.excluded wAtt.w Withdrawal.order)
          (lastPoint v2Geometry Record.excluded wAtt.w)) := by
  have hstart : Sequential.startLast v2Geometry
      ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩ =
      orderedLastClaim v2Geometry Record.excluded wMsg wAtt.w Withdrawal.order := by
    unfold Sequential.startLast orderedLastClaim
    dsimp only
    rw [body_finalBatch, withdrawal_claim0, withdrawal_claim1]
    rfl
  have hch := IOP.Sequential.boundaries
    (fun j : Fin 6 => Sequential.quad (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .finalRounds j.val))
    (lastPoint v2Geometry Record.excluded wAtt.w)
    (Sequential.startLast v2Geometry
      ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩)
  have hend : IOP.Sequential.running
      (fun j : Fin 6 => Sequential.quad (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .finalRounds j.val))
      (lastPoint v2Geometry Record.excluded wAtt.w)
      (Sequential.startLast v2Geometry
        ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩) 6 =
      Cube.evaluate 6 wMsg.final (lastPoint v2Geometry Record.excluded wAtt.w) *
        Cube.evaluate 6
          (orderedLastWeight v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
            Record.excluded wAtt.w Withdrawal.order)
          (lastPoint v2Geometry Record.excluded wAtt.w) := by
    rw [running_final_eq 6 le_rfl]
    change runningFinalN.toG = _
    rw [final_endpoint_check]
    unfold rhsFinalN orderedLastWeight
    rw [cube_evaluate_add, cube_evaluate_smul, evalFinalPolyN_toG, evalFoldedN_toG,
      evalOrderedQueryN_toG, v2Geometry_e_eq, w_finalBatch withdrawalLeaves, ← coinF5N_toF 170,
      G10N.toG_mul, G10N.toG_add, G10N.toG_mulF5, G10N.toG_ofF5]
  rw [← hstart, ← hend]
  exact hch

theorem withdrawal_orderedAccept :
    OrderedAccept v2Geometry (Payment.Pin3.completeAir pay.toStatement v2Geometry)
      Record.excluded wMsg wAtt.w Withdrawal.order where
  semantic := withdrawal_semantic
  distinct := withdrawal_distinct
  first := foldIn_foldRound _ _
  second := foldIn_foldRound _ _
  check := withdrawal_check
  final := withdrawal_final

/-- Complete formal replay of the frozen PIN-3 withdrawal `5406a314` against the pinned
`orderedScaledOnlineAccepted` verifier predicate. -/
theorem withdrawal_replay_proved : V2Model.Withdrawal.replay :=
  ⟨producerList, withdrawalRecorded, withdrawalSuccess, withdrawalLeaves,
    withdrawalParseProof,
    withdrawalScanTuple,
    ⟨withdrawalPerm withdrawalLeaves, toLayers c1Layers, toLayers c2Layers, toLayers vLayers, withdrawalNodes⟩,
    withdrawal_claim0,
    withdrawal_claim1,
    withdrawal_orderedAccept⟩

/-- The frozen PIN-3 withdrawal `5406a314` is accepted by `V2.Campaign.Pin3.accepts 1287`. -/
theorem withdrawal_accepts_proved :
    V2.Campaign.Pin3.accepts 1287 Withdrawal.view.1 Withdrawal.offer :=
  Withdrawal.acceptance.mpr withdrawal_replay_proved

#print axioms withdrawal_final
#print axioms withdrawal_orderedAccept
#print axioms withdrawal_replay_proved
#print axioms withdrawal_accepts_proved
end V2Model.Model5.Replay
