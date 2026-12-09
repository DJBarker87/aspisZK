import AspisRefusalG4dGenericG36
import AspisRefusalG4dTablesG36
import AspisRefusalPackedGenericG36

/-!
# G36 Guard 5 (`G4d`): `1824 × 1824` Schur-Complement Polynomial Matrix,
# Exact Degree Bounds `(99526 → 93982 after Δ²⁴, 174600)`, and Evaluation Bridge

Constructs `g4dSchurPoly : Matrix (Fin 1824) (Fin 1824) (MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31))`
encoding the denominator-cleared Schur complement of `semanticResidual` (`1080 × 1080` top minor)
with `blockDiag(O_0, ..., O_8)` (`744 × 744`, where each `O_l` restricts `leftPhi112 * ownMatrix`
to channel `0` plus the active nonzero channels `S_l` of lane `l`, `∑ |S_l| = 15`).

Proves:
1. `g4dSchurPoly_totalDegree : g4dSchurPoly.det.totalDegree ≤ 99526` (via `det_totalDegree_rowBlocks_le`
   and the exact 24 top-22 thresholds).
2. `g4dSchurPoly_van_dvd : (vandermondePoly 22 _) ^ 24 ∣ g4dSchurPoly.det` (via `van_pow_dvd_det`).
3. `g4dSchurPoly_coeffDeg : coeffDeg g4dSchurPoly.det ≤ 174600` (via `det_coeffDeg_le_rows`).
4. `g4dSchurPoly_eval_det`: whenever `1 + t0^2 ≠ 0`, `1 + t1^2 ≠ 0`, `gammaDet ≠ 0`, `det(B0) ≠ 0`,
   `det(V1) ≠ 0`, and `evalTwo (nativeLineNode ∘ x.queries) (limbVec56Of x) g4dSchurPoly.det ≠ 0`,
   `PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))` holds.
5. `g4d_real_failFrac_of_det_ne_zero`: given `g4dSchurPoly.det ≠ 0`,
   `failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ 384 / 1000`.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace AspisG36.G4dPoly

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic AspisG34.RankGeneric AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric AspisG35.Raw112 AspisG35.G4bCert AspisG35.G4b
open AspisG36.G4dGeneric AspisG36.G4dTables AspisG36.PackedCore AspisG36.PackedGeneric
open MvPolynomial

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 1. 56-Limb `QRing` and `WideE` Polynomials -/

abbrev Chal56Poly := QRing (MvPolynomial (Fin 56) M31)

noncomputable def qVar56 (k : Fin 14) : Chal56Poly :=
  ⟨MvPolynomial.X ⟨4 * k.val, by omega⟩,
   MvPolynomial.X ⟨4 * k.val + 1, by omega⟩,
   MvPolynomial.X ⟨4 * k.val + 2, by omega⟩,
   MvPolynomial.X ⟨4 * k.val + 3, by omega⟩⟩

theorem qdeg_qVar56 (k : Fin 14) : qdeg (qVar56 k) ≤ 1 := by
  rw [qdeg_le_iff]; exact ⟨by simp [qVar56], by simp [qVar56], by simp [qVar56], by simp [qVar56]⟩

noncomputable def qAlpha56 (i : Fin 10) : Chal56Poly := qVar56 ⟨i.val, by omega⟩
noncomputable def qT0_56 : Chal56Poly := qVar56 ⟨10, by omega⟩
noncomputable def qT1_56 : Chal56Poly := qVar56 ⟨11, by omega⟩
noncomputable def qGammaRe56 : Chal56Poly := qVar56 ⟨12, by omega⟩
noncomputable def qGammaIm56 : Chal56Poly := qVar56 ⟨13, by omega⟩

noncomputable def qEval56 (y : Fin 56 → M31) : Chal56Poly →+* QM31 :=
  qm31Equiv.toRingHom.comp (QRing.map (MvPolynomial.eval y))

theorem limb_qEval56 (y : Fin 56 → M31) (p : Chal56Poly) (l : Fin 4) :
    limb (qEval56 y p) l = MvPolynomial.eval y (p.limb l) := by
  unfold qEval56
  simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, Function.comp_apply, RingEquiv.coe_toRingHom]
  rw [qm31Equiv_limb, QRing.map_limb]

theorem qEval56_qVar56 (y : Fin 56 → M31) (k : Fin 14) :
    qEval56 y (qVar56 k) = chal14To56Equiv.symm y k := by
  unfold qEval56 qVar56 chal14To56Equiv qm31Equiv QRing.map
  simp

theorem qEval56_qAlpha56_of_x (x : AttemptChallenge) (i : Fin 10) :
    qEval56 (limbVec56Of x) (qAlpha56 i) = x.alpha i := by
  unfold qAlpha56 limbVec56Of
  rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]
  simp [chal14Of, i.isLt]

theorem qEval56_qT0_of_x (x : AttemptChallenge) :
    qEval56 (limbVec56Of x) qT0_56 = x.t0 := by
  unfold qT0_56 limbVec56Of
  rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]
  simp [chal14Of]

theorem qEval56_qT1_of_x (x : AttemptChallenge) :
    qEval56 (limbVec56Of x) qT1_56 = x.t1 := by
  unfold qT1_56 limbVec56Of
  rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]
  simp [chal14Of]

theorem qEval56_qGammaRe_of_x (x : AttemptChallenge) :
    qEval56 (limbVec56Of x) qGammaRe56 = x.gamma.re := by
  unfold qGammaRe56 limbVec56Of
  rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]
  simp [chal14Of]

theorem qEval56_qGammaIm_of_x (x : AttemptChallenge) :
    qEval56 (limbVec56Of x) qGammaIm56 = x.gamma.im := by
  unfold qGammaIm56 limbVec56Of
  rw [qEval56_qVar56, chal14To56Equiv.symm_apply_apply]
  simp [chal14Of]

noncomputable def lift48To56 : ChalQPoly →+* Chal56Poly :=
  QRing.map (MvPolynomial.rename (Fin.castLE (by omega : 48 ≤ 56))).toRingHom

theorem qdeg_lift48To56 (p : ChalQPoly) : qdeg (lift48To56 p) ≤ qdeg p := by
  rw [qdeg_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_qLimb_le p 0)
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_qLimb_le p 1)
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_qLimb_le p 2)
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_qLimb_le p 3)

theorem limbVec56Of_castLE (x : AttemptChallenge) (i : Fin 48) :
    limbVec56Of x (Fin.castLE (by omega) i) = limbVec48Of x i := by
  unfold limbVec56Of limbVec48Of chal14To56Equiv chal12To48Equiv chal14Of chalVecOf
  have hi : i.val / 4 < 12 := by omega
  by_cases h10 : i.val / 4 < 10
  · simp [h10]
  · have h1011 : i.val / 4 = 10 ∨ i.val / 4 = 11 := by omega
    rcases h1011 with h | h <;> simp [h]

theorem qEval56_lift48To56 (y : Fin 56 → M31) (p : ChalQPoly) :
    qEval56 y (lift48To56 p) = qEvalM (fun i : Fin 48 => y (Fin.castLE (by omega) i)) p := by
  unfold qEval56 qEvalM lift48To56
  simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, Function.comp_apply, RingEquiv.coe_toRingHom]
  congr 1
  rcases p with ⟨a0, a1, a2, a3⟩
  simp only [QRing.map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.eval_rename]
  rfl

theorem qEval56_lift48To56_of_x (x : AttemptChallenge) (p : ChalQPoly) :
    qEval56 (limbVec56Of x) (lift48To56 p) = qEvalM (limbVec48Of x) p := by
  rw [qEval56_lift48To56]
  have hfun : (fun i : Fin 48 => limbVec56Of x (Fin.castLE (by omega) i)) = limbVec48Of x :=
    funext (limbVec56Of_castLE x)
  rw [hfun]

/-! ## 2. Cleared Circle `rawWeight` Polynomials (all 4 channels `s0 ∈ {0, 1, 2, 3}`) -/

noncomputable def circleWeightCleared (s0 m : ℕ) (ia : Bool) (t : ChalQPoly) : ChalQPoly :=
  let den1 := 1 + t ^ 2
  let pref := match s0 with
    | 0 => den1 ^ 2
    | 1 => (2 * t) * den1
    | 2 => (1 - t ^ 2) * den1
    | _ => (1 - t ^ 2) * (2 * t)
  let base := pref * clearedLinePolyGen (linePolyUniZ m) 255 t
  if ia then base - den1 ^ 512 else base

theorem qdeg_circleWeightCleared (s0 m : ℕ) (ia : Bool) (t : ChalQPoly) (ht : qdeg t ≤ 1) :
    qdeg (circleWeightCleared s0 m ia t) ≤ 1024 := by
  unfold circleWeightCleared
  have hden1 : qdeg (1 + t ^ 2) ≤ 2 :=
    (qdeg_add_le _ _).trans (max_le (by rw [qdeg_one]; omega) ((qdeg_pow_le t 2).trans (by omega)))
  have h2t : qdeg (2 * t) ≤ 1 := by
    have h2 : qdeg (2 : ChalQPoly) = 0 := qdeg_natCast 2
    exact (qdeg_mul_le _ _).trans (by omega)
  have h1mt2 : qdeg (1 - t ^ 2) ≤ 2 :=
    (qdeg_sub_le _ _).trans (max_le (by rw [qdeg_one]; omega) ((qdeg_pow_le t 2).trans (by omega)))
  have hpref : qdeg (match s0 with
      | 0 => (1 + t ^ 2) ^ 2
      | 1 => (2 * t) * (1 + t ^ 2)
      | 2 => (1 - t ^ 2) * (1 + t ^ 2)
      | _ => (1 - t ^ 2) * (2 * t)) ≤ 4 := by
    rcases s0 with _ | _ | _ | _
    · exact (qdeg_pow_le _ 2).trans (by omega)
    · exact (qdeg_mul_le _ _).trans (by omega)
    · exact (qdeg_mul_le _ _).trans (by omega)
    · exact (qdeg_mul_le _ _).trans (by omega)
  have hcl : qdeg (clearedLinePolyGen (linePolyUniZ m) 255 t) ≤ 1020 :=
    (qdeg_clearedLinePolyGen _ 255 t ht).trans (by omega)
  have hbase : qdeg ((match s0 with
      | 0 => (1 + t ^ 2) ^ 2
      | 1 => (2 * t) * (1 + t ^ 2)
      | 2 => (1 - t ^ 2) * (1 + t ^ 2)
      | _ => (1 - t ^ 2) * (2 * t)) * clearedLinePolyGen (linePolyUniZ m) 255 t) ≤ 1024 :=
    (qdeg_mul_le _ _).trans (Nat.add_le_add hpref hcl)
  have hden512 : qdeg ((1 + t ^ 2) ^ 512) ≤ 1024 :=
    (qdeg_pow_le _ 512).trans (by omega)
  split_ifs
  · exact (qdeg_sub_le _ _).trans (max_le hbase hden512)
  · exact hbase

private theorem issuedOf_zy_param (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (tp : QM31) (htp : 1 + tp ^ 2 ≠ 0)
    (hp : (if p = 0 then x.t0 else x.t1) = tp) :
    (issuedOf fallback x).zy p = (2 * tp) / (1 + tp ^ 2) := by
  rw [issuedOf_zy fallback x p]
  by_cases hp0 : p = 0
  · rw [ite_eq_left hp0] at hp ⊢; rw [hp]; unfold circleOf; simp [htp]
  · rw [ite_eq_right hp0] at hp ⊢; rw [hp]; unfold circleOf; simp [htp]

private theorem issuedOf_zx_param' (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (tp : QM31) (htp : 1 + tp ^ 2 ≠ 0)
    (hp : (if p = 0 then x.t0 else x.t1) = tp) :
    (issuedOf fallback x).zx p = (1 - tp ^ 2) / (1 + tp ^ 2) := by
  rw [issuedOf_zx fallback x p]
  by_cases hp0 : p = 0
  · rw [ite_eq_left hp0] at hp ⊢; rw [hp]; unfold circleOf; simp [htp]
  · rw [ite_eq_right hp0] at hp ⊢; rw [hp]; unfold circleOf; simp [htp]

theorem circleWeightCleared_eval (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (d row : Fin 1024) (htd : tau d.val = row.val)
    (tP : ChalQPoly) (tp : QM31)
    (hteval : qEvalM (limbVec48Of x) tP = tp)
    (hp : (if p = 0 then x.t0 else x.t1) = tp)
    (htp : 1 + tp ^ 2 ≠ 0) :
    qEvalM (limbVec48Of x) (circleWeightCleared (d.val % 4) (d.val / 4) (decide (¬ R0P.CopyActiveRow row)) tP) =
      (1 + tp ^ 2) ^ 512 *
        (if decide (¬ R0P.CopyActiveRow row) then
          rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row -
            rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ 0
        else rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row) := by
  have hzx := issuedOf_zx_param' fallback x p tp htp hp
  have hzy := issuedOf_zy_param fallback x p tp htp hp
  have hdm : (linePolyUniZ (d.val / 4)).natDegree ≤ 255 :=
    (linePolyUniZ_natDegree_le (d.val / 4)).trans (by omega)
  have hcl : qEvalM (limbVec48Of x) (clearedLinePolyGen (linePolyUniZ (d.val / 4)) 255 tP) =
      (1 + tp ^ 2) ^ (2 * 255) *
        PTOP.ProtocolRecords.lineBasis (d.val / 4) (2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1) := by
    rw [clearedLinePolyGen_map, hteval, clearedLinePolyGen_eval_field _ 255 hdm tp htp, linePolyUniZ_eval_qm31]
    have h2u : 2 * ((1 - tp ^ 2) / (1 + tp ^ 2)) ^ 2 - 1 =
        2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1 := by
      rw [hzx]; ring
    rw [h2u]
  have hpref_eval : qEvalM (limbVec48Of x) (match d.val % 4 with
        | 0 => (1 + tP ^ 2) ^ 2
        | 1 => (2 * tP) * (1 + tP ^ 2)
        | 2 => (1 - tP ^ 2) * (1 + tP ^ 2)
        | _ => (1 - tP ^ 2) * (2 * tP)) =
      (1 + tp ^ 2) ^ 2 * (match d.val % 4 with
        | 0 => (1 : QM31)
        | 1 => (issuedOf fallback x).zy p
        | 2 => (issuedOf fallback x).zx p
        | _ => (issuedOf fallback x).zx p * (issuedOf fallback x).zy p) := by
    have hm : d.val % 4 = 0 ∨ d.val % 4 = 1 ∨ d.val % 4 = 2 ∨ d.val % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h, map_pow, map_add, map_sub, map_mul, map_one,
      map_ofNat, hteval, hzx, hzy] <;> field_simp [htp]
  have hrw := rawWeight_eval_circle fallback x p d row htd
  have hrw0 := rawWeight_eval_circle fallback x p 0 0 (by decide)
  have hlb0 : PTOP.ProtocolRecords.lineBasis 0
      (2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1) = 1 := by
    simp [PTOP.ProtocolRecords.lineBasis]
  simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, one_mul, hlb0] at hrw0
  have hbase_eval : qEvalM (limbVec48Of x)
      ((match d.val % 4 with
        | 0 => (1 + tP ^ 2) ^ 2
        | 1 => (2 * tP) * (1 + tP ^ 2)
        | 2 => (1 - tP ^ 2) * (1 + tP ^ 2)
        | _ => (1 - tP ^ 2) * (2 * tP)) * clearedLinePolyGen (linePolyUniZ (d.val / 4)) 255 tP) =
      (1 + tp ^ 2) ^ 512 * rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row := by
    rw [map_mul, hpref_eval, hcl, hrw]
    rw [show (1 + tp ^ 2) ^ 512 = (1 + tp ^ 2) ^ 2 * (1 + tp ^ 2) ^ (2 * 255) by rw [← pow_add]]
    ac_rfl
  unfold circleWeightCleared
  dsimp only
  split_ifs
  · rw [map_sub, hbase_eval, hrw0, map_pow, map_add, map_one, map_pow, hteval, mul_sub, mul_one]
  · exact hbase_eval

/-! ## 3. `WideE` Compensation and `balancedSemantics` Polynomials over `Fin 56` -/

noncomputable def wideUQ56 : Chal56Poly := ⟨0, 0, 1, 0⟩

theorem qdeg_wideUQ56 : qdeg wideUQ56 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [qdeg_le_iff]; exact ⟨by simp [wideUQ56], by simp [wideUQ56], by simp [wideUQ56], by simp [wideUQ56]⟩

theorem qEval56_wideUQ56 (y : Fin 56 → M31) : qEval56 y wideUQ56 = wideU := by
  unfold qEval56 wideUQ56 qm31Equiv QRing.map wideU; simp

noncomputable def wMul56 (x y : Chal56Poly × Chal56Poly) : Chal56Poly × Chal56Poly :=
  (x.1 * y.1 + wideUQ56 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

noncomputable def wPow56 (x : Chal56Poly × Chal56Poly) : ℕ → Chal56Poly × Chal56Poly
  | 0 => (1, 0)
  | n + 1 => wMul56 (wPow56 x n) x

theorem qdeg_wPow56 (x : Chal56Poly × Chal56Poly) (hx1 : qdeg x.1 ≤ 1) (hx2 : qdeg x.2 ≤ 1) :
    ∀ n : ℕ, qdeg (wPow56 x n).1 ≤ n ∧ qdeg (wPow56 x n).2 ≤ n
  | 0 => ⟨by rw [wPow56, qdeg_one], by rw [wPow56, qdeg_zero]⟩
  | n + 1 => by
    rcases qdeg_wPow56 x hx1 hx2 n with ⟨h1, h2⟩
    unfold wPow56 wMul56
    constructor
    · refine (qdeg_add_le _ _).trans (max_le ((qdeg_mul_le _ _).trans (by omega)) ?_)
      have hwu := qdeg_wideUQ56
      exact (qdeg_mul_le _ _).trans (by have := qdeg_mul_le (wPow56 x n).2 x.2; omega)
    · exact (qdeg_add_le _ _).trans (max_le ((qdeg_mul_le _ _).trans (by omega))
        ((qdeg_mul_le _ _).trans (by omega)))

theorem wPow56_eval (y : Fin 56 → M31) (x : Chal56Poly × Chal56Poly) (g : WideE)
    (h1 : qEval56 y x.1 = g.re) (h2 : qEval56 y x.2 = g.im) :
    ∀ n : ℕ, qEval56 y (wPow56 x n).1 = (g ^ n).re ∧ qEval56 y (wPow56 x n).2 = (g ^ n).im
  | 0 => by simp [wPow56]; exact ⟨rfl, rfl⟩
  | n + 1 => by
    rcases wPow56_eval y x g h1 h2 n with ⟨ih1, ih2⟩
    unfold wPow56 wMul56
    rw [pow_succ]
    simp only [map_add, map_mul, qEval56_wideUQ56, ih1, ih2, h1, h2]
    exact ⟨by simp [QuadraticAlgebra.re_mul]; ring, by simp [QuadraticAlgebra.im_mul]⟩

noncomputable def qGammaPow56 (n : ℕ) : Chal56Poly × Chal56Poly :=
  wPow56 (qGammaRe56, qGammaIm56) n

noncomputable def qGammaDet56 : Chal56Poly :=
  (qGammaPow56 27).1 * (qGammaPow56 28).2 - (qGammaPow56 27).2 * (qGammaPow56 28).1

noncomputable def qCompNumA56 (ln : Fin 10) : Chal56Poly :=
  (qGammaPow56 (16 + ln.val)).1 * (qGammaPow56 28).2 -
    (qGammaPow56 (16 + ln.val)).2 * (qGammaPow56 28).1

noncomputable def qCompNumB56 (ln : Fin 10) : Chal56Poly :=
  (qGammaPow56 27).1 * (qGammaPow56 (16 + ln.val)).2 -
    (qGammaPow56 27).2 * (qGammaPow56 (16 + ln.val)).1

theorem qdeg_qGammaDet56 : qdeg qGammaDet56 ≤ 55 := by
  unfold qGammaDet56 qGammaPow56
  have h27 := qdeg_wPow56 (qGammaRe56, qGammaIm56) (qdeg_qVar56 _) (qdeg_qVar56 _) 27
  have h28 := qdeg_wPow56 (qGammaRe56, qGammaIm56) (qdeg_qVar56 _) (qdeg_qVar56 _) 28
  exact (qdeg_sub_le _ _).trans (max_le ((qdeg_mul_le _ _).trans (by omega))
    ((qdeg_mul_le _ _).trans (by omega)))

theorem qdeg_qCompNumA56 (ln : Fin 10) : qdeg (qCompNumA56 ln) ≤ 53 := by
  unfold qCompNumA56 qGammaPow56
  have hL := qdeg_wPow56 (qGammaRe56, qGammaIm56) (qdeg_qVar56 _) (qdeg_qVar56 _) (16 + ln.val)
  have h28 := qdeg_wPow56 (qGammaRe56, qGammaIm56) (qdeg_qVar56 _) (qdeg_qVar56 _) 28
  have hln := ln.isLt
  exact (qdeg_sub_le _ _).trans (max_le ((qdeg_mul_le _ _).trans (by omega))
    ((qdeg_mul_le _ _).trans (by omega)))

theorem qdeg_qCompNumB56 (ln : Fin 10) : qdeg (qCompNumB56 ln) ≤ 52 := by
  unfold qCompNumB56 qGammaPow56
  have hL := qdeg_wPow56 (qGammaRe56, qGammaIm56) (qdeg_qVar56 _) (qdeg_qVar56 _) (16 + ln.val)
  have h27 := qdeg_wPow56 (qGammaRe56, qGammaIm56) (qdeg_qVar56 _) (qdeg_qVar56 _) 27
  have hln := ln.isLt
  exact (qdeg_sub_le _ _).trans (max_le ((qdeg_mul_le _ _).trans (by omega))
    ((qdeg_mul_le _ _).trans (by omega)))

theorem qGammaDet56_eval (fallback : QM31 × QM31) (x : AttemptChallenge) :
    qEval56 (limbVec56Of x) qGammaDet56 = gammaDet (issuedOf fallback x) := by
  have h27 := wPow56_eval (limbVec56Of x) (qGammaRe56, qGammaIm56) x.gamma
    (qEval56_qGammaRe_of_x x) (qEval56_qGammaIm_of_x x) 27
  have h28 := wPow56_eval (limbVec56Of x) (qGammaRe56, qGammaIm56) x.gamma
    (qEval56_qGammaRe_of_x x) (qEval56_qGammaIm_of_x x) 28
  unfold qGammaDet56 qGammaPow56 gammaDet
  rw [issuedOf_gamma fallback x]
  simp only [map_sub, map_mul, h27.1, h27.2, h28.1, h28.2]

theorem qCompNumAB56_eval (fallback : QM31 × QM31) (x : AttemptChallenge) (ln : Fin 10) :
    qEval56 (limbVec56Of x) (qCompNumA56 ln) =
      gammaDet (issuedOf fallback x) * (compensation (issuedOf fallback x) ln).1 ∧
    qEval56 (limbVec56Of x) (qCompNumB56 ln) =
      gammaDet (issuedOf fallback x) * (compensation (issuedOf fallback x) ln).2 ↔
      gammaDet (issuedOf fallback x) ≠ 0 ∨
        (qEval56 (limbVec56Of x) (qCompNumA56 ln) = 0 ∧ qEval56 (limbVec56Of x) (qCompNumB56 ln) = 0) := by
  have hL := wPow56_eval (limbVec56Of x) (qGammaRe56, qGammaIm56) x.gamma
    (qEval56_qGammaRe_of_x x) (qEval56_qGammaIm_of_x x) (16 + ln.val)
  have h27 := wPow56_eval (limbVec56Of x) (qGammaRe56, qGammaIm56) x.gamma
    (qEval56_qGammaRe_of_x x) (qEval56_qGammaIm_of_x x) 27
  have h28 := wPow56_eval (limbVec56Of x) (qGammaRe56, qGammaIm56) x.gamma
    (qEval56_qGammaRe_of_x x) (qEval56_qGammaIm_of_x x) 28
  unfold qCompNumA56 qCompNumB56 qGammaPow56 compensation
  rw [issuedOf_gamma fallback x]
  simp only [map_sub, map_mul, hL.1, hL.2, h27.1, h27.2, h28.1, h28.2]
  by_cases hg : gammaDet (issuedOf fallback x) = 0
  · simp [hg]
  · simp [hg, mul_div_cancel₀ _ hg]

/-! ### `balancedSemantics` polynomial in `Chal56Poly` (`qdeg ≤ 35`) -/

noncomputable def qTower56 (i : Fin 4) : Chal56Poly :=
  match i.val with
  | 0 => 1
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

theorem qdeg_qTower56 (i : Fin 4) : qdeg (qTower56 i) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [qdeg_le_iff]; fin_cases i <;> simp [qTower56]

theorem qEval56_qTower56 (y : Fin 56 → M31) (i : Fin 4) :
    qEval56 y (qTower56 i) = PTOP.GuardModel.tower i := by
  fin_cases i <;> (unfold qEval56 qTower56 qm31Equiv QRing.map PTOP.GuardModel.tower wideU; simp)

noncomputable def qSemTower56 (lane : ℕ) : Chal56Poly :=
  if lane = 27 then 1 else qTower56 ⟨(lane - 16) % 4, by omega⟩

theorem qdeg_qSemTower56 (lane : ℕ) : qdeg (qSemTower56 lane) = 0 := by
  unfold qSemTower56; split_ifs
  · exact qdeg_one
  · exact qdeg_qTower56 _

theorem qEval56_qSemTower56 (y : Fin 56 → M31) (lane : ℕ) :
    qEval56 y (qSemTower56 lane) = semanticTower lane := by
  unfold qSemTower56 semanticTower; split_ifs
  · exact map_one _
  · exact qEval56_qTower56 y _

noncomputable def qSemWeight56 (lane j : ℕ) : Chal56Poly :=
  ((3 + 22 * j + if lane = 27 then 16 * (17 + 8 * j) else 0 : ℕ) : Chal56Poly)

noncomputable def qSemLinear56 (lane row round : ℕ) : Chal56Poly :=
  ∑ j : Fin 10, if j.val < round then qAlpha56 j * qSemWeight56 lane j.val
    else if round < j.val ∧ bit row j.val then qSemWeight56 lane j.val else 0

theorem qdeg_qSemLinear56 (lane row round : ℕ) : qdeg (qSemLinear56 lane row round) ≤ 1 := by
  refine qdeg_sum_le _ _ 1 fun j _ => ?_
  split_ifs
  · exact (qdeg_mul_le _ _).trans (by rw [qSemWeight56, qdeg_natCast]; have := qdeg_qVar56 ⟨j.val, by omega⟩; exact this)
  · rw [qSemWeight56, qdeg_natCast]; omega
  · rw [qdeg_zero]; omega

noncomputable def qPolyCoeff56 (lane row round k : ℕ) : Chal56Poly :=
  (if k ≤ exponent lane then
    ((Nat.choose (exponent lane) k : ℕ) : Chal56Poly) *
      qSemLinear56 lane row round ^ (exponent lane - k) * qSemWeight56 lane round ^ k
   else 0) + if lane = 27 ∧ k = 0 then 1 else 0

theorem qdeg_qPolyCoeff56 (lane row round k : ℕ) (hl : exponent lane ≤ 26) :
    qdeg (qPolyCoeff56 lane row round k) ≤ 26 := by
  unfold qPolyCoeff56
  refine (qdeg_add_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · refine (qdeg_mul_le _ _).trans ?_
      have h1 : qdeg (((Nat.choose (exponent lane) k : ℕ) : Chal56Poly) *
          qSemLinear56 lane row round ^ (exponent lane - k)) ≤ exponent lane - k := by
        refine (qdeg_mul_le _ _).trans ?_
        rw [qdeg_natCast, zero_add]
        exact (qdeg_pow_le _ _).trans ((Nat.mul_le_mul_left _ (qdeg_qSemLinear56 lane row round)).trans (by simp))
      have h2 : qdeg (qSemWeight56 lane round ^ k) ≤ 0 := by
        exact (qdeg_pow_le _ _).trans (by rw [qSemWeight56, qdeg_natCast]; simp)
      omega
    · rw [qdeg_zero]; omega
  · split_ifs <;> [rw [qdeg_one]; rw [qdeg_zero]] <;> omega

noncomputable def qSemPrefix56 (row round : ℕ) : Chal56Poly :=
  ∏ j : Fin 10, if j.val < round then
    (if bit row j.val then qAlpha56 j else 1 - qAlpha56 j) else 1

theorem qdeg_qSemPrefix56 (row round : ℕ) (hr : round ≤ 9) :
    qdeg (qSemPrefix56 row round) ≤ 9 := by
  refine (qdeg_prod_le _ _ (fun j : Fin 10 => if j.val < round then 1 else 0) fun j _ => ?_).trans ?_
  · split_ifs
    · exact qdeg_qVar56 _
    · exact (qdeg_sub_le _ _).trans (max_le (by rw [qdeg_one]; omega) (qdeg_qVar56 _))
    · rw [qdeg_one]
  · calc ∑ j : Fin 10, (if j.val < round then 1 else 0)
        ≤ ∑ j : Fin 10, (if j.val < 9 then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs <;> omega
      _ = 9 := by decide

noncomputable def qSemantics56 (lane row : ℕ) (coord : Fin 271) : Chal56Poly :=
  if lane = 28 then
    ∑ j : Fin 56, if tau j.val = row then
      let k := j.val % 28
      let i := 8 + j.val / 28
      if coord.val = 0 then (if k = 0 then 1024 else 512)
      else if 0 < k ∧ coord.val = 1 + 27 * i + k - 1 then (if i = 8 then 2 else 1) else 0
    else 0
  else if coord.val = 0 then
    ((∑ j : Fin 10, if bit row j.val then qSemWeight56 lane j.val else 0) ^ exponent lane +
      if lane = 27 then 1 else 0) * qSemTower56 lane
  else
    let round := (coord.val - 1) / 27
    let k := (coord.val - 1) % 27 + 1
    qSemPrefix56 row round * qSemTower56 lane *
      ((if bit row round then 0 else qPolyCoeff56 lane row round k) +
       (if bit row round then qPolyCoeff56 lane row round (k - 1)
        else -qPolyCoeff56 lane row round (k - 1)))

theorem qdeg_qSemantics56 (lane row : ℕ) (coord : Fin 271) (hl : exponent lane ≤ 26) :
    qdeg (qSemantics56 lane row coord) ≤ 35 := by
  unfold qSemantics56
  by_cases h28 : lane = 28
  · rw [ite_eq_left h28]
    refine qdeg_sum_le _ _ 35 fun j _ => ?_
    dsimp only
    have hnat : ∀ n : ℕ, qdeg ((n : ℕ) : Chal56Poly) ≤ 35 := fun n => by rw [qdeg_natCast]; omega
    split_ifs
    · exact hnat 1024
    · exact hnat 512
    · exact hnat 2
    · rw [qdeg_one]; omega
    · rw [qdeg_zero]; omega
    · rw [qdeg_zero]; omega
  · rw [ite_eq_right h28]
    by_cases hc0 : coord.val = 0
    · rw [ite_eq_left hc0]
      refine (qdeg_mul_le _ _).trans ?_
      rw [qdeg_qSemTower56, add_zero]
      refine (qdeg_add_le _ _).trans (max_le ?_ (by split_ifs <;> [rw [qdeg_one]; rw [qdeg_zero]] <;> omega))
      refine (qdeg_pow_le _ _).trans ?_
      have hs : qdeg (∑ j : Fin 10, if bit row j.val then qSemWeight56 lane j.val else 0) ≤ 0 :=
        qdeg_sum_le _ _ 0 fun j _ => by split_ifs <;> [rw [qSemWeight56, qdeg_natCast]; rw [qdeg_zero]]
      exact (Nat.mul_le_mul_left _ hs).trans (by simp)
    · rw [ite_eq_right hc0]
      dsimp only
      have hrc : coord.val < 271 := coord.isLt
      have hr9 : (coord.val - 1) / 27 ≤ 9 := by omega
      have hp := qdeg_qSemPrefix56 row ((coord.val - 1) / 27) hr9
      have ht := qdeg_qSemTower56 lane
      have hc1 := qdeg_qPolyCoeff56 lane row ((coord.val - 1) / 27) ((coord.val - 1) % 27 + 1) hl
      have hc0' := qdeg_qPolyCoeff56 lane row ((coord.val - 1) / 27) ((coord.val - 1) % 27 + 1 - 1) hl
      refine (qdeg_mul_le _ _).trans ?_
      have hL : qdeg (qSemPrefix56 row ((coord.val - 1) / 27) * qSemTower56 lane) ≤ 9 :=
        (qdeg_mul_le _ _).trans (by omega)
      have hR : qdeg ((if bit row ((coord.val - 1) / 27) then 0 else qPolyCoeff56 lane row ((coord.val - 1) / 27) ((coord.val - 1) % 27 + 1)) +
          (if bit row ((coord.val - 1) / 27) then qPolyCoeff56 lane row ((coord.val - 1) / 27) ((coord.val - 1) % 27 + 1 - 1)
           else -qPolyCoeff56 lane row ((coord.val - 1) / 27) ((coord.val - 1) % 27 + 1 - 1))) ≤ 26 := by
        refine (qdeg_add_le _ _).trans (max_le ?_ ?_)
        · by_cases hb : bit row ((coord.val - 1) / 27) = true
          · rw [ite_eq_left hb, qdeg_zero]; omega
          · rw [ite_eq_right hb]; exact hc1
        · by_cases hb : bit row ((coord.val - 1) / 27) = true
          · rw [ite_eq_left hb]; exact hc0'
          · rw [ite_eq_right hb]; exact (qdeg_neg_le _).trans hc0'
      omega

theorem qSemantics56_eval (fallback : QM31 × QM31) (x : AttemptChallenge)
    (lane row : ℕ) (coord : Fin 271) :
    qEval56 (limbVec56Of x) (qSemantics56 lane row coord) =
      semantics (issuedOf fallback x) lane row coord := by
  have hwt : ∀ j, qEval56 (limbVec56Of x) (qSemWeight56 lane j) = semanticWeight lane j := fun j => by
    unfold qSemWeight56 semanticWeight
    rw [map_natCast]
  have hlin : ∀ rnd, qEval56 (limbVec56Of x) (qSemLinear56 lane row rnd) =
      semanticLinear (issuedOf fallback x) lane row rnd := fun rnd => by
    unfold qSemLinear56 semanticLinear
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_mul, qEval56_qAlpha56_of_x, issuedOf_alpha, hwt]
  have hpc : ∀ rnd k, qEval56 (limbVec56Of x) (qPolyCoeff56 lane row rnd k) =
      polyCoefficient (issuedOf fallback x) lane row rnd k := fun rnd k => by
    unfold qPolyCoeff56 polyCoefficient
    rw [map_add]
    congr 1
    · split_ifs <;> simp [map_mul, map_pow, hlin, hwt]
    · split_ifs <;> simp
  have hpref : ∀ rnd, qEval56 (limbVec56Of x) (qSemPrefix56 row rnd) =
      semanticPrefix (issuedOf fallback x) row rnd := fun rnd => by
    unfold qSemPrefix56 semanticPrefix
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_sub, qEval56_qAlpha56_of_x, issuedOf_alpha]
  unfold qSemantics56 semantics
  by_cases h28 : lane = 28
  · rw [ite_eq_left h28, ite_eq_left h28, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs <;> simp [map_ofNat]
  · rw [ite_eq_right h28, ite_eq_right h28]
    by_cases hc0 : coord.val = 0
    · rw [ite_eq_left hc0, ite_eq_left hc0, map_mul, map_add, map_pow, map_sum, qEval56_qSemTower56]
      congr 1; congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hwt]
      · split_ifs <;> simp
    · rw [ite_eq_right hc0, ite_eq_right hc0]
      dsimp only
      rw [map_mul, map_mul, map_add, hpref, qEval56_qSemTower56]
      congr 1; congr 1
      · split_ifs <;> simp [hpc]
      · split_ifs <;> simp [hpc]

noncomputable def qBalSem56 (lane : ℕ) (row : Fin 1024) (coord : Fin 271) : Chal56Poly :=
  if decide (¬ R0P.CopyActiveRow row) then
    qSemantics56 lane row.val coord - qSemantics56 lane 0 coord
  else qSemantics56 lane row.val coord

theorem qdeg_qBalSem56 (lane : ℕ) (row : Fin 1024) (coord : Fin 271) (hl : exponent lane ≤ 26) :
    qdeg (qBalSem56 lane row coord) ≤ 35 := by
  unfold qBalSem56; split_ifs
  · exact (qdeg_sub_le _ _).trans (max_le (qdeg_qSemantics56 _ _ _ hl) (qdeg_qSemantics56 _ _ _ hl))
  · exact qdeg_qSemantics56 _ _ _ hl

theorem qBalSem56_eval (fallback : QM31 × QM31) (x : AttemptChallenge)
    (lane : ℕ) (row : Fin 1024) (coord : Fin 271) :
    qEval56 (limbVec56Of x) (qBalSem56 lane row coord) =
      balancedSemantics (issuedOf fallback x) lane row coord := by
  unfold qBalSem56 balancedSemantics
  have hiff : inactive (issuedOf fallback x) row ↔ ¬ R0P.CopyActiveRow row := by
    rw [issuedOf_inactive_iff fallback x row]
    simp [R0P.copyInactiveRows]
  by_cases h : ¬ R0P.CopyActiveRow row
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left (hiff.mpr h), Pi.sub_apply,
      map_sub, qSemantics56_eval, qSemantics56_eval]
  · rw [ite_eq_right (by simp [h]), ite_eq_right (fun hc => h (hiff.mp hc)), qSemantics56_eval]

noncomputable def qClearedComp56 (ln : Fin 10) (row : Fin 1024) (coord : Fin 270) : Chal56Poly :=
  let c : Fin 271 := ⟨coord.val, by omega⟩
  qGammaDet56 * qBalSem56 (16 + ln.val) row c -
    qCompNumA56 ln * qBalSem56 27 row c -
    qCompNumB56 ln * qBalSem56 28 row c

theorem qdeg_qClearedComp56 (ln : Fin 10) (row : Fin 1024) (coord : Fin 270) :
    qdeg (qClearedComp56 ln row coord) ≤ 90 := by
  have heL : exponent (16 + ln.val) ≤ 26 := by
    have hlt := ln.isLt; interval_cases hlv : ln.val <;> decide
  have he27 : exponent 27 ≤ 26 := by decide
  have he28 : exponent 28 ≤ 26 := by decide
  have h1 : qdeg (qGammaDet56 * qBalSem56 (16 + ln.val) row ⟨coord.val, by omega⟩) ≤ 90 :=
    (qdeg_mul_le _ _).trans (by have := qdeg_qGammaDet56; have := qdeg_qBalSem56 _ row ⟨coord.val, by omega⟩ heL; omega)
  have h2 : qdeg (qCompNumA56 ln * qBalSem56 27 row ⟨coord.val, by omega⟩) ≤ 88 :=
    (qdeg_mul_le _ _).trans (by have := qdeg_qCompNumA56 ln; have := qdeg_qBalSem56 27 row ⟨coord.val, by omega⟩ he27; omega)
  have h3 : qdeg (qCompNumB56 ln * qBalSem56 28 row ⟨coord.val, by omega⟩) ≤ 87 :=
    (qdeg_mul_le _ _).trans (by have := qdeg_qCompNumB56 ln; have := qdeg_qBalSem56 28 row ⟨coord.val, by omega⟩ he28; omega)
  unfold qClearedComp56; dsimp only
  exact (qdeg_sub_le _ _).trans (max_le ((qdeg_sub_le _ _).trans (max_le h1 (h2.trans (by omega)))) (h3.trans (by omega)))

theorem qClearedComp56_eval (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hgd : gammaDet (issuedOf fallback x) ≠ 0)
    (ln : Fin 10) (row : Fin 1024) (coord : Fin 270) (l : Fin 4) :
    limb (qEval56 (limbVec56Of x) (qClearedComp56 ln row coord)) l =
      (QRing.mulMat4 (qm31Equiv.symm (gammaDet (issuedOf fallback x)))).mulVec
        (fun t : Fin 4 => compensated (issuedOf fallback x) ln row ⟨4 * coord.val + t.val, by omega⟩) l := by
  have hab := (qCompNumAB56_eval fallback x ln).mpr (Or.inl hgd)
  set c := issuedOf fallback x
  have hcomp_vec : (fun t : Fin 4 => compensated c ln row ⟨4 * coord.val + t.val, by omega⟩) =
      limb (balancedSemantics c (16 + ln.val) row ⟨coord.val, by omega⟩ -
        (compensation c ln).1 * balancedSemantics c 27 row ⟨coord.val, by omega⟩ -
        (compensation c ln).2 * balancedSemantics c 28 row ⟨coord.val, by omega⟩) := by
    funext t
    unfold compensated
    rcases hcp : compensation c ln with ⟨a, b⟩
    dsimp only
    have hdiv : (⟨(4 * coord.val + t.val) / 4, by omega⟩ : Fin 271) = ⟨coord.val, by omega⟩ :=
      Fin.ext (by dsimp; have := t.isLt; omega)
    have hmod : (⟨(4 * coord.val + t.val) % 4, by omega⟩ : Fin 4) = t :=
      Fin.ext (by dsimp; have := t.isLt; omega)
    rw [hdiv, hmod]
  rw [hcomp_vec, mulMat4_qm31_mulVec]
  refine congrArg (fun z => limb z l) ?_
  unfold qClearedComp56; dsimp only
  rw [map_sub, map_sub, map_mul, map_mul, map_mul,
    qGammaDet56_eval fallback x, hab.1, hab.2,
    qBalSem56_eval fallback x, qBalSem56_eval fallback x, qBalSem56_eval fallback x]
  dsimp only [c]
  ring

/-! ## 4. Layout of the `1824 × 1824` Schur-Complement Polynomial Matrix `g4dSchurPoly` -/

/-- The 15 active `(lane, s)` nonzero-channel blocks (`s ∈ {1, 2, 3}`). -/
def g4dS123Blocks : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3),
   (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3),
   (4, 1), (5, 1), (6, 1)]

private theorem g4dS123Blocks_fst_lt10 (u : Fin 15) :
    (g4dS123Blocks.getD u.val (0, 1)).1 < 10 := by
  fin_cases u <;> decide

private theorem g4dS123Blocks_snd_mem (u : Fin 15) :
    (g4dS123Blocks.getD u.val (0, 1)).2 = 1 ∨
    (g4dS123Blocks.getD u.val (0, 1)).2 = 2 ∨
    (g4dS123Blocks.getD u.val (0, 1)).2 = 3 := by
  fin_cases u <;> decide

/-- The 24 active `(lane, s)` query blocks: 9 channel-0 blocks + 15 nonzero-channel blocks. -/
def g4dQueryBlocks : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)] ++ g4dS123Blocks

/-- Exact 22nd-largest degree thresholds `T_b` for the 24 query blocks (gives `∑ = 99526`). -/
def g4dThresh24 : List ℕ :=
  [230, 220, 188, 184, 168, 168, 168, 164, 164,
   204, 224, 201, 168, 168, 64, 168, 80, 32, 156, 13, 13, 36, 36, 80]

/-- Inverse of `tau` on `0..1023` (`tau` is an involution!). -/
def invTauNat (r : ℕ) : ℕ :=
  (r % 4) * 64 + (r / 4 % 4) * 256 + (r / 16 % 4) * 16 + (r / 64 % 4) + (r / 256 % 4) * 4

theorem tau_invTauNat_check :
    allRange (fun r => (invTauNat r < 1024) && (tau (invTauNat r) == r)) 0 1024 = true := by
  decide

theorem tau_invTauNat (r : Fin 1024) : invTauNat r.val < 1024 ∧ tau (invTauNat r.val) = r.val := by
  have h := allRange_spec tau_invTauNat_check r.val (Nat.zero_le _) r.isLt
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h

private theorem list_getD_drop_nat (xs : List ℕ) (k i : ℕ) :
    (xs.drop k).getD i 0 = xs.getD (k + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem g4dOwnTree_eq (j : ℕ) (hj : j < 112) :
    g4dOwnTree.getD 0 j = Tables.own.getD j 0 := by
  have h := allRange_spec g4dOwnTree_ok j (Nat.zero_le _) hj
  simpa [beq_iff_eq] using h

theorem g4dSemTree_eq (j : ℕ) (hj : j < 1080) :
    g4dSemTree.getD 0 j = Tables.semantic.getD j 0 := by
  by_cases h0 : j < 270
  · have h := allRange_spec g4dSemChunk0_ok j (Nat.zero_le _) h0
    simpa [beq_iff_eq, g4dSemRem0] using h
  · by_cases h1 : j < 540
    · have h := allRange_spec g4dSemChunk1_ok (j - 270) (Nat.zero_le _) (by omega)
      simp only [beq_iff_eq, g4dSemRem1, g4dSemRem0, list_getD_drop_nat] at h
      simpa [show 270 + (j - 270) = j by omega] using h
    · by_cases h2 : j < 810
      · have h := allRange_spec g4dSemChunk2_ok (j - 540) (Nat.zero_le _) (by omega)
        simp only [beq_iff_eq, g4dSemRem2, g4dSemRem1, g4dSemRem0, list_getD_drop_nat] at h
        simpa [show 540 + (j - 540) = j by omega, show 270 + (270 + (j - 540)) = j by omega] using h
      · have h := allRange_spec g4dSemChunk3_ok (j - 810) (Nat.zero_le _) (by omega)
        simp only [beq_iff_eq, g4dSemRem3, g4dSemRem2, g4dSemRem1, g4dSemRem0, list_getD_drop_nat] at h
        simpa [show 810 + (j - 810) = j by omega, show 270 + (270 + (270 + (j - 810))) = j by omega] using h

/-- Metadata `(lane, row)` for every column `j : Fin 1824` of `g4dSchurPoly`. -/
def g4dColLane (j : Fin 1824) : Fin 10 :=
  if h1 : j.val < 414 then ⟨j.val / 46, by omega⟩
  else if h2 : j.val < 744 then
    let b := g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)
    ⟨b.1 % 10, Nat.mod_lt _ (by decide)⟩
  else (semanticCell ⟨j.val - 744, by omega⟩).1

def g4dColRow (j : Fin 1824) : Fin 1024 :=
  if h1 : j.val < 414 then
    ownRows ⟨g4bS0Idx.getD (j.val % 46) 0 % 112, Nat.mod_lt _ (by decide)⟩
  else if h2 : j.val < 744 then
    let b := g4dS123Blocks.getD ((j.val - 414) / 22) (0, 1)
    let lst := if b.2 = 1 then g4bS1Idx else if b.2 = 2 then g4bS2Idx else g4bS3Idx
    ownRows ⟨lst.getD ((j.val - 414) % 22) 0 % 112, Nat.mod_lt _ (by decide)⟩
  else (semanticCell ⟨j.val - 744, by omega⟩).2

/-- Cleared `rawWeight` polynomial (in `Chal56Poly`) for row `r : Fin 1024`, kind `k : Fin 6`. -/
noncomputable def g4dWeightQ56 (k : Fin 6) (row : Fin 1024) : Chal56Poly :=
  let ia := decide (¬ R0P.CopyActiveRow row)
  let d := invTauNat row.val
  match k.val with
  | 0 => lift48To56 (if ia then qEqPoly row.val qAlpha - qEqPoly 0 qAlpha else qEqPoly row.val qAlpha)
  | 1 => lift48To56 (if ia then qEqPoly row.val qSuccPoint - qEqPoly 0 qSuccPoint else qEqPoly row.val qSuccPoint)
  | 2 => lift48To56 (if ia then qEqPoly row.val qXor12Point - qEqPoly 0 qXor12Point else qEqPoly row.val qXor12Point)
  | 3 => lift48To56 (if ia then qExtraPoly d - qExtraPoly 0 else qExtraPoly d)
  | 4 => lift48To56 (circleWeightCleared (d % 4) (d / 4) ia qT0)
  | _ => lift48To56 (circleWeightCleared (d % 4) (d / 4) ia qT1)

/-- The `1824 × 1824` denominator-cleared Schur-complement polynomial matrix over `(M31[56])[22]`. -/
noncomputable def g4dSchurPoly :
    Matrix (Fin 1824) (Fin 1824) (MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) :=
  Matrix.of fun i j =>
    let lnJ := g4dColLane j
    let rowJ := g4dColRow j
    let dJ := invTauNat rowJ.val
    let iaJ := decide (¬ R0P.CopyActiveRow rowJ)
    if h1 : i.val < 414 then
      let lnI := i.val / 46
      let rI := i.val % 46
      if lnI = lnJ.val then
        if h24 : rI < 24 then
          MvPolynomial.C ((g4dWeightQ56 ⟨rI / 4, by omega⟩ rowJ).limb ⟨rI % 4, by omega⟩)
        else
          let q : Fin 22 := ⟨rI - 24, by omega⟩
          if dJ % 4 = 0 then
            if iaJ then linePolyMv (dJ / 4) (MvPolynomial.X q) - 1
            else linePolyMv (dJ / 4) (MvPolynomial.X q)
          else
            if iaJ then -1 else 0
      else 0
    else if h2 : i.val < 744 then
      let u := (i.val - 414) / 22
      let q : Fin 22 := ⟨(i.val - 414) % 22, by omega⟩
      let b := g4dS123Blocks.getD u (0, 1)
      if b.1 = lnJ.val ∧ b.2 = dJ % 4 then
        linePolyMv (dJ / 4) (MvPolynomial.X q)
      else 0
    else
      let coord := i.val - 744
      MvPolynomial.C ((qClearedComp56 lnJ rowJ ⟨coord / 4, by omega⟩).limb ⟨coord % 4, by omega⟩)

/-! ## 5. Exact Degree Bounds `(99526 → 93982 after Δ²⁴, 174600)` -/

/-- Embedding of the 24 × 22 query rows into `Fin 1824`. -/
def g4dRowEmb (t : Fin 24) (q : Fin 22) : Fin 1824 :=
  if t.val < 9 then ⟨46 * t.val + 24 + q.val, by omega⟩
  else ⟨414 + 22 * (t.val - 9) + q.val, by omega⟩

theorem g4dRowEmb_inj : Function.Injective (fun p : Fin 24 × Fin 22 => g4dRowEmb p.1 p.2) := by
  rintro ⟨t₁, q₁⟩ ⟨t₂, q₂⟩ h
  have hv : (g4dRowEmb t₁ q₁).val = (g4dRowEmb t₂ q₂).val := congrArg Fin.val h
  unfold g4dRowEmb at hv
  have hq1 := q₁.isLt; have hq2 := q₂.isLt
  have ht1 := t₁.isLt; have ht2 := t₂.isLt
  by_cases h1 : t₁.val < 9 <;> by_cases h2 : t₂.val < 9 <;> simp only [h1, h2, ↓reduceIte] at hv
  · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- Express `linePolyMv k u` as `Polynomial.aeval u` of `linePolyUniZ k` mapped into `R[T]`. -/
theorem linePolyMv_eq_aeval {σ : Type*} {R : Type*} [CommRing R] (k : ℕ) (u : MvPolynomial σ R) :
    linePolyMv k u =
      Polynomial.aeval u (Polynomial.map (Int.castRingHom R) (linePolyUniZ k)) := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    conv_lhs => rw [linePolyMv]
    conv_rhs => rw [linePolyUniZ]
    by_cases hk : k = 0
    · rw [dite_eq_left hk, dite_eq_left hk]; simp
    · rw [dite_eq_right hk, dite_eq_right hk]
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      rw [Polynomial.map_mul, map_mul, Polynomial.map_comp, Polynomial.aeval_comp]
      have h2 : Polynomial.aeval u (Polynomial.map (Int.castRingHom R)
          (Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 - 1)) = 2 * u * u - 1 := by
        simp [sq, mul_assoc, map_ofNat]
      rw [h2, ih (k / 2) hlt (2 * u * u - 1)]
      congr 1
      split_ifs <;> simp

theorem g4dSchurPoly_van_dvd :
    (vandermondePoly 22 (MvPolynomial (Fin 56) M31)) ^ 24 ∣ g4dSchurPoly.det := by
  refine van_pow_dvd_det g4dSchurPoly g4dRowEmb g4dRowEmb_inj fun t j => ?_
  set lnJ := g4dColLane j
  set rowJ := g4dColRow j
  set dJ := invTauNat rowJ.val
  set iaJ := decide (¬ R0P.CopyActiveRow rowJ)
  by_cases ht9 : t.val < 9
  · by_cases hln : t.val = lnJ.val
    · by_cases hs0 : dJ % 4 = 0
      · refine ⟨if iaJ then Polynomial.map (Int.castRingHom _) (linePolyUniZ (dJ / 4)) - 1
            else Polynomial.map (Int.castRingHom _) (linePolyUniZ (dJ / 4)), fun q => ?_⟩
        have hq := q.isLt
        have hlt414 : (g4dRowEmb t q).val < 414 := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
        have hdiv : (g4dRowEmb t q).val / 46 = t.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
        have hmod : (g4dRowEmb t q).val % 46 = 24 + q.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
        have hge24 : ¬ ((g4dRowEmb t q).val % 46 < 24) := by omega
        have hqfin : (⟨(g4dRowEmb t q).val % 46 - 24, by omega⟩ : Fin 22) = q := Fin.ext (by dsimp; omega)
        simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_left hlt414, hdiv, dite_eq_right hge24, hqfin]
        rw [ite_eq_left hln, ite_eq_left hs0]
        by_cases hia : iaJ = true
        · rw [ite_eq_left hia, ite_eq_left hia, map_sub, map_one, linePolyMv_eq_aeval]
        · rw [ite_eq_right hia, ite_eq_right hia, linePolyMv_eq_aeval]
      · refine ⟨if iaJ then -1 else 0, fun q => ?_⟩
        have hq := q.isLt
        have hlt414 : (g4dRowEmb t q).val < 414 := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
        have hdiv : (g4dRowEmb t q).val / 46 = t.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
        have hmod : (g4dRowEmb t q).val % 46 = 24 + q.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
        have hge24 : ¬ ((g4dRowEmb t q).val % 46 < 24) := by omega
        simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_left hlt414, hdiv, dite_eq_right hge24]
        rw [ite_eq_left hln, ite_eq_right hs0]
        by_cases hia : iaJ = true
        · rw [ite_eq_left hia, ite_eq_left hia, map_neg, map_one]
        · rw [ite_eq_right hia, ite_eq_right hia, map_zero]
    · refine ⟨0, fun q => ?_⟩
      have hq := q.isLt
      have hlt414 : (g4dRowEmb t q).val < 414 := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
      have hdiv : (g4dRowEmb t q).val / 46 = t.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
      simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_left hlt414, hdiv, map_zero]
      rw [ite_eq_right hln]
  · set b := g4dS123Blocks.getD (t.val - 9) (0, 1)
    by_cases hcond : b.1 = lnJ.val ∧ b.2 = dJ % 4
    · refine ⟨Polynomial.map (Int.castRingHom _) (linePolyUniZ (dJ / 4)), fun q => ?_⟩
      have hq := q.isLt; have ht := t.isLt
      have hge414 : ¬ ((g4dRowEmb t q).val < 414) := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      have hlt744 : (g4dRowEmb t q).val < 744 := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      have hdiv : ((g4dRowEmb t q).val - 414) / 22 = t.val - 9 := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      have hmod : ((g4dRowEmb t q).val - 414) % 22 = q.val := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      have hqfin : (⟨((g4dRowEmb t q).val - 414) % 22, by omega⟩ : Fin 22) = q := Fin.ext hmod
      simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_right hge414, dite_eq_left hlt744, hdiv, hqfin]
      rw [ite_eq_left hcond, linePolyMv_eq_aeval]
    · refine ⟨0, fun q => ?_⟩
      have hq := q.isLt; have ht := t.isLt
      have hge414 : ¬ ((g4dRowEmb t q).val < 414) := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      have hlt744 : (g4dRowEmb t q).val < 744 := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      have hdiv : ((g4dRowEmb t q).val - 414) / 22 = t.val - 9 := by unfold g4dRowEmb; rw [ite_eq_right ht9]; dsimp; omega
      simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_right hge414, dite_eq_left hlt744, hdiv, map_zero]
      rw [ite_eq_right hcond]

/-- Structural-fuel balanced sum over `[lo, lo + len)` so `by decide` stays well below `maxRecDepth = 512`. -/
private def sumNatAux : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | _ + 1, f, lo, 1 => f lo
  | fuel + 1, f, lo, n + 2 =>
    let half := (n + 2) / 2
    sumNatAux fuel f lo half + sumNatAux fuel f (lo + half) (n + 2 - half)

private theorem sumNatAux_eq : ∀ (fuel : ℕ) (f : ℕ → ℕ) (lo len : ℕ),
    len ≤ 2 ^ fuel → sumNatAux (fuel + 1) f lo len = ∑ j : Fin len, f (lo + j.val)
  | _, _, _, 0, _ => by simp [sumNatAux]
  | _, f, lo, 1, _ => by simp [sumNatAux]
  | 0, _, _, n + 2, hlen => by simp at hlen
  | fuel + 1, f, lo, n + 2, hlen => by
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : (n + 2) / 2 ≤ 2 ^ fuel := by omega
    have h2 : n + 2 - (n + 2) / 2 ≤ 2 ^ fuel := by omega
    simp only [sumNatAux]
    rw [sumNatAux_eq fuel f lo ((n + 2) / 2) h1,
        sumNatAux_eq fuel f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) h2]
    have hadd : (n + 2) / 2 + (n + 2 - (n + 2) / 2) = n + 2 := by omega
    conv_rhs => rw [← hadd, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Fin.val_natAdd]; congr 1; omega

private def g4dColLnRowNat (j : ℕ) : ℕ × ℕ :=
  if j < 414 then
    (j / 46, (g4dOwnTree.getD 0 (g4bS0Idx.getD (j % 46) 0 % 112)) % 1024)
  else if j < 744 then
    let b := g4dS123Blocks.getD ((j - 414) / 22) (0, 1)
    let lst := if b.2 == 1 then g4bS1Idx else if b.2 == 2 then g4bS2Idx else g4bS3Idx
    (b.1 % 10, (g4dOwnTree.getD 0 (lst.getD ((j - 414) % 22) 0 % 112)) % 1024)
  else
    let p := g4dSemTree.getD 0 (j - 744)
    (p / 1024 % 10, p % 1024)

private def g4dColBlockDegNat (t j : ℕ) : ℕ :=
  let (lnJ, rowJ) := g4dColLnRowNat j
  let dJ := invTauNat rowJ
  let b := g4dQueryBlocks.getD t (0, 0)
  if b.1 == lnJ && b.2 == dJ % 4 then dJ / 4 else 0

private def g4dBlockIdxOf (ln s : ℕ) : ℕ :=
  if s == 0 then if ln < 9 then ln else 24
  else match ln, s with
  | 0, 1 => 9  | 0, 2 => 10 | 0, 3 => 11
  | 1, 1 => 12 | 1, 2 => 13 | 1, 3 => 14
  | 2, 1 => 15 | 2, 2 => 16 | 2, 3 => 17
  | 3, 1 => 18 | 3, 2 => 19 | 3, 3 => 20
  | 4, 1 => 21 | 5, 1 => 22 | 6, 1 => 23
  | _, _ => 24

private theorem g4dBlockIdxOf_spec :
    allRange (fun ln => allRange (fun s => allRange (fun t =>
      let b := g4dQueryBlocks.getD t (0, 0)
      (b.1 == ln && b.2 == s) == (g4dBlockIdxOf ln s == t)) 0 24) 0 4) 0 10 = true := by
  decide

private def g4dColExcessNat (j : ℕ) : ℕ :=
  let (lnJ, rowJ) := g4dColLnRowNat j
  let dJ := invTauNat rowJ
  let idx := g4dBlockIdxOf lnJ (dJ % 4)
  if idx < 24 then dJ / 4 - g4dThresh24.getD idx 0 else 0

private theorem g4d_thresh_sum_check :
    sumNatAux 6 (fun t => 22 * g4dThresh24.getD t 0) 0 24 = 72534 := by decide

private theorem g4d_excess_sum_check :
    sumNatAux 12 g4dColExcessNat 0 1824 = 26992 := by decide

theorem g4dSchurPoly_totalDegree : g4dSchurPoly.det.totalDegree ≤ 99526 := by
  let pool : Fin 24 → Finset (Fin 1824) := fun _ => Finset.univ
  let blockDeg : Fin 24 → Fin 1824 → ℕ := fun t j => g4dColBlockDegNat t.val j.val
  let thresh : Fin 24 → ℕ := fun t => g4dThresh24.getD t.val 0
  have hcol_sum : ∀ j : Fin 1824,
      (∑ t : Fin 24, (g4dColBlockDegNat t.val j.val - g4dThresh24.getD t.val 0)) =
        g4dColExcessNat j.val := by
    intro j
    have hln10 : (g4dColLnRowNat j.val).1 < 10 := by
      unfold g4dColLnRowNat
      split_ifs
      · omega
      · exact Nat.mod_lt _ (by decide)
      · exact Nat.mod_lt _ (by decide)
    set lnJ := (g4dColLnRowNat j.val).1
    set rowJ := (g4dColLnRowNat j.val).2
    set dJ := invTauNat rowJ
    have hspec : ∀ t : Fin 24,
        ((g4dQueryBlocks.getD t.val (0, 0)).1 == lnJ && (g4dQueryBlocks.getD t.val (0, 0)).2 == dJ % 4) =
          (g4dBlockIdxOf lnJ (dJ % 4) == t.val) := by
      intro t
      have h1 := allRange_spec g4dBlockIdxOf_spec lnJ (Nat.zero_le _) hln10
      have h2 := allRange_spec h1 (dJ % 4) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
      have h3 := allRange_spec h2 t.val (Nat.zero_le _) t.isLt
      exact beq_iff_eq.mp h3
    change (∑ t : Fin 24,
        ((if (g4dQueryBlocks.getD t.val (0, 0)).1 == lnJ && (g4dQueryBlocks.getD t.val (0, 0)).2 == dJ % 4 then
            dJ / 4 else 0) - g4dThresh24.getD t.val 0)) =
      if g4dBlockIdxOf lnJ (dJ % 4) < 24 then dJ / 4 - g4dThresh24.getD (g4dBlockIdxOf lnJ (dJ % 4)) 0 else 0
    by_cases hidx : g4dBlockIdxOf lnJ (dJ % 4) < 24
    · rw [ite_eq_left hidx, Finset.sum_eq_single (⟨g4dBlockIdxOf lnJ (dJ % 4), hidx⟩ : Fin 24)]
      · rw [hspec]; simp
      · intro t _ hne
        have hne' : g4dBlockIdxOf lnJ (dJ % 4) ≠ t.val := fun h => hne (Fin.ext h.symm)
        rw [hspec, beq_false_of_ne hne']; simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hidx]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne' : g4dBlockIdxOf lnJ (dJ % 4) ≠ t.val := by have := t.isLt; omega
      rw [hspec, beq_false_of_ne hne']; simp
  have hsum : (∑ t : Fin 24, (22 * thresh t + ∑ j ∈ pool t, (blockDeg t j - thresh t))) = 99526 := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : (∑ t : Fin 24, 22 * thresh t) = 72534 := by
      rw [← g4d_thresh_sum_check, sumNatAux_eq 5 _ 0 24 (by decide)]
      refine Finset.sum_congr rfl fun t _ => by simp [thresh]
    have h2 : (∑ j : Fin 1824, ∑ t : Fin 24, (blockDeg t j - thresh t)) = 26992 := by
      rw [← g4d_excess_sum_check, sumNatAux_eq 11 _ 0 1824 (by decide)]
      refine Finset.sum_congr rfl fun j _ => by simp only [Nat.zero_add]; exact hcol_sum j
    rw [h1, h2]
  refine (det_totalDegree_rowBlocks_le g4dSchurPoly g4dRowEmb g4dRowEmb_inj pool blockDeg thresh
    ?_ (fun _ _ _ h => absurd (Finset.mem_univ _) h) ?_).trans_eq hsum
  · intro i j hnot
    simp only [g4dSchurPoly, Matrix.of_apply]
    by_cases h1 : i.val < 414
    · rw [dite_eq_left h1]
      by_cases h24 : i.val % 46 < 24
      · by_cases hln : i.val / 46 = (g4dColLane j).val
        · rw [ite_eq_left hln, dite_eq_left h24]; exact MvPolynomial.totalDegree_C _
        · rw [ite_eq_right hln]; exact MvPolynomial.totalDegree_zero
      · exfalso
        apply hnot
        refine ⟨⟨i.val / 46, by omega⟩, ⟨i.val % 46 - 24, by omega⟩, ?_⟩
        apply Fin.ext; unfold g4dRowEmb
        rw [ite_eq_left (by dsimp; omega)]; dsimp; omega
    · rw [dite_eq_right h1]
      by_cases h2 : i.val < 744
      · exfalso
        apply hnot
        refine ⟨⟨9 + (i.val - 414) / 22, by omega⟩, ⟨(i.val - 414) % 22, by omega⟩, ?_⟩
        apply Fin.ext; unfold g4dRowEmb
        rw [ite_eq_right (by dsimp; omega)]; dsimp; omega
      · rw [dite_eq_right h2]; exact MvPolynomial.totalDegree_C _
  · intro t q j
    have hq := q.isLt; have ht := t.isLt
    have hdeg_match : g4dColBlockDegNat t.val j.val =
        let b := g4dQueryBlocks.getD t.val (0, 0)
        if b.1 = (g4dColLane j).val ∧ b.2 = invTauNat (g4dColRow j).val % 4 then
          invTauNat (g4dColRow j).val / 4
        else 0 := by
      unfold g4dColBlockDegNat g4dColLnRowNat g4dColLane g4dColRow semanticCell ownRows
      by_cases hj1 : j.val < 414
      · simp only [hj1, ↓reduceIte, ↓reduceDIte, g4dOwnTree_eq _ (Nat.mod_lt _ (by decide)),
          Bool.and_eq_true, beq_iff_eq]
      · by_cases hj2 : j.val < 744
        · simp only [hj1, hj2, ↓reduceIte, ↓reduceDIte, g4dOwnTree_eq _ (Nat.mod_lt _ (by decide)),
            Bool.and_eq_true, beq_iff_eq]
        · have hj1080 : j.val - 744 < 1080 := by have := j.isLt; omega
          simp only [hj1, hj2, ↓reduceIte, ↓reduceDIte, g4dSemTree_eq _ hj1080,
            Bool.and_eq_true, beq_iff_eq]
    rw [show blockDeg t j = g4dColBlockDegNat t.val j.val from rfl, hdeg_match]
    by_cases ht9 : t.val < 9
    · have hb : g4dQueryBlocks.getD t.val (0, 0) = (t.val, 0) := by
        interval_cases htv : t.val <;> rfl
      rw [hb]; dsimp only
      have hlt414 : (g4dRowEmb t q).val < 414 := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
      have hdiv : (g4dRowEmb t q).val / 46 = t.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
      have hmod : (g4dRowEmb t q).val % 46 = 24 + q.val := by unfold g4dRowEmb; rw [ite_eq_left ht9]; dsimp; omega
      have hge24 : ¬ ((g4dRowEmb t q).val % 46 < 24) := by omega
      simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_left hlt414, hdiv, dite_eq_right hge24]
      by_cases hln : t.val = (g4dColLane j).val
      · rw [ite_eq_left hln]
        by_cases hs0 : invTauNat (g4dColRow j).val % 4 = 0
        · rw [ite_eq_left hs0]; conv_rhs => rw [ite_eq_left ⟨hln, hs0.symm⟩]
          have hlp : (linePolyMv (invTauNat (g4dColRow j).val / 4)
              (MvPolynomial.X (⟨(g4dRowEmb t q).val % 46 - 24, by omega⟩ : Fin 22) :
                MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31))).totalDegree ≤
              invTauNat (g4dColRow j).val / 4 :=
            (linePolyMv_totalDegree _ _).trans (by simp)
          split_ifs
          · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hlp ?_)
            rw [MvPolynomial.totalDegree_one]; omega
          · exact hlp
        · rw [ite_eq_right hs0]; conv_rhs => rw [ite_eq_right (fun h => hs0 h.2.symm)]
          split_ifs
          · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_one]
          · rw [MvPolynomial.totalDegree_zero]
      · rw [ite_eq_right hln]; conv_rhs => rw [ite_eq_right (fun h => hln h.1)]
        rw [MvPolynomial.totalDegree_zero]
    · have hb : g4dQueryBlocks.getD t.val (0, 0) = g4dS123Blocks.getD (t.val - 9) (0, 1) := by
        have h9 : t.val = 9 + (t.val - 9) := by omega
        unfold g4dQueryBlocks
        have hlen : ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)] : List (ℕ × ℕ)).length = 9 := rfl
        have hget : ∀ (xs ys : List (ℕ × ℕ)) (i : ℕ) (d : ℕ × ℕ), xs.length ≤ i →
            (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
          intro xs ys i d hi
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]
        exact hget _ _ t.val (0, 0) (by omega) |>.trans (by
          have hlt15 : t.val - 9 < g4dS123Blocks.length := by show t.val - 9 < 15; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt15])
      rw [hb]
      have hge414 : ¬ ((g4dRowEmb t q).val < 414) := by unfold g4dRowEmb; rw [if_neg ht9]; dsimp; omega
      have hlt744 : (g4dRowEmb t q).val < 744 := by unfold g4dRowEmb; rw [if_neg ht9]; dsimp; omega
      have hdiv : ((g4dRowEmb t q).val - 414) / 22 = t.val - 9 := by unfold g4dRowEmb; rw [if_neg ht9]; dsimp; omega
      simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_right hge414, dite_eq_left hlt744, hdiv]
      split_ifs
      · exact (linePolyMv_totalDegree _ _).trans (by simp)
      · rw [MvPolynomial.totalDegree_zero]

private def g4dRowYDeg (i : Fin 1824) : ℕ :=
  if i.val < 414 then
    let r := i.val % 46
    if r < 4 then 10
    else if r < 8 then 55
    else if r < 12 then 10
    else if r < 16 then 27
    else if r < 24 then 1024
    else 0
  else if i.val < 744 then 0
  else 90

private theorem g4dRowYDeg_sum_check :
    sumNatAux 12 (fun i =>
      if i < 414 then
        let r := i % 46
        if r < 4 then 10 else if r < 8 then 55 else if r < 12 then 10
        else if r < 16 then 27 else if r < 24 then 1024 else 0
      else if i < 744 then 0 else 90) 0 1824 = 174600 := by decide

theorem g4dSchurPoly_coeffDeg : coeffDeg g4dSchurPoly.det ≤ 174600 := by
  have hsum : ∑ i : Fin 1824, g4dRowYDeg i = 174600 := by
    rw [← g4dRowYDeg_sum_check, sumNatAux_eq 11 _ 0 1824 (by decide)]
    refine Finset.sum_congr rfl fun i _ => by simp only [Nat.zero_add]; rfl
  refine (det_coeffDeg_le_rows g4dSchurPoly g4dRowYDeg fun i j => ?_).trans_eq hsum
  simp only [g4dSchurPoly, Matrix.of_apply]
  by_cases h1 : i.val < 414
  · rw [dite_eq_left h1]
    by_cases hln : i.val / 46 = (g4dColLane j).val
    · rw [ite_eq_left hln]
      by_cases h24 : i.val % 46 < 24
      · rw [dite_eq_left h24]
        refine (coeffDeg_C _).trans ((totalDegree_qLimb_le _ _).trans ?_)
        unfold g4dWeightQ56
        have h4 : i.val % 46 / 4 = 0 ∨ i.val % 46 / 4 = 1 ∨ i.val % 46 / 4 = 2 ∨
            i.val % 46 / 4 = 3 ∨ i.val % 46 / 4 = 4 ∨ i.val % 46 / 4 = 5 := by omega
        rcases h4 with hk | hk | hk | hk | hk | hk
        · have hrd : g4dRowYDeg i = 10 := by unfold g4dRowYDeg; rw [ite_eq_left h1]; simp [show i.val % 46 < 4 by omega]
          rw [hrd]; simp only [hk]
          refine (qdeg_lift48To56 _).trans ?_
          have hd : ∀ r, qdeg (qEqPoly r qAlpha) ≤ 10 := fun r =>
            (qdeg_qEqPoly r qAlpha (fun _ => 1) fun c => qdeg_qVar _).trans (by simp)
          split_ifs
          · exact (qdeg_sub_le _ _).trans (max_le (hd _) (hd _))
          · exact hd _
        · have hrd : g4dRowYDeg i = 55 := by
            unfold g4dRowYDeg; rw [ite_eq_left h1]; simp [show ¬ i.val % 46 < 4 by omega, show i.val % 46 < 8 by omega]
          rw [hrd]; simp only [hk]
          refine (qdeg_lift48To56 _).trans ?_
          have hd : ∀ r, qdeg (qEqPoly r qSuccPoint) ≤ 55 := fun r =>
            (qdeg_qEqPoly r qSuccPoint (fun c => 10 - c.val) qdeg_qSuccPoint).trans (by decide)
          split_ifs
          · exact (qdeg_sub_le _ _).trans (max_le (hd _) (hd _))
          · exact hd _
        · have hrd : g4dRowYDeg i = 10 := by
            unfold g4dRowYDeg; rw [ite_eq_left h1]
            simp [show ¬ i.val % 46 < 4 by omega, show ¬ i.val % 46 < 8 by omega, show i.val % 46 < 12 by omega]
          rw [hrd]; simp only [hk]
          refine (qdeg_lift48To56 _).trans ?_
          have hd : ∀ r, qdeg (qEqPoly r qXor12Point) ≤ 10 := fun r =>
            (qdeg_qEqPoly r qXor12Point (fun _ => 1) qdeg_qXor12Point).trans (by simp)
          split_ifs
          · exact (qdeg_sub_le _ _).trans (max_le (hd _) (hd _))
          · exact hd _
        · have hrd : g4dRowYDeg i = 27 := by
            unfold g4dRowYDeg; rw [ite_eq_left h1]
            simp [show ¬ i.val % 46 < 4 by omega, show ¬ i.val % 46 < 8 by omega,
              show ¬ i.val % 46 < 12 by omega, show i.val % 46 < 16 by omega]
          rw [hrd]; simp only [hk]
          refine (qdeg_lift48To56 _).trans ?_
          split_ifs
          · exact (qdeg_sub_le _ _).trans (max_le (qdeg_qExtraPoly _) (qdeg_qExtraPoly _))
          · exact qdeg_qExtraPoly _
        · have hrd : g4dRowYDeg i = 1024 := by
            unfold g4dRowYDeg; rw [if_pos h1]
            simp [show ¬ i.val % 46 < 4 by omega, show ¬ i.val % 46 < 8 by omega,
              show ¬ i.val % 46 < 12 by omega, show ¬ i.val % 46 < 16 by omega, show i.val % 46 < 24 by omega]
          rw [hrd]; simp only [hk]
          exact (qdeg_lift48To56 _).trans (qdeg_circleWeightCleared _ _ _ qT0 (qdeg_qVar _))
        · have hrd : g4dRowYDeg i = 1024 := by
            unfold g4dRowYDeg; rw [if_pos h1]
            simp [show ¬ i.val % 46 < 4 by omega, show ¬ i.val % 46 < 8 by omega,
              show ¬ i.val % 46 < 12 by omega, show ¬ i.val % 46 < 16 by omega, show i.val % 46 < 24 by omega]
          rw [hrd]; simp only [hk]
          exact (qdeg_lift48To56 _).trans (qdeg_circleWeightCleared _ _ _ qT1 (qdeg_qVar _))
      · rw [dite_eq_right h24]
        have hrd : g4dRowYDeg i = 0 := by
          unfold g4dRowYDeg; rw [if_pos h1]
          simp [show ¬ i.val % 46 < 4 by omega, show ¬ i.val % 46 < 8 by omega,
            show ¬ i.val % 46 < 12 by omega, show ¬ i.val % 46 < 16 by omega, show ¬ i.val % 46 < 24 by omega]
        rw [hrd]
        have hlp : coeffDeg (linePolyMv (invTauNat (g4dColRow j).val / 4)
            (MvPolynomial.X (⟨i.val % 46 - 24, by omega⟩ : Fin 22) :
              MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31))) = 0 :=
          linePolyMv_coeffDeg_zero _ _ (coeffDeg_X _)
        have h1c : coeffDeg (1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) ≤ 0 := by
          rw [show (1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) = MvPolynomial.C 1 from rfl]
          exact (coeffDeg_C _).trans (by simp)
        split_ifs
        · exact (coeffDeg_sub _ _).trans (max_le (le_of_eq hlp) h1c)
        · exact le_of_eq hlp
        · rw [show (-1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) = MvPolynomial.C (-1) from by simp]
          exact (coeffDeg_C _).trans (by simp)
        · simp [coeffDeg]
    · rw [if_neg hln]; simp [coeffDeg]
  · rw [dite_eq_right h1]
    by_cases h2 : i.val < 744
    · rw [dite_eq_left h2]
      have hrd : g4dRowYDeg i = 0 := by unfold g4dRowYDeg; rw [if_neg h1, if_pos h2]
      rw [hrd]
      split_ifs
      · exact le_of_eq (linePolyMv_coeffDeg_zero _ _ (coeffDeg_X _))
      · simp [coeffDeg]
    · rw [dite_eq_right h2]
      have hrd : g4dRowYDeg i = 90 := by unfold g4dRowYDeg; rw [if_neg h1, if_neg h2]
      rw [hrd]
      exact (coeffDeg_C _).trans ((totalDegree_qLimb_le _ _).trans (qdeg_qClearedComp56 _ _ _))

/-! ## 6. Evaluation Bridge (`g4dSchurPoly_eval_det`) and `g4d_real_failFrac_of_det_ne_zero` -/

private theorem g4dS123Blocks_snd_lt (u : ℕ) (hu : u < 15) :
    (g4dS123Blocks.getD u (0, 1)).2 - 1 < 3 := by
  interval_cases u <;> decide

/-- Exact `1824 × 1824` un-cleared Schur-complement matrix at `x : AttemptChallenge`,
using `leftPhi112` on each of the 9 lane blocks `O_0..O_8` and `semanticResidual` coordinates `0..1079`. -/
noncomputable def g4dSchurMatRaw (fallback : QM31 × QM31) (x : AttemptChallenge) :
    Matrix (Fin 1824) (Fin 1824) M31 :=
  let c := issuedOf fallback x
  let cx : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).re
  let cy : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).im
  Matrix.of fun i j =>
    let lnJ := g4dColLane j
    let rowJ := g4dColRow j
    let v := (leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)
    if h1 : i.val < 414 then
      let lnI := i.val / 46
      let rI := i.val % 46
      if lnI = lnJ.val then v (eR112 (Sum.inl ⟨rI, by omega⟩)) else 0
    else if h2 : i.val < 744 then
      let u := (i.val - 414) / 22
      let q : Fin 22 := ⟨(i.val - 414) % 22, by omega⟩
      let b := g4dS123Blocks.getD u (0, 1)
      if b.1 = lnJ.val then v (eR112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt u (by omega)⟩, q))) else 0
    else
      compensated c lnJ rowJ ⟨i.val - 744, by omega⟩

/-- Block-diagonal row-clearing matrix on `Fin 1824` (`mulMat4 (1+t0^2)^512`, `mulMat4 (1+t1^2)^512`,
and `mulMat4 gammaDet` on the bottom 270 4-limb blocks). -/
noncomputable def g4dClearLeft (D0 D1 Dg : QM31) : Matrix (Fin 1824) (Fin 1824) M31 :=
  Matrix.of fun i k =>
    if i.val < 414 then
      if i.val / 46 = k.val / 46 ∧ k.val < 414 then
        QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
          ⟨i.val % 46, by omega⟩ ⟨k.val % 46, by omega⟩
      else 0
    else if i.val < 744 then
      if i = k then 1 else 0
    else
      if 744 ≤ k.val ∧ (i.val - 744) / 4 = (k.val - 744) / 4 then
        QRing.mulMat4 (qm31Equiv.symm Dg)
          ⟨(i.val - 744) % 4, by omega⟩ ⟨(k.val - 744) % 4, by omega⟩
      else 0

theorem g4dClearLeft_det_ne_zero (D0 D1 Dg : QM31) (h0 : D0 ≠ 0) (h1 : D1 ≠ 0) (hg : Dg ≠ 0) :
    (g4dClearLeft D0 D1 Dg).det ≠ 0 := by
  have hmul : g4dClearLeft D0 D1 Dg * g4dClearLeft D0⁻¹ D1⁻¹ Dg⁻¹ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi1 : i.val < 414
    · have hsub : ∑ k : Fin 1824, g4dClearLeft D0 D1 Dg i k * g4dClearLeft D0⁻¹ D1⁻¹ Dg⁻¹ k j =
          ∑ r : Fin 46,
            QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) ⟨i.val % 46, by omega⟩ r *
            (if i.val / 46 = j.val / 46 ∧ j.val < 414 then
              QRing.blockDiagClear46 (qm31Equiv.symm D0⁻¹) (qm31Equiv.symm D1⁻¹) r ⟨j.val % 46, by omega⟩
             else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun r : Fin 46 => (⟨46 * (i.val / 46) + r.val, by omega⟩ : Fin 1824)))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr := r.isLt
          have hlt : 46 * (i.val / 46) + r.val < 414 := by omega
          have hdiv : (46 * (i.val / 46) + r.val) / 46 = i.val / 46 := by omega
          have hmod : (46 * (i.val / 46) + r.val) % 46 = r.val := by omega
          have hrfin : (⟨(46 * (i.val / 46) + r.val) % 46, by omega⟩ : Fin 46) = r := Fin.ext hmod
          simp only [g4dClearLeft, Matrix.of_apply, hi1, hlt, hdiv, hrfin, eq_self, and_self, ↓reduceIte]
        · intro k _ hk
          simp only [g4dClearLeft, Matrix.of_apply, ite_eq_left hi1]
          have hnot : ¬ (i.val / 46 = k.val / 46 ∧ k.val < 414) := by
            rintro ⟨hd, hlt⟩
            apply hk
            refine Finset.mem_image.mpr ⟨⟨k.val % 46, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          simp [hnot]
      rw [hsub]
      by_cases hj : i.val / 46 = j.val / 46 ∧ j.val < 414
      · simp only [hj, and_self, ↓reduceIte]
        have hprod : QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) *
            QRing.blockDiagClear46 (qm31Equiv.symm D0⁻¹) (qm31Equiv.symm D1⁻¹) = 1 := by
          rw [QRing.blockDiagClear46_mul_self, ← map_mul, ← map_mul,
            mul_inv_cancel₀ h0, mul_inv_cancel₀ h1, map_one, QRing.blockDiagClear46_one]
        have hent := congrFun (congrFun hprod ⟨i.val % 46, by omega⟩) ⟨j.val % 46, by omega⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at hent
        rw [hent]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val % 46, by omega⟩ : Fin 46) ≠ ⟨j.val % 46, by omega⟩ := by
            intro heq; apply hij; apply Fin.ext; have := congrArg Fin.val heq; dsimp at this; omega
          simp [hij, hne]
      · simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        have hne : i ≠ j := fun h => hj (by subst h; exact ⟨rfl, hi1⟩)
        simp [hne]
    · by_cases hi2 : i.val < 744
      · rw [Finset.sum_eq_single i]
        · simp [g4dClearLeft, hi1, hi2]
        · intro k _ hki
          simp [g4dClearLeft, hi1, hi2, Ne.symm hki]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · have hsub : ∑ k : Fin 1824, g4dClearLeft D0 D1 Dg i k * g4dClearLeft D0⁻¹ D1⁻¹ Dg⁻¹ k j =
            ∑ r : Fin 4,
              QRing.mulMat4 (qm31Equiv.symm Dg) ⟨(i.val - 744) % 4, by omega⟩ r *
              (if 744 ≤ j.val ∧ (i.val - 744) / 4 = (j.val - 744) / 4 then
                QRing.mulMat4 (qm31Equiv.symm Dg⁻¹) r ⟨(j.val - 744) % 4, by omega⟩
               else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun r : Fin 4 => (⟨744 + 4 * ((i.val - 744) / 4) + r.val, by omega⟩ : Fin 1824)))]
          · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr := r.isLt
            have hge1 : ¬ (744 + 4 * ((i.val - 744) / 4) + r.val < 414) := by omega
            have hge2 : ¬ (744 + 4 * ((i.val - 744) / 4) + r.val < 744) := by omega
            have hdiv : (744 + 4 * ((i.val - 744) / 4) + r.val - 744) / 4 = (i.val - 744) / 4 := by omega
            have hmod : (744 + 4 * ((i.val - 744) / 4) + r.val - 744) % 4 = r.val := by omega
            have hrfin : (⟨(744 + 4 * ((i.val - 744) / 4) + r.val - 744) % 4, by omega⟩ : Fin 4) = r := Fin.ext hmod
            simp only [g4dClearLeft, Matrix.of_apply, if_neg hi1, if_neg hi2, if_neg hge1, if_neg hge2,
              show 744 ≤ 744 + 4 * ((i.val - 744) / 4) + r.val by omega, hdiv, hrfin, and_self, ↓reduceIte]
          · intro k _ hk
            simp only [g4dClearLeft, Matrix.of_apply, if_neg hi1, if_neg hi2]
            have hnot : ¬ (744 ≤ k.val ∧ (i.val - 744) / 4 = (k.val - 744) / 4) := by
              rintro ⟨hge, hd⟩
              apply hk
              refine Finset.mem_image.mpr ⟨⟨(k.val - 744) % 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            simp [hnot]
        rw [hsub]
        by_cases hj : 744 ≤ j.val ∧ (i.val - 744) / 4 = (j.val - 744) / 4
        · simp only [hj, and_self, ↓reduceIte]
          have hprod : QRing.mulMat4 (qm31Equiv.symm Dg) * QRing.mulMat4 (qm31Equiv.symm Dg⁻¹) = 1 := by
            rw [← QRing.mulMat4_mul, ← map_mul, mul_inv_cancel₀ hg, map_one, QRing.mulMat4_one]
          have hent := congrFun (congrFun hprod ⟨(i.val - 744) % 4, by omega⟩) ⟨(j.val - 744) % 4, by omega⟩
          rw [Matrix.mul_apply, Matrix.one_apply] at hent
          rw [hent]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨(i.val - 744) % 4, by omega⟩ : Fin 4) ≠ ⟨(j.val - 744) % 4, by omega⟩ := by
              intro heq; apply hij; apply Fin.ext; have := congrArg Fin.val heq; dsimp at this; omega
            simp [hij, hne]
        · simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          have hne : i ≠ j := fun h => hj (by subst h; exact ⟨by omega, rfl⟩)
          simp [hne]
  intro h0det
  have h1det := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, h0det, zero_mul] at h1det
  exact zero_ne_one h1det

private theorem semCell_block_active_tree_check :
    allRange (fun j =>
      let p := g4dSemTree.getD 0 j
      let ln := p / 1024 % 10
      let s0 := invTauNat (p % 1024) % 4
      ln < 9 && (s0 == 0 || g4dS123Blocks.contains (ln, s0))) 0 1080 = true := by decide

private theorem semCell_block_active_check :
    (List.range 1080).all (fun j =>
      let p := Tables.semantic.getD j 0
      let ln := p / 1024 % 10
      let s0 := invTauNat (p % 1024) % 4
      ln < 9 && (s0 == 0 || g4dS123Blocks.contains (ln, s0))) = true := by
  rw [List.all_eq_true]
  intro j hj
  have hjlt : j < 1080 := List.mem_range.mp hj
  have h := allRange_spec semCell_block_active_tree_check j (Nat.zero_le _) hjlt
  rwa [g4dSemTree_eq j hjlt] at h

private theorem ownBlock_channel_check :
    (List.range 46).all (fun p => invTauNat ((Tables.own.getD (g4bS0Idx.getD p 0 % 112) 0) % 1024) % 4 == 0) &&
    (List.range 22).all (fun p => invTauNat ((Tables.own.getD (g4bS1Idx.getD p 0 % 112) 0) % 1024) % 4 == 1) &&
    (List.range 22).all (fun p => invTauNat ((Tables.own.getD (g4bS2Idx.getD p 0 % 112) 0) % 1024) % 4 == 2) &&
    (List.range 22).all (fun p => invTauNat ((Tables.own.getD (g4bS3Idx.getD p 0 % 112) 0) % 1024) % 4 == 3) = true := by
  decide

private theorem evalTwoHom56_apply (u : Fin 22 → M31) (y : Fin 56 → M31)
    (p : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)) :
    ((MvPolynomial.eval u).comp (MvPolynomial.map (MvPolynomial.eval y))) p = evalTwo u y p := rfl

private theorem evalTwo_linePolyMv (u : Fin 22 → M31) (y : Fin 56 → M31) (k : ℕ) (q : Fin 22) :
    evalTwo u y (linePolyMv k (MvPolynomial.X q)) = PTOP.ProtocolRecords.lineBasis k (u q) := by
  let φ : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31) →+* M31 :=
    (MvPolynomial.eval u).comp (MvPolynomial.map (MvPolynomial.eval y))
  have hgen : ∀ (m : ℕ) (z : MvPolynomial (Fin 22) (MvPolynomial (Fin 56) M31)),
      φ (linePolyMv m z) = PTOP.ProtocolRecords.lineBasis m (φ z) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro z
      conv_lhs => rw [linePolyMv]
      conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
      by_cases hm : m = 0
      · rw [dite_eq_left hm, ite_eq_left hm, map_one]
      · rw [dite_eq_right hm, ite_eq_right hm]
        have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)
        rw [map_mul, ih (m / 2) hlt (2 * z * z - 1)]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        congr 1; split_ifs <;> simp
  change φ (linePolyMv k (MvPolynomial.X q)) = _
  rw [hgen k (MvPolynomial.X q)]
  simp [φ, MvPolynomial.map_X]

private theorem g4dWeightQ56_eval (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (ht1 : 1 + x.t1 ^ 2 ≠ 0)
    (k : Fin 6) (row : Fin 1024) :
    qEval56 (limbVec56Of x) (g4dWeightQ56 k row) =
      (if k.val = 4 then (1 + x.t0 ^ 2) ^ 512 else if k.val = 5 then (1 + x.t1 ^ 2) ^ 512 else 1) *
        (if decide (¬ R0P.CopyActiveRow row) then
          rawWeight (issuedOf fallback x) ⟨1 + k.val, by omega⟩ row -
            rawWeight (issuedOf fallback x) ⟨1 + k.val, by omega⟩ 0
        else rawWeight (issuedOf fallback x) ⟨1 + k.val, by omega⟩ row) := by
  fin_cases k <;> dsimp only
  · rw [show g4dWeightQ56 ⟨0, by decide⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then
        qEqPoly row.val qAlpha - qEqPoly 0 qAlpha else qEqPoly row.val qAlpha) from rfl,
      qEval56_lift48To56_of_x]
    conv_rhs => rw [ite_eq_right (by decide), ite_eq_right (by decide), one_mul]
    rw [show (⟨1 + (⟨0, by decide⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨1, by omega⟩ from rfl]
    split_ifs
    · rw [map_sub, rawWeight_eval_1 fallback x row, rawWeight_eval_1 fallback x 0]; rfl
    · rw [rawWeight_eval_1 fallback x row]
  · rw [show g4dWeightQ56 ⟨1, by decide⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then
        qEqPoly row.val qSuccPoint - qEqPoly 0 qSuccPoint else qEqPoly row.val qSuccPoint) from rfl,
      qEval56_lift48To56_of_x]
    conv_rhs => rw [ite_eq_right (by decide), ite_eq_right (by decide), one_mul]
    rw [show (⟨1 + (⟨1, by decide⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨2, by omega⟩ from rfl]
    split_ifs
    · rw [map_sub, rawWeight_eval_2 fallback x row, rawWeight_eval_2 fallback x 0]; rfl
    · rw [rawWeight_eval_2 fallback x row]
  · rw [show g4dWeightQ56 ⟨2, by decide⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then
        qEqPoly row.val qXor12Point - qEqPoly 0 qXor12Point else qEqPoly row.val qXor12Point) from rfl,
      qEval56_lift48To56_of_x]
    conv_rhs => rw [ite_eq_right (by decide), ite_eq_right (by decide), one_mul]
    rw [show (⟨1 + (⟨2, by decide⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨3, by omega⟩ from rfl]
    split_ifs
    · rw [map_sub, rawWeight_eval_3 fallback x row, rawWeight_eval_3 fallback x 0]; rfl
    · rw [rawWeight_eval_3 fallback x row]
  · rw [show g4dWeightQ56 ⟨3, by decide⟩ row = lift48To56 (if decide (¬ R0P.CopyActiveRow row) then
        qExtraPoly (invTauNat row.val) - qExtraPoly 0 else qExtraPoly (invTauNat row.val)) from rfl,
      qEval56_lift48To56_of_x]
    conv_rhs => rw [ite_eq_right (by decide), ite_eq_right (by decide), one_mul]
    rw [show (⟨1 + (⟨3, by decide⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨4, by omega⟩ from rfl]
    have htau := tau_invTauNat row
    have hrw4 := rawWeight_eval_4 fallback x ⟨invTauNat row.val, htau.1⟩ row htau.2
    have hrw4_0 := rawWeight_eval_4 fallback x 0 0 (by decide)
    dsimp only at hrw4 hrw4_0
    split_ifs
    · rw [map_sub, hrw4, hrw4_0]; rfl
    · rw [hrw4]
  · rw [show g4dWeightQ56 ⟨4, by decide⟩ row = lift48To56 (circleWeightCleared (invTauNat row.val % 4)
        (invTauNat row.val / 4) (decide (¬ R0P.CopyActiveRow row)) qT0) from rfl,
      qEval56_lift48To56_of_x]
    conv_rhs => rw [ite_eq_left rfl]
    have htau := tau_invTauNat row
    exact circleWeightCleared_eval fallback x 0 ⟨invTauNat row.val, htau.1⟩ row htau.2
      qT0 x.t0 (qEvalM_qT0_of_x x) rfl ht0
  · rw [show g4dWeightQ56 ⟨5, by decide⟩ row = lift48To56 (circleWeightCleared (invTauNat row.val % 4)
        (invTauNat row.val / 4) (decide (¬ R0P.CopyActiveRow row)) qT1) from rfl,
      qEval56_lift48To56_of_x]
    conv_rhs => rw [ite_eq_right (by decide), ite_eq_left rfl]
    have htau := tau_invTauNat row
    exact circleWeightCleared_eval fallback x 1 ⟨invTauNat row.val, htau.1⟩ row htau.2
      qT1 x.t1 (qEvalM_qT1_of_x x) rfl ht1

theorem g4dSchurPoly_eval_eq_clear_mul (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (ht1 : 1 + x.t1 ^ 2 ≠ 0)
    (hgd : gammaDet (issuedOf fallback x) ≠ 0) :
    (g4dSchurPoly.map ((MvPolynomial.eval (fun q => nativeLineNode (x.queries q).val)).comp
        (MvPolynomial.map (MvPolynomial.eval (limbVec56Of x))))) =
      g4dClearLeft ((1 + x.t0 ^ 2) ^ 512) ((1 + x.t1 ^ 2) ^ 512) (gammaDet (issuedOf fallback x)) *
        g4dSchurMatRaw fallback x := by
  set c := issuedOf fallback x
  set cx : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).re
  set cy : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).im
  set uVec : Fin 22 → M31 := fun q => nativeLineNode (x.queries q).val
  set D0 : QM31 := (1 + x.t0 ^ 2) ^ 512
  set D1 : QM31 := (1 + x.t1 ^ 2) ^ 512
  set Dg : QM31 := gammaDet c
  have hphi_bal : ∀ (row : Fin 1024) (r : Fin 112),
      ((leftPhi112 cx cy).mulVec (balancedRaw c 0 row)) r =
        if hr : r.val < 24 then
          let kind : Fin 7 := ⟨1 + r.val / 4, by omega⟩
          let l : Fin 4 := ⟨r.val % 4, by omega⟩
          limb (if decide (¬ R0P.CopyActiveRow row) then
            rawWeight c kind row - rawWeight c kind 0
          else rawWeight c kind row) l
        else
          let q : Fin 22 := ⟨(r.val - 24) / 4, by omega⟩
          let s : Fin 4 := ⟨(r.val - 24) % 4, by omega⟩
          let d := invTauNat row.val
          let base := if d % 4 = s.val then PTOP.ProtocolRecords.lineBasis (d / 4) (uVec q) else 0
          let sub0 := if s.val = 0 then (1 : M31) else 0
          if decide (¬ R0P.CopyActiveRow row) then base - sub0 else base := by
    intro row r
    have hia_iff : inactive c row ↔ ¬ R0P.CopyActiveRow row := by
      rw [issuedOf_inactive_iff fallback x row]; simp [R0P.copyInactiveRows]
    have hmul_col : ∀ (v : Fin 112 → M31),
        (leftPhi112 cx cy).mulVec v r = (leftPhi112 cx cy * Matrix.of (fun a (_ : Fin 112) => v a)) r 0 := by
      intro v; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    by_cases hr : r.val < 24
    · rw [dite_eq_left hr, hmul_col]
      have hwt := leftPhi112_mul_weight cx cy (Matrix.of fun a (_ : Fin 112) => balancedRaw c 0 row a) ⟨r.val, hr⟩ 0
      change (leftPhi112 cx cy * Matrix.of fun a (_ : Fin 112) => balancedRaw c 0 row a) ⟨r.val, by omega⟩ 0 = _
      rw [hwt]
      simp only [Matrix.of_apply, balancedRaw]
      by_cases hia : ¬ R0P.CopyActiveRow row
      · rw [ite_eq_left (hia_iff.mpr hia), ite_eq_left (decide_eq_true hia), Pi.sub_apply]
        simp only [raw, dite_eq_left hr]
        have hlin : ∀ (l : Fin 4) (a b : QM31), limb a l - limb b l = limb (a - b) l := fun l a b => by
          fin_cases l <;> rfl
        exact hlin ⟨r.val % 4, by omega⟩ _ _
      · rw [ite_eq_right (fun hc => hia (hia_iff.mp hc)), ite_eq_right (by simp [hia])]
        simp only [raw, dite_eq_left hr]
    · rw [dite_eq_right hr, hmul_col]
      set q : Fin 22 := ⟨(r.val - 24) / 4, by omega⟩
      set s : Fin 4 := ⟨(r.val - 24) % 4, by omega⟩
      have hr_eq : r = ⟨24 + 4 * q.val + s.val, by omega⟩ := Fin.ext (by dsimp [q, s]; omega)
      conv_lhs => rw [hr_eq]
      rw [leftPhi112_mul_query]
      simp only [Matrix.of_apply, balancedRaw]
      have htau_r := tau_invTauNat row
      have hphi_r := phi112_raw_query_entry fallback x q s row (invTauNat row.val / 4)
        ⟨invTauNat row.val % 4, by omega⟩ (by omega) (by rw [show 4 * (invTauNat row.val / 4) + invTauNat row.val % 4 = invTauNat row.val by omega]; exact htau_r.2)
      have hphi_0 := phi112_raw_query_entry fallback x q s 0 0 0 (by decide) (by decide)
      have hlb0 : PTOP.ProtocolRecords.lineBasis 0 (uVec q) = 1 := by simp [PTOP.ProtocolRecords.lineBasis]
      have hphi_sub : ∀ (s' : Fin 4) (f g : Fin 4 → M31),
          PTOP.ProtocolRecords.phi (cx q) (cy q) (fun t => f t - g t) s' =
          PTOP.ProtocolRecords.phi (cx q) (cy q) f s' - PTOP.ProtocolRecords.phi (cx q) (cy q) g s' := by
        intro s' f g; fin_cases s' <;> simp [PTOP.ProtocolRecords.phi] <;> ring
      by_cases hia : ¬ R0P.CopyActiveRow row
      · rw [ite_eq_left (hia_iff.mpr hia), ite_eq_left (decide_eq_true hia)]
        change PTOP.ProtocolRecords.phi (cx q) (cy q)
          (fun t : Fin 4 => raw c row ⟨24 + 4 * q.val + t.val, by omega⟩ -
            raw c 0 ⟨24 + 4 * q.val + t.val, by omega⟩) s = _
        rw [hphi_sub s, hphi_r, hphi_0, hlb0]
        congr 1
        · by_cases hs : invTauNat row.val % 4 = s.val
          · rw [if_pos (Fin.ext hs), if_pos hs]
          · rw [if_neg (fun h => hs (congrArg Fin.val h)), if_neg hs]
        · by_cases hs0 : s.val = 0
          · rw [if_pos (Fin.ext hs0.symm), if_pos hs0]
          · rw [if_neg (fun h => hs0 (congrArg Fin.val h).symm), if_neg hs0]
      · rw [if_neg (fun hc => hia (hia_iff.mp hc)), if_neg (by simp [hia])]
        rw [hphi_r]
        by_cases hs : invTauNat row.val % 4 = s.val
        · rw [if_pos (Fin.ext hs), if_pos hs]
        · rw [if_neg (fun h => hs (congrArg Fin.val h)), if_neg hs]
  ext i j
  rw [Matrix.map_apply, evalTwoHom56_apply, Matrix.mul_apply]
  set lnJ := g4dColLane j
  set rowJ := g4dColRow j
  set dJ := invTauNat rowJ.val
  set iaJ := decide (¬ R0P.CopyActiveRow rowJ)
  by_cases hi1 : i.val < 414
  · -- Top `9 × 46` block (`i < 414`)
    have hsum_46 : (∑ k : Fin 1824, g4dClearLeft D0 D1 Dg i k * g4dSchurMatRaw fallback x k j) =
        ∑ r : Fin 46,
          QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) ⟨i.val % 46, by omega⟩ r *
          (if i.val / 46 = lnJ.val then
            ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r))
           else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun r : Fin 46 => (⟨46 * (i.val / 46) + r.val, by omega⟩ : Fin 1824)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr := r.isLt
        have hlt : 46 * (i.val / 46) + r.val < 414 := by omega
        have hdiv : (46 * (i.val / 46) + r.val) / 46 = i.val / 46 := by omega
        have hmod : (46 * (i.val / 46) + r.val) % 46 = r.val := by omega
        have hrfin : (⟨(46 * (i.val / 46) + r.val) % 46, by omega⟩ : Fin 46) = r := Fin.ext hmod
        simp only [g4dClearLeft, g4dSchurMatRaw, Matrix.of_apply, hi1, hlt,
          hdiv, hrfin, eq_self, and_self, ↓reduceIte, ↓reduceDIte]
        rfl
      · intro k _ hk
        simp only [g4dClearLeft, Matrix.of_apply, ite_eq_left hi1]
        have hnot : ¬ (i.val / 46 = k.val / 46 ∧ k.val < 414) := by
          rintro ⟨hd, hlt⟩
          apply hk
          refine Finset.mem_image.mpr ⟨⟨k.val % 46, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        simp [hnot]
    rw [hsum_46]
    simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_left hi1]
    by_cases hln : i.val / 46 = lnJ.val
    · rw [ite_eq_left hln]
      simp only [hln, eq_self, ↓reduceIte]
      by_cases h24 : i.val % 46 < 24
      · rw [dite_eq_left h24]
        have hevC : evalTwo uVec (limbVec56Of x)
            (MvPolynomial.C ((g4dWeightQ56 ⟨i.val % 46 / 4, by omega⟩ rowJ).limb ⟨i.val % 46 % 4, by omega⟩)) =
            limb (qEval56 (limbVec56Of x) (g4dWeightQ56 ⟨i.val % 46 / 4, by omega⟩ rowJ)) ⟨i.val % 46 % 4, by omega⟩ := by
          rw [← evalTwoHom56_apply]; simp [limb_qEval56]
        rw [hevC]
        have htauJ := tau_invTauNat rowJ
        by_cases h16 : i.val % 46 < 16
        · -- `rI < 16`: `blockDiagClear46` is identity!
          have hr_eq : (∑ r : Fin 46,
              QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) ⟨i.val % 46, by omega⟩ r *
              ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r))) =
              ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl ⟨i.val % 46, by omega⟩)) := by
            have h1 := QRing.blockDiagClear46_mul_lt16 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
              (Matrix.of fun r (_ : Fin 46) => ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r)))
              ⟨i.val % 46, by omega⟩ 0 h16
            simpa [Matrix.mul_apply] using h1
          rw [hr_eq]
          have heR : (eR112 (Sum.inl ⟨i.val % 46, by omega⟩)).val = i.val % 46 := by
            simp [eR112, h24]
          rw [hphi_bal rowJ (eR112 (Sum.inl ⟨i.val % 46, by omega⟩)), dite_eq_left (by omega)]
          simp only [heR]
          refine congrArg (fun z => limb z ⟨i.val % 46 % 4, by omega⟩) ?_
          rw [g4dWeightQ56_eval fallback x ht0 ht1]
          rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega), one_mul]
        · by_cases h20 : i.val % 46 < 20
          · -- `16 ≤ rI < 20`: `mulMat4 D0`!
            have h1 := QRing.blockDiagClear46_mul_16_19 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
              (Matrix.of fun r (_ : Fin 46) => ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r)))
              ⟨i.val % 46 - 16, by omega⟩ 0
            have hfin : (⟨16 + (i.val % 46 - 16), by omega⟩ : Fin 46) = ⟨i.val % 46, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin] at h1
            have hr_eq : (∑ r : Fin 46,
                QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) ⟨i.val % 46, by omega⟩ r *
                ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r))) =
                (QRing.mulMat4 (qm31Equiv.symm D0)).mulVec (fun t : Fin 4 =>
                  ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl ⟨16 + t.val, by omega⟩)))
                  ⟨i.val % 46 - 16, by omega⟩ := by
              simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
            rw [hr_eq]
            have hvec : (fun t : Fin 4 => ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ))
                (eR112 (Sum.inl ⟨16 + t.val, by omega⟩))) =
                limb (if decide (¬ R0P.CopyActiveRow rowJ) then
                  rawWeight c ⟨5, by omega⟩ rowJ - rawWeight c ⟨5, by omega⟩ 0
                else rawWeight c ⟨5, by omega⟩ rowJ) := by
              funext t
              rw [hphi_bal rowJ (eR112 (Sum.inl ⟨16 + t.val, by omega⟩))]
              have ht4 := t.isLt
              have heR : (eR112 (Sum.inl ⟨16 + t.val, by omega⟩)).val = 16 + t.val := by
                simp [eR112, show 16 + t.val < 24 by omega]
              rw [dite_eq_left (by omega)]
              simp only [heR]
              have hk5 : (⟨1 + (16 + t.val) / 4, by omega⟩ : Fin 7) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
              have hl4 : (⟨(16 + t.val) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
              rw [hk5, hl4]
            rw [hvec, mulMat4_qm31_mulVec]
            have hl_eq : (⟨i.val % 46 % 4, by omega⟩ : Fin 4) = ⟨i.val % 46 - 16, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hl_eq]
            refine congrArg (fun z => limb z ⟨i.val % 46 - 16, by omega⟩) ?_
            rw [g4dWeightQ56_eval fallback x ht0 ht1]
            rw [ite_eq_left (by dsimp only; omega)]
            have hk5 : (⟨1 + i.val % 46 / 4, by omega⟩ : Fin 7) = ⟨5, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk5]
          · -- `20 ≤ rI < 24`: `mulMat4 D1`!
            have h1 := QRing.blockDiagClear46_mul_20_23 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
              (Matrix.of fun r (_ : Fin 46) => ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r)))
              ⟨i.val % 46 - 20, by omega⟩ 0
            have hfin : (⟨20 + (i.val % 46 - 20), by omega⟩ : Fin 46) = ⟨i.val % 46, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin] at h1
            have hr_eq : (∑ r : Fin 46,
                QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) ⟨i.val % 46, by omega⟩ r *
                ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r))) =
                (QRing.mulMat4 (qm31Equiv.symm D1)).mulVec (fun t : Fin 4 =>
                  ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl ⟨20 + t.val, by omega⟩)))
                  ⟨i.val % 46 - 20, by omega⟩ := by
              simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
            rw [hr_eq]
            have hvec : (fun t : Fin 4 => ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ))
                (eR112 (Sum.inl ⟨20 + t.val, by omega⟩))) =
                limb (if decide (¬ R0P.CopyActiveRow rowJ) then
                  rawWeight c ⟨6, by omega⟩ rowJ - rawWeight c ⟨6, by omega⟩ 0
                else rawWeight c ⟨6, by omega⟩ rowJ) := by
              funext t
              rw [hphi_bal rowJ (eR112 (Sum.inl ⟨20 + t.val, by omega⟩))]
              have ht4 := t.isLt
              have heR : (eR112 (Sum.inl ⟨20 + t.val, by omega⟩)).val = 20 + t.val := by
                simp [eR112, show 20 + t.val < 24 by omega]
              rw [dite_eq_left (by omega)]
              simp only [heR]
              have hk6 : (⟨1 + (20 + t.val) / 4, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
              have hl4 : (⟨(20 + t.val) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
              rw [hk6, hl4]
            rw [hvec, mulMat4_qm31_mulVec]
            have hl_eq : (⟨i.val % 46 % 4, by omega⟩ : Fin 4) = ⟨i.val % 46 - 20, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hl_eq]
            refine congrArg (fun z => limb z ⟨i.val % 46 - 20, by omega⟩) ?_
            rw [g4dWeightQ56_eval fallback x ht0 ht1]
            rw [ite_eq_right (by dsimp only; omega), ite_eq_left (by dsimp only; omega)]
            have hk6 : (⟨1 + i.val % 46 / 4, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hk6]
      · -- `24 ≤ rI < 46`: query rows on channel 0 (`blockDiagClear46` is identity!)
        rw [dite_eq_right h24]
        have h1 := QRing.blockDiagClear46_mul_ge24 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
          (Matrix.of fun r (_ : Fin 46) => ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r)))
          ⟨i.val % 46, by omega⟩ 0 (by dsimp; omega)
        have hr_eq : (∑ r : Fin 46,
            QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) ⟨i.val % 46, by omega⟩ r *
            ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl r))) =
            ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inl ⟨i.val % 46, by omega⟩)) := by
          simpa [Matrix.mul_apply] using h1
        rw [hr_eq, hphi_bal rowJ (eR112 (Sum.inl ⟨i.val % 46, by omega⟩))]
        have heR : (eR112 (Sum.inl ⟨i.val % 46, by omega⟩)).val = 24 + 4 * (i.val % 46 - 24) := by
          simp [eR112, h24]
        rw [dite_eq_right (by omega)]
        have hq_eq : (⟨((eR112 (Sum.inl ⟨i.val % 46, by omega⟩)).val - 24) / 4, by omega⟩ : Fin 22) =
            ⟨i.val % 46 - 24, by omega⟩ := Fin.ext (by dsimp only; rw [heR]; omega)
        have hs_eq : ((eR112 (Sum.inl ⟨i.val % 46, by omega⟩)).val - 24) % 4 = 0 := by rw [heR]; omega
        simp only [hq_eq, hs_eq, ↓reduceIte]
        have hev_lp : evalTwo uVec (limbVec56Of x)
            (linePolyMv (invTauNat rowJ.val / 4) (MvPolynomial.X (⟨i.val % 46 - 24, by omega⟩ : Fin 22))) =
            PTOP.ProtocolRecords.lineBasis (invTauNat rowJ.val / 4) (uVec ⟨i.val % 46 - 24, by omega⟩) :=
          evalTwo_linePolyMv uVec (limbVec56Of x) _ _
        by_cases hs0 : invTauNat rowJ.val % 4 = 0
        · rw [ite_eq_left hs0, ite_eq_left hs0]
          by_cases hia : decide (¬ R0P.CopyActiveRow rowJ) = true
          · rw [ite_eq_left hia, ite_eq_left hia, ← evalTwoHom56_apply, map_sub, map_one, evalTwoHom56_apply, hev_lp]
          · rw [ite_eq_right hia, ite_eq_right hia, hev_lp]
        · rw [ite_eq_right hs0, ite_eq_right hs0]
          by_cases hia : decide (¬ R0P.CopyActiveRow rowJ) = true
          · rw [ite_eq_left hia, ite_eq_left hia, ← evalTwoHom56_apply, map_neg, map_one]; ring
          · rw [ite_eq_right hia, ite_eq_right hia, ← evalTwoHom56_apply, map_zero]
    · rw [ite_eq_right hln]; simp [hln, evalTwo]
  · by_cases hi2 : i.val < 744
    · -- Middle `15 × 22` block (`414 ≤ i < 744`): `g4dClearLeft` is identity!
      rw [Finset.sum_eq_single i]
      · let u := (i.val - 414) / 22
        let q : Fin 22 := ⟨(i.val - 414) % 22, by omega⟩
        let b := g4dS123Blocks.getD u (0, 1)
        have hL : g4dSchurPoly i j =
            if b.1 = lnJ.val ∧ b.2 = invTauNat rowJ.val % 4 then
              linePolyMv (invTauNat rowJ.val / 4) (MvPolynomial.X q)
            else 0 := by
          unfold g4dSchurPoly; simp only [Matrix.of_apply, dite_eq_right hi1, dite_eq_left hi2]; rfl
        have hCl : g4dClearLeft D0 D1 Dg i i = 1 := by
          unfold g4dClearLeft; simp only [Matrix.of_apply, hi1, hi2, ↓reduceIte]
        have hR : g4dSchurMatRaw fallback x i j =
            if b.1 = lnJ.val then
              ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt u (by omega)⟩, q)))
            else 0 := by
          unfold g4dSchurMatRaw; simp only [Matrix.of_apply, dite_eq_right hi1, dite_eq_left hi2]; rfl
        rw [hL, hCl, one_mul, hR]
        have hb2_range : b.2 = 1 ∨ b.2 = 2 ∨ b.2 = 3 := by
          have h := g4dS123Blocks_snd_mem ⟨u, by dsimp [u]; omega⟩
          exact h
        by_cases hln : b.1 = lnJ.val
        · rw [ite_eq_left hln]
          rw [hphi_bal rowJ (eR112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt u (by dsimp [u]; omega)⟩, q)))]
          have heR : (eR112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt u (by dsimp [u]; omega)⟩, q))).val = 24 + 4 * q.val + b.2 := by
            simp only [eR112]; dsimp; omega
          rw [dite_eq_right (by omega)]
          have hq_eq : (⟨((eR112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt u (by dsimp [u]; omega)⟩, q))).val - 24) / 4, by omega⟩ : Fin 22) = q :=
            Fin.ext (by dsimp only; rw [heR]; have := q.isLt; omega)
          have hs_eq : ((eR112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt u (by dsimp [u]; omega)⟩, q))).val - 24) % 4 = b.2 := by
            rw [heR]; omega
          have hs_ne0 : b.2 ≠ 0 := by omega
          simp only [hq_eq, hs_eq, hs_ne0, ↓reduceIte, sub_zero]
          by_cases hs : b.2 = invTauNat rowJ.val % 4
          · rw [ite_eq_left ⟨hln, hs⟩, ite_eq_left hs.symm]
            have hev_lp : evalTwo uVec (limbVec56Of x)
                (linePolyMv (invTauNat rowJ.val / 4) (MvPolynomial.X q)) =
                PTOP.ProtocolRecords.lineBasis (invTauNat rowJ.val / 4) (uVec q) :=
              evalTwo_linePolyMv uVec (limbVec56Of x) _ _
            split_ifs <;> exact hev_lp
          · rw [ite_eq_right (fun h => hs h.2)]
            have hs' : invTauNat rowJ.val % 4 ≠ b.2 := fun h => hs h.symm
            simp only [ite_eq_right hs', ite_self, evalTwo, map_zero]
        · rw [ite_eq_right hln, ite_eq_right (fun h => hln h.1)]; simp [evalTwo]
      · intro k _ hki
        simp [g4dClearLeft, hi1, hi2, Ne.symm hki]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · -- Bottom `1080` rows (`744 ≤ i < 1824`): `mulMat4 Dg`!
      have hsum_4 : (∑ k : Fin 1824, g4dClearLeft D0 D1 Dg i k * g4dSchurMatRaw fallback x k j) =
          (QRing.mulMat4 (qm31Equiv.symm Dg)).mulVec
            (fun t : Fin 4 => compensated c lnJ rowJ ⟨4 * ((i.val - 744) / 4) + t.val, by omega⟩)
            ⟨(i.val - 744) % 4, by omega⟩ := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image fun r : Fin 4 => (⟨744 + 4 * ((i.val - 744) / 4) + r.val, by omega⟩ : Fin 1824)))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr := r.isLt
          have hge1 : ¬ (744 + 4 * ((i.val - 744) / 4) + r.val < 414) := by omega
          have hge2 : ¬ (744 + 4 * ((i.val - 744) / 4) + r.val < 744) := by omega
          have hdiv : (744 + 4 * ((i.val - 744) / 4) + r.val - 744) / 4 = (i.val - 744) / 4 := by omega
          have hmod : (744 + 4 * ((i.val - 744) / 4) + r.val - 744) % 4 = r.val := by omega
          have hrfin : (⟨(744 + 4 * ((i.val - 744) / 4) + r.val - 744) % 4, by omega⟩ : Fin 4) = r := Fin.ext hmod
          have hsub_eq : (⟨744 + 4 * ((i.val - 744) / 4) + r.val - 744, by omega⟩ : Fin 1084) =
              ⟨4 * ((i.val - 744) / 4) + r.val, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [g4dClearLeft, g4dSchurMatRaw, Matrix.of_apply, hi1, hi2,
            hge1, hge2, show 744 ≤ 744 + 4 * ((i.val - 744) / 4) + r.val by omega,
            hdiv, hrfin, eq_self, and_self, ↓reduceIte, ↓reduceDIte, hsub_eq]
          rfl
        · intro k _ hk
          simp only [g4dClearLeft, Matrix.of_apply, ite_eq_right hi1, ite_eq_right hi2]
          have hnot : ¬ (744 ≤ k.val ∧ (i.val - 744) / 4 = (k.val - 744) / 4) := by
            rintro ⟨hge, hd⟩
            apply hk
            refine Finset.mem_image.mpr ⟨⟨(k.val - 744) % 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          simp [hnot]
      rw [hsum_4]
      simp only [g4dSchurPoly, Matrix.of_apply, dite_eq_right hi1, dite_eq_right hi2]
      have hevC : evalTwo uVec (limbVec56Of x)
          (MvPolynomial.C ((qClearedComp56 lnJ rowJ ⟨(i.val - 744) / 4, by omega⟩).limb ⟨(i.val - 744) % 4, by omega⟩)) =
          limb (qEval56 (limbVec56Of x) (qClearedComp56 lnJ rowJ ⟨(i.val - 744) / 4, by omega⟩)) ⟨(i.val - 744) % 4, by omega⟩ := by
        rw [← evalTwoHom56_apply]; simp [limb_qEval56]
      rw [hevC]
      dsimp only [lnJ, rowJ, Dg, c]
      exact qClearedComp56_eval fallback x hgd (g4dColLane j) (g4dColRow j) ⟨(i.val - 744) / 4, by omega⟩ ⟨(i.val - 744) % 4, by omega⟩

private theorem g4d_lineBasis_mul4_coset (m : ℕ) (n : Fin (4 * 65536)) :
    PTOP.ProtocolRecords.lineBasis (4 * m) (nativeLineNode n.val) =
      PTOP.ProtocolRecords.lineBasis m (cosetNode ⟨n.val / 4, by have := n.isLt; omega⟩) := by
  have h1 : PTOP.ProtocolRecords.lineBasis (4 * m) (nativeLineNode n.val) =
      PTOP.ProtocolRecords.lineBasis (2 * m) (2 * nativeLineNode n.val * nativeLineNode n.val - 1) := by
    by_cases hm : m = 0
    · subst hm; simp [PTOP.ProtocolRecords.lineBasis]
    · conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
      have hne : 4 * m ≠ 0 := by omega
      have hmod : (4 * m) % 2 = 0 := by omega
      have hdiv : (4 * m) / 2 = 2 * m := by omega
      simp [hne, hmod, hdiv]
  have h2 : PTOP.ProtocolRecords.lineBasis (2 * m) (2 * nativeLineNode n.val * nativeLineNode n.val - 1) =
      PTOP.ProtocolRecords.lineBasis m (cheb2 (nativeLineNode n.val)) := by
    by_cases hm : m = 0
    · subst hm; simp [PTOP.ProtocolRecords.lineBasis]
    · conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
      have hne : 2 * m ≠ 0 := by omega
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [hne, hmod, hdiv, cheb2]
  rw [h1, h2, cheb2_nativeLineNode_eq_coset n.val]
  rfl

private theorem g4d_phi112_balanced_query_entry (fallback : QM31 × QM31) (x : AttemptChallenge)
    (q : Fin 22) (s : Fin 4) (j : Fin 112) (m : ℕ) (s0 : Fin 4)
    (hm : 16 * m + s0.val < 1024) (htau : tau (16 * m + s0.val) = (ownRows j).val) :
    (leftPhi112 (fun q' => (Native.circlePower (x.queries q').val).re)
        (fun q' => (Native.circlePower (x.queries q').val).im) *
      ownMatrix (issuedOf fallback x))
      ⟨24 + 4 * q.val + s.val, by omega⟩ j =
    (if s0 = s then PTOP.ProtocolRecords.lineBasis m (cosetNode (coset4Tuple x.queries q)) else 0) -
      if inactive (issuedOf fallback x) (ownRows j) then (if s = 0 then 1 else 0) else 0 := by
  set c := issuedOf fallback x
  set cx := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).re
  set cy := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).im
  rw [leftPhi112_mul_query cx cy (ownMatrix c) q s j]
  have hphi_sub : ∀ v₁ v₂ : Fin 4 → M31,
      PTOP.ProtocolRecords.phi (cx q) (cy q) (fun t => v₁ t - v₂ t) s =
        PTOP.ProtocolRecords.phi (cx q) (cy q) v₁ s - PTOP.ProtocolRecords.phi (cx q) (cy q) v₂ s := by
    intro v₁ v₂
    rw [← phiMatrixM31_mulVec, ← phiMatrixM31_mulVec, ← phiMatrixM31_mulVec]
    change ((phiMatrixM31 (cx q) (cy q)).mulVec (v₁ - v₂)) s = _
    rw [Matrix.mulVec_sub]; rfl
  have hr := phi112_raw_query_entry fallback x q s (ownRows j) (4 * m) s0
    (by omega) (by simpa [show 4 * (4 * m) = 16 * m by omega] using htau)
  have h0 := phi112_raw_query_entry fallback x q s 0 0 0 (by decide) (by decide)
  have hlb0 : PTOP.ProtocolRecords.lineBasis 0 (nativeLineNode (x.queries q).val) = 1 := by
    rw [PTOP.ProtocolRecords.lineBasis]; simp
  rw [hlb0] at h0
  have hcoset := g4d_lineBasis_mul4_coset m (x.queries q)
  have hct : (⟨(x.queries q).val / 4, by have := (x.queries q).isLt; omega⟩ : Fin 65536) =
      coset4Tuple x.queries q := rfl
  rw [hct] at hcoset
  by_cases hia : inactive c (ownRows j)
  · have hvec : (fun t : Fin 4 =>
        ownMatrix c ⟨24 + 4 * q.val + t.val, by omega⟩ j) =
        (fun t : Fin 4 => raw c (ownRows j) ⟨24 + 4 * q.val + t.val, by omega⟩ -
          raw c 0 ⟨24 + 4 * q.val + t.val, by omega⟩) := by
      funext t; simp [ownMatrix, balancedRaw, hia]
    rw [hvec, hphi_sub, hr, h0, hcoset, ite_eq_left hia]
    have hiff : ((0 : Fin 4) = s) ↔ (s = 0) := eq_comm
    simp [hiff]
  · have hvec : (fun t : Fin 4 =>
        ownMatrix c ⟨24 + 4 * q.val + t.val, by omega⟩ j) =
        (fun t : Fin 4 => raw c (ownRows j) ⟨24 + 4 * q.val + t.val, by omega⟩) := by
      funext t; simp [ownMatrix, balancedRaw, hia]
    rw [hvec, hr, hcoset, ite_eq_right hia, sub_zero]

private theorem g4b_leftPhi112_own_inl_inl (fallback : QM31 × QM31) (x : AttemptChallenge)
    (i j : Fin 46) :
    (leftPhi112 (fun q' => (Native.circlePower (x.queries q').val).re)
        (fun q' => (Native.circlePower (x.queries q').val).im) *
      ownMatrix (issuedOf fallback x)) (eR112 (Sum.inl i)) (eC112 (Sum.inl j)) =
    g4bB0Mat fallback x i j := by
  set c := issuedOf fallback x
  set cx := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).re
  set cy := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).im
  simp only [g4bB0Mat, Matrix.of_apply]
  have htm := g4bS0_tau_match j
  have hia_iff : inactive c (ownRows (eC112 (Sum.inl j))) ↔ g4bS0Inactive.getD j.val false = true := by
    rw [issuedOf_inactive_iff, R0P.copyInactiveRows, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [← htm.2.2.2, decide_eq_true_eq]
  by_cases hi : i.val < 24
  · rw [dite_eq_left hi]
    have heR : eR112 (Sum.inl i) = ⟨i.val, by omega⟩ := by simp [eR112, hi]
    rw [heR, leftPhi112_mul_weight cx cy (ownMatrix c) ⟨i.val, hi⟩ (eC112 (Sum.inl j))]
    change balancedRaw c 0 (ownRows (eC112 (Sum.inl j))) ⟨i.val, by omega⟩ = _
    unfold balancedRaw
    by_cases hia : inactive c (ownRows (eC112 (Sum.inl j)))
    · rw [ite_eq_left hia, ite_eq_left (hia_iff.mp hia)]
      simp only [Pi.sub_apply, raw, dite_eq_left hi]
      have hlin : ∀ (l : Fin 4) (a b : QM31), limb a l - limb b l = limb (a - b) l := fun l a b => by
        fin_cases l <;> rfl
      exact hlin ⟨i.val % 4, by omega⟩ _ _
    · rw [ite_eq_right hia, ite_eq_right (fun h => hia (hia_iff.mpr h))]
      simp only [raw, dite_eq_left hi]; rfl
  · rw [dite_eq_right hi]
    have heR : eR112 (Sum.inl i) = ⟨24 + 4 * (i.val - 24) + (0 : Fin 4).val, by omega⟩ := by
      simp [eR112, hi]
    rw [heR]
    have he := g4d_phi112_balanced_query_entry fallback x ⟨i.val - 24, by omega⟩ 0 (eC112 (Sum.inl j))
      (g4bS0M.getD j.val 0) 0 (by simpa using htm.1) (by simpa using htm.2.1)
    rw [he]
    by_cases hia : inactive c (ownRows (eC112 (Sum.inl j)))
    · rw [ite_eq_left hia, ite_eq_left (hia_iff.mp hia)]; simp
    · rw [ite_eq_right hia, ite_eq_right (fun h => hia (hia_iff.mpr h))]; simp

private theorem g4b_leftPhi112_own_inr_inl (fallback : QM31 × QM31) (x : AttemptChallenge)
    (s : Fin 3) (q : Fin 22) (j : Fin 46) :
    (leftPhi112 (fun q' => (Native.circlePower (x.queries q').val).re)
        (fun q' => (Native.circlePower (x.queries q').val).im) *
      ownMatrix (issuedOf fallback x)) (eR112 (Sum.inr (s, q))) (eC112 (Sum.inl j)) = 0 := by
  have htm := g4bS0_tau_match j
  have heR : eR112 (Sum.inr (s, q)) = ⟨24 + 4 * q.val + (⟨s.val + 1, by omega⟩ : Fin 4).val, by omega⟩ := rfl
  rw [heR]
  have he := g4d_phi112_balanced_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC112 (Sum.inl j))
    (g4bS0M.getD j.val 0) 0 (by simpa using htm.1) (by simpa using htm.2.1)
  rw [he]
  have h1 : (0 : Fin 4) ≠ ⟨s.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := h1.symm
  simp [h1, h2]

private theorem g4b_leftPhi112_own_inr_inr (fallback : QM31 × QM31) (x : AttemptChallenge)
    (s : Fin 3) (q : Fin 22) (t : Fin 3) (j : Fin 22) :
    (leftPhi112 (fun q' => (Native.circlePower (x.queries q').val).re)
        (fun q' => (Native.circlePower (x.queries q').val).im) *
      ownMatrix (issuedOf fallback x)) (eR112 (Sum.inr (s, q))) (eC112 (Sum.inr (t, j))) =
    if t = s then g4bV1Mat (fun q' => cosetNode (coset4Tuple x.queries q')) q j else 0 := by
  have heR : eR112 (Sum.inr (s, q)) = ⟨24 + 4 * q.val + (⟨s.val + 1, by omega⟩ : Fin 4).val, by omega⟩ := rfl
  rw [heR]
  have htm := g4bS123_tau_match t j
  have he := g4d_phi112_balanced_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC112 (Sum.inr (t, j)))
    (g4bV1M.getD j.val 0) ⟨t.val + 1, by omega⟩ htm.1 htm.2
  rw [he]
  have hne0 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hiff : ((⟨t.val + 1, by omega⟩ : Fin 4) = ⟨s.val + 1, by omega⟩) ↔ t = s := by
    constructor
    · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro h; subst h; rfl
  simp only [hne0, ↓reduceIte, ite_self, sub_zero, hiff, g4bV1Mat, Matrix.of_apply]

private theorem g4b_own_det_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0) :
    (ownMatrix (issuedOf fallback x)).det ≠ 0 := by
  set c := issuedOf fallback x
  set cx := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).re
  set cy := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).im
  have hsub : ((leftPhi112 cx cy * ownMatrix c).submatrix eR112 eC112).det ≠ 0 := by
    apply block_upper4_det_ne_zero
    · intro s q j; exact g4b_leftPhi112_own_inr_inl fallback x s q j
    · intro s t q j hst
      simp only [Matrix.submatrix_apply]
      rw [g4b_leftPhi112_own_inr_inr fallback x s q t j, if_neg hst.symm]
    · have hEq : (Matrix.of fun i j : Fin 46 =>
          ((leftPhi112 cx cy * ownMatrix c).submatrix eR112 eC112) (Sum.inl i) (Sum.inl j)) =
          g4bB0Mat fallback x := by
        ext i j
        simp only [Matrix.of_apply, Matrix.submatrix_apply]
        exact g4b_leftPhi112_own_inl_inl fallback x i j
      rw [hEq]; exact hB0
    · intro s
      have hEq : (Matrix.of fun q j : Fin 22 =>
          ((leftPhi112 cx cy * ownMatrix c).submatrix eR112 eC112) (Sum.inr (s, q)) (Sum.inr (s, j))) =
          g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q)) := by
        ext q j
        simp only [Matrix.of_apply, Matrix.submatrix_apply]
        rw [g4b_leftPhi112_own_inr_inr fallback x s q s j, if_pos rfl]
      rw [hEq]; exact hV1
  have hmul : (leftPhi112 cx cy * ownMatrix c).det ≠ 0 := by
    intro h0
    have hperm : ((leftPhi112 cx cy * ownMatrix c).submatrix eR112 eC112).det =
        (leftPhi112 cx cy * ownMatrix c).det * (Equiv.Perm.sign (eR112.symm.trans eC112) : M31) := by
      have heq : (leftPhi112 cx cy * ownMatrix c).submatrix eR112 eC112 =
          ((leftPhi112 cx cy * ownMatrix c).submatrix id (eR112.symm.trans eC112)).submatrix eR112 eR112 := by
        ext i j; simp
      rw [heq, Matrix.det_submatrix_equiv_self, Matrix.det_permute', mul_comm]
    rw [h0, zero_mul] at hperm
    exact hsub hperm
  rw [Matrix.det_mul] at hmul
  exact right_ne_zero_of_mul hmul

private noncomputable def g4dDownBlk (fallback : QM31 × QM31) (x : AttemptChallenge) :
    Matrix (Fin 744) (Fin 744) M31 :=
  fun i j => g4dSchurMatRaw fallback x (Fin.castAdd 1080 i) (Fin.castAdd 1080 j)

private noncomputable def g4dBBlk (fallback : QM31 × QM31) (x : AttemptChallenge) :
    Matrix (Fin 744) (Fin 1080) M31 :=
  fun i j => g4dSchurMatRaw fallback x (Fin.castAdd 1080 i) (Fin.natAdd 744 j)

private noncomputable def g4dCBlk (fallback : QM31 × QM31) (x : AttemptChallenge) :
    Matrix (Fin 1080) (Fin 744) M31 :=
  fun i j => g4dSchurMatRaw fallback x (Fin.natAdd 744 i) (Fin.castAdd 1080 j)

private noncomputable def g4dYBlk (fallback : QM31 × QM31) (x : AttemptChallenge) :
    Matrix (Fin 1080) (Fin 1080) M31 :=
  fun i j => g4dSchurMatRaw fallback x (Fin.natAdd 744 i) (Fin.natAdd 744 j)

private def g4dE744 : _root_.Equiv (Fin 46 × Fin 9 ⊕ Fin 22 × Fin 15) (Fin 744) where
  toFun
    | Sum.inl (r, ln) => ⟨46 * ln.val + r.val, by omega⟩
    | Sum.inr (q, u) => ⟨414 + 22 * u.val + q.val, by omega⟩
  invFun i :=
    if h : i.val < 414 then Sum.inl (⟨i.val % 46, by omega⟩, ⟨i.val / 46, by omega⟩)
    else Sum.inr (⟨(i.val - 414) % 22, by omega⟩, ⟨(i.val - 414) / 22, by omega⟩)
  left_inv a := by
    rcases a with ⟨r, ln⟩ | ⟨q, u⟩
    · have hr := r.isLt; have hln := ln.isLt
      simp only [show 46 * ln.val + r.val < 414 by omega, ↓reduceDIte]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · have hq := q.isLt; have hu := u.isLt
      simp only [show ¬ (414 + 22 * u.val + q.val < 414) by omega, ↓reduceDIte]
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  right_inv i := by
    by_cases h : i.val < 414
    · simp only [dite_eq_left h]; exact Fin.ext (by dsimp; omega)
    · simp only [dite_eq_right h]; exact Fin.ext (by dsimp; omega)

private def g4dE744' : _root_.Equiv (Fin 9 × Fin 46 ⊕ Fin 15 × Fin 22) (Fin 744) where
  toFun
    | Sum.inl (ln, r) => ⟨46 * ln.val + r.val, by omega⟩
    | Sum.inr (u, q) => ⟨414 + 22 * u.val + q.val, by omega⟩
  invFun i :=
    if h : i.val < 414 then Sum.inl (⟨i.val / 46, by omega⟩, ⟨i.val % 46, by omega⟩)
    else Sum.inr (⟨(i.val - 414) / 22, by omega⟩, ⟨(i.val - 414) % 22, by omega⟩)
  left_inv a := by
    rcases a with ⟨ln, r⟩ | ⟨u, q⟩
    · have hr := r.isLt; have hln := ln.isLt
      simp only [show 46 * ln.val + r.val < 414 by omega, ↓reduceDIte]
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · have hq := q.isLt; have hu := u.isLt
      simp only [show ¬ (414 + 22 * u.val + q.val < 414) by omega, ↓reduceDIte]
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  right_inv i := by
    by_cases h : i.val < 414
    · simp only [dite_eq_left h]; exact Fin.ext (by dsimp; omega)
    · simp only [dite_eq_right h]; exact Fin.ext (by dsimp; omega)

private theorem g4dColLane_natAdd (j : Fin 1080) :
    g4dColLane (Fin.natAdd 744 j) = (semanticCell j).1 := by
  unfold g4dColLane
  rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega),
      dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
  have h : (⟨(Fin.natAdd 744 j).val - 744, by simp only [Fin.val_natAdd]; omega⟩ : Fin 1080) = j :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  rw [h]

private theorem g4dColRow_natAdd (j : Fin 1080) :
    g4dColRow (Fin.natAdd 744 j) = (semanticCell j).2 := by
  unfold g4dColRow
  rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega),
      dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
  have h : (⟨(Fin.natAdd 744 j).val - 744, by simp only [Fin.val_natAdd]; omega⟩ : Fin 1080) = j :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  rw [h]

private theorem g4d_sum_s123_eq (ln : ℕ) (g : Fin 3 → Fin 22 → M31)
    (hzero : ∀ (s : Fin 3) (q : Fin 22), (ln, s.val + 1) ∉ g4dS123Blocks → g s q = 0) :
    (∑ u : Fin 15, ∑ q : Fin 22,
        if (g4dS123Blocks.getD u.val (0, 1)).1 = ln then
          g ⟨(g4dS123Blocks.getD u.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u.val u.isLt⟩ q
        else 0) =
      ∑ s : Fin 3, ∑ q : Fin 22, g s q := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter fun s : Fin 3 => (ln, s.val + 1) ∈ g4dS123Blocks))]
  · refine Finset.sum_bij (fun s hs =>
        ⟨g4dS123Blocks.idxOf (ln, s.val + 1),
          List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
    · intro s hs
      have hmem := (Finset.mem_filter.mp hs).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hget : g4dS123Blocks.getD (g4dS123Blocks.idxOf (ln, s.val + 1)) (0, 1) = (ln, s.val + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem)]
        simp [List.getElem_idxOf]
      rw [hget]
    · intro s₁ hs₁ s₂ hs₂ h
      have hmem1 := (Finset.mem_filter.mp hs₁).2
      have hmem2 := (Finset.mem_filter.mp hs₂).2
      have hget1 : g4dS123Blocks[g4dS123Blocks.idxOf (ln, s₁.val + 1)]'(List.idxOf_lt_length_of_mem hmem1) =
          (ln, s₁.val + 1) := List.getElem_idxOf _
      have hget2 : g4dS123Blocks[g4dS123Blocks.idxOf (ln, s₂.val + 1)]'(List.idxOf_lt_length_of_mem hmem2) =
          (ln, s₂.val + 1) := List.getElem_idxOf _
      have hpair : (ln, s₁.val + 1) = (ln, s₂.val + 1) := by
        rw [← hget1, ← hget2]; congr 1; exact congrArg Fin.val h
      exact Fin.ext (by have := congrArg Prod.snd hpair; omega)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hb2 := g4dS123Blocks_snd_mem u
      have hs3 : (g4dS123Blocks.getD u.val (0, 1)).2 - 1 < 3 := g4dS123Blocks_snd_lt u.val u.isLt
      have hu15 : u.val < g4dS123Blocks.length := u.isLt
      have hgetu : g4dS123Blocks.getD u.val (0, 1) = g4dS123Blocks[u.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu15]; rfl
      refine ⟨⟨(g4dS123Blocks.getD u.val (0, 1)).2 - 1, hs3⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hpair : (ln, (g4dS123Blocks.getD u.val (0, 1)).2 - 1 + 1) = g4dS123Blocks[u.val] := by
          rw [← hgetu]; apply Prod.ext; exact hu.symm; rcases hb2 with h | h | h <;> omega
        rw [hpair]; exact List.getElem_mem hu15
      · apply Fin.ext
        have hnodup : g4dS123Blocks.Nodup := by decide
        have hpair : (ln, (g4dS123Blocks.getD u.val (0, 1)).2 - 1 + 1) = g4dS123Blocks[u.val] := by
          rw [← hgetu]; apply Prod.ext; exact hu.symm; rcases hb2 with h | h | h <;> omega
        dsimp only
        rw [hpair, List.Nodup.idxOf_getElem hnodup u.val hu15]
    · intro s hs
      have hmem := (Finset.mem_filter.mp hs).2
      have hget : g4dS123Blocks.getD (g4dS123Blocks.idxOf (ln, s.val + 1)) (0, 1) = (ln, s.val + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem)]
        simp [List.getElem_idxOf]
      simp only [hget, Nat.add_sub_cancel, Fin.eta]
  · intro s _ hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hzero s q hs

private theorem g4d_coeff_zero_inactive (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (j : Fin 1080) (s : Fin 3) (q : Fin 22)
    (hnot_in : ((semanticCell j).1.val, s.val + 1) ∉ g4dS123Blocks) :
    ((ownMatrix (issuedOf fallback x))⁻¹.mulVec
      (balancedRaw (issuedOf fallback x) 0 (semanticCell j).2)) (eC112 (Sum.inr (s, q))) = 0 := by
  set c := issuedOf fallback x
  set cx : Fin 22 → M31 := fun q' => (Native.circlePower (x.queries q').val).re
  set cy : Fin 22 → M31 := fun q' => (Native.circlePower (x.queries q').val).im
  set lnJ := (semanticCell j).1
  set rowJ := (semanticCell j).2
  set coeffFull := (ownMatrix c)⁻¹.mulVec (balancedRaw c 0 rowJ)
  have hOwn_det : (ownMatrix c).det ≠ 0 := g4b_own_det_ne_zero fallback x hB0 hV1
  have hcoeff_eq : (leftPhi112 cx cy * ownMatrix c).mulVec coeffFull =
      (leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hOwn_det), Matrix.mul_one]
  have hV1_mul : (g4bV1Mat (fun q' => cosetNode (coset4Tuple x.queries q'))).mulVec
      (fun q' => coeffFull (eC112 (Sum.inr (s, q')))) = 0 := by
    funext q'
    have hrow := congrFun hcoeff_eq (eR112 (Sum.inr (s, q')))
    have hLHS : ((leftPhi112 cx cy * ownMatrix c).mulVec coeffFull) (eR112 (Sum.inr (s, q'))) =
        (g4bV1Mat (fun q'' => cosetNode (coset4Tuple x.queries q''))).mulVec
          (fun q'' => coeffFull (eC112 (Sum.inr (s, q'')))) q' := by
      rw [Matrix.mulVec, dotProduct, ← eC112.sum_comp, Fintype.sum_sum_type]
      have hL0 : ∑ p : Fin 46, (leftPhi112 cx cy * ownMatrix c) (eR112 (Sum.inr (s, q'))) (eC112 (Sum.inl p)) *
          coeffFull (eC112 (Sum.inl p)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [g4b_leftPhi112_own_inr_inl fallback x s q' p, zero_mul]
      rw [hL0, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun q'' _ => ?_
        rw [g4b_leftPhi112_own_inr_inr fallback x s q' s q'']; simp
      · intro s' _ hsne; refine Finset.sum_eq_zero fun q'' _ => ?_
        rw [g4b_leftPhi112_own_inr_inr fallback x s q' s' q'']; simp [hsne]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    have hRHS : ((leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ)) (eR112 (Sum.inr (s, q'))) = 0 := by
      have hact := List.all_eq_true.mp semCell_block_active_check j.val (List.mem_range.mpr j.isLt)
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hact
      have hs_ne : invTauNat rowJ.val % 4 ≠ s.val + 1 := by
        intro heq
        rcases hact.2 with h0 | hmem
        · change invTauNat rowJ.val % 4 = 0 at h0; omega
        · exact hnot_in (heq ▸ List.contains_iff_mem.mp hmem)
      have hmv : (leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ) (eR112 (Sum.inr (s, q'))) =
          (leftPhi112 cx cy * Matrix.of fun a (_ : Fin 112) => balancedRaw c 0 rowJ a)
            ⟨24 + 4 * q'.val + (s.val + 1), by omega⟩ 0 := by
        simp [eR112, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmv, show (⟨24 + 4 * q'.val + (s.val + 1), by omega⟩ : Fin 112) =
          ⟨24 + 4 * q'.val + (⟨s.val + 1, by omega⟩ : Fin 4).val, by omega⟩ from rfl,
        leftPhi112_mul_query]
      have htau := tau_invTauNat rowJ
      have hr1 := phi112_raw_query_entry fallback x q' ⟨s.val + 1, by omega⟩ rowJ
        (invTauNat rowJ.val / 4) ⟨invTauNat rowJ.val % 4, by omega⟩ (by omega)
        (by rw [show 4 * (invTauNat rowJ.val / 4) + (⟨invTauNat rowJ.val % 4, by omega⟩ : Fin 4).val = invTauNat rowJ.val by dsimp; omega]; exact htau.2)
      have hr0 := phi112_raw_query_entry fallback x q' ⟨s.val + 1, by omega⟩ 0 0 0 (by decide) (by decide)
      have hne1 : (⟨invTauNat rowJ.val % 4, by omega⟩ : Fin 4) ≠ ⟨s.val + 1, by omega⟩ :=
        fun h => hs_ne (congrArg Fin.val h)
      have hne0 : (0 : Fin 4) ≠ ⟨s.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne1, hne0, ↓reduceIte] at hr1 hr0
      simp only [Matrix.of_apply, balancedRaw]
      split_ifs
      · change PTOP.ProtocolRecords.phi (cx q') (cy q')
          (fun t : Fin 4 => raw c rowJ ⟨24 + 4 * q'.val + t.val, by omega⟩ -
            raw c 0 ⟨24 + 4 * q'.val + t.val, by omega⟩) ⟨s.val + 1, by omega⟩ = 0
        have hsub : ∀ f g : Fin 4 → M31,
            PTOP.ProtocolRecords.phi (cx q') (cy q') (fun t => f t - g t) ⟨s.val + 1, by omega⟩ =
            PTOP.ProtocolRecords.phi (cx q') (cy q') f ⟨s.val + 1, by omega⟩ -
            PTOP.ProtocolRecords.phi (cx q') (cy q') g ⟨s.val + 1, by omega⟩ := by
          intro f g; fin_cases s <;> simp [PTOP.ProtocolRecords.phi] <;> ring
        rw [hsub, hr1, hr0, sub_self]
      · exact hr1
    rw [← hLHS, hrow, hRHS]; rfl
  exact congrFun (mulVec_eq_zero_of_det_ne_zero _ hV1 _ hV1_mul) q

private theorem g4d_s123_fin_eq {a b : ℕ} {ha : a < 15} {hb : b < 22} {u : Fin 15} {q : Fin 22}
    (h1 : a = u.val) (h2 : b = q.val) :
    ((⟨(g4dS123Blocks.getD a (0, 1)).2 - 1, g4dS123Blocks_snd_lt a ha⟩ : Fin 3), (⟨b, hb⟩ : Fin 22)) =
      (⟨(g4dS123Blocks.getD u.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u.val u.isLt⟩, q) := by
  rcases u with ⟨uv, huv⟩; rcases q with ⟨qv, hqv⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private theorem g4dColRow_s123_aux (s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 3) (hs3 : s - 1 < 3) (q : Fin 22) :
    ownRows ⟨(if s = 1 then g4bS1Idx else if s = 2 then g4bS2Idx else g4bS3Idx).getD q.val 0 % 112,
      Nat.mod_lt _ (by decide)⟩ = ownRows (eC112 (Sum.inr (⟨s - 1, hs3⟩, q))) := by
  rcases hs with rfl | rfl | rfl <;> rfl

private theorem g4dColRow_mid (k : Fin 744) (hk : ¬ k.val < 414) :
    g4dColRow ⟨k.val, by omega⟩ =
      ownRows (eC112 (Sum.inr (⟨(g4dS123Blocks.getD ((k.val - 414) / 22) (0, 1)).2 - 1,
        g4dS123Blocks_snd_lt _ (by omega)⟩, ⟨(k.val - 414) % 22, by omega⟩))) := by
  have hdiv : (k.val - 414) / 22 < 15 := by omega
  have hb_s := g4dS123Blocks_snd_mem ⟨(k.val - 414) / 22, hdiv⟩
  dsimp only at hb_s
  unfold g4dColRow
  rw [dite_eq_right hk, dite_eq_left k.isLt]
  exact g4dColRow_s123_aux (g4dS123Blocks.getD ((k.val - 414) / 22) (0, 1)).2 hb_s _ ⟨(k.val - 414) % 22, by omega⟩

private theorem g4dSchurMatRaw_mid_apply (fallback : QM31 × QM31) (x : AttemptChallenge)
    (u : Fin 15) (q : Fin 22) (j : Fin 1824) :
    g4dSchurMatRaw fallback x (Fin.castAdd 1080 ⟨414 + 22 * u.val + q.val, by omega⟩) j =
      if (g4dS123Blocks.getD u.val (0, 1)).1 = (g4dColLane j).val then
        ((leftPhi112 (fun q' => (Native.circlePower (x.queries q').val).re)
            (fun q' => (Native.circlePower (x.queries q').val).im)).mulVec
          (balancedRaw (issuedOf fallback x) 0 (g4dColRow j)))
          (eR112 (Sum.inr (⟨(g4dS123Blocks.getD u.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u.val u.isLt⟩, q)))
      else 0 := by
  have hu := u.isLt; have hq := q.isLt
  unfold g4dSchurMatRaw
  rw [Matrix.of_apply, dite_eq_right (by simp only [Fin.val_castAdd]; omega),
      dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
  have hdiv : ((Fin.castAdd 1080 (⟨414 + 22 * u.val + q.val, by omega⟩ : Fin 744)).val - 414) / 22 = u.val := by
    simp only [Fin.val_castAdd]; omega
  have hmod : ((Fin.castAdd 1080 (⟨414 + 22 * u.val + q.val, by omega⟩ : Fin 744)).val - 414) % 22 = q.val := by
    simp only [Fin.val_castAdd]; omega
  dsimp only
  have hfin := g4d_s123_fin_eq (ha := by simp only [Fin.val_castAdd]; omega)
    (hb := by simp only [Fin.val_castAdd]; omega) hdiv hmod
  rw [hfin]
  have hfst : (g4dS123Blocks.getD (((Fin.castAdd 1080 (⟨414 + 22 * u.val + q.val, by omega⟩ : Fin 744)).val - 414) / 22) (0, 1)).1 =
      (g4dS123Blocks.getD u.val (0, 1)).1 := by rw [hdiv]
  rw [hfst]

private theorem g4d_DownBlk_det_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0) :
    (g4dDownBlk fallback x).det ≠ 0 := by
  set c := issuedOf fallback x
  set cx : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).re
  set cy : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).im
  rw [← Matrix.det_submatrix_equiv_self g4dE744 (g4dDownBlk fallback x)]
  let Dblk := (g4dDownBlk fallback x).submatrix g4dE744 g4dE744
  have hlow0 : ∀ (a : Fin 22 × Fin 15) (b : Fin 46 × Fin 9), Dblk (Sum.inr a) (Sum.inl b) = 0 := by
    rintro ⟨q, u⟩ ⟨p, ln⟩
    have hq := q.isLt; have hu := u.isLt; have hp := p.isLt; have hln := ln.isLt
    change g4dSchurMatRaw fallback x (Fin.castAdd 1080 ⟨414 + 22 * u.val + q.val, by omega⟩)
        (Fin.castAdd 1080 ⟨46 * ln.val + p.val, by omega⟩) = 0
    simp only [g4dSchurMatRaw, Matrix.of_apply, Fin.val_castAdd]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    split_ifs with hmatch
    · have hcol_row : g4dColRow (Fin.castAdd 1080 ⟨46 * ln.val + p.val, by omega⟩) =
          ownRows (eC112 (Sum.inl p)) := by
        unfold g4dColRow eC112 g4bColOfBlock
        simp only [Fin.val_castAdd, show 46 * ln.val + p.val < 414 by omega, ↓reduceDIte,
          show (46 * ln.val + p.val) % 46 = p.val by omega]
        rfl
      rw [hcol_row]
      have hch0 : invTauNat (ownRows (eC112 (Sum.inl p))).val % 4 = 0 := by
        have hchk := ownBlock_channel_check
        simp only [Bool.and_eq_true] at hchk
        exact beq_iff_eq.mp (List.all_eq_true.mp hchk.1.1.1 p.val (List.mem_range.mpr p.isLt))
      have hdiv : (414 + 22 * u.val + q.val - 414) / 22 = u.val := by omega
      have hb2 := g4dS123Blocks_snd_mem u
      set sVal := (g4dS123Blocks.getD u.val (0, 1)).2
      have hs_pos : 1 ≤ sVal ∧ sVal ≤ 3 := by rcases hb2 with h | h | h <;> omega
      have heR : eR112 (Sum.inr (⟨(g4dS123Blocks.getD ((414 + 22 * u.val + q.val - 414) / 22) (0, 1)).2 - 1, g4dS123Blocks_snd_lt _ (by omega)⟩,
          ⟨(414 + 22 * u.val + q.val - 414) % 22, by omega⟩)) =
          ⟨24 + 4 * q.val + sVal, by omega⟩ := by
        apply Fin.ext; simp only [eR112, hdiv]; dsimp; omega
      rw [heR]
      have hmv : (leftPhi112 cx cy).mulVec (balancedRaw c 0 (ownRows (eC112 (Sum.inl p)))) ⟨24 + 4 * q.val + sVal, by omega⟩ =
          (leftPhi112 cx cy * Matrix.of fun a (_ : Fin 112) => balancedRaw c 0 (ownRows (eC112 (Sum.inl p))) a)
            ⟨24 + 4 * q.val + sVal, by omega⟩ 0 := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmv, show (⟨24 + 4 * q.val + sVal, by omega⟩ : Fin 112) =
          ⟨24 + 4 * q.val + (⟨sVal, by omega⟩ : Fin 4).val, by omega⟩ from rfl, leftPhi112_mul_query]
      have htau := tau_invTauNat (ownRows (eC112 (Sum.inl p)))
      have hr1 := phi112_raw_query_entry fallback x q ⟨sVal, by omega⟩ (ownRows (eC112 (Sum.inl p)))
        (invTauNat (ownRows (eC112 (Sum.inl p))).val / 4) 0 (by omega)
        (by rw [Fin.val_zero, show 4 * (invTauNat (ownRows (eC112 (Sum.inl p))).val / 4) + 0 = invTauNat (ownRows (eC112 (Sum.inl p))).val by omega]; exact htau.2)
      have hr0 := phi112_raw_query_entry fallback x q ⟨sVal, by omega⟩ 0 0 0 (by decide) (by decide)
      have hne0 : (0 : Fin 4) ≠ ⟨sVal, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne0, ↓reduceIte] at hr1 hr0
      simp only [Matrix.of_apply, balancedRaw]
      split_ifs
      · change PTOP.ProtocolRecords.phi (cx q) (cy q)
          (fun t : Fin 4 => raw c (ownRows (eC112 (Sum.inl p))) ⟨24 + 4 * q.val + t.val, by omega⟩ -
            raw c 0 ⟨24 + 4 * q.val + t.val, by omega⟩) ⟨sVal, by omega⟩ = 0
        have hsub : ∀ f g : Fin 4 → M31,
            PTOP.ProtocolRecords.phi (cx q) (cy q) (fun t => f t - g t) ⟨sVal, by omega⟩ =
            PTOP.ProtocolRecords.phi (cx q) (cy q) f ⟨sVal, by omega⟩ -
            PTOP.ProtocolRecords.phi (cx q) (cy q) g ⟨sVal, by omega⟩ := by
          intro f g
          rcases hb2 with hs | hs | hs <;> simp [sVal, hs, PTOP.ProtocolRecords.phi] <;> ring
        rw [hsub, hr1, hr0, sub_self]
      · exact hr1
    · rfl
  have hblk_eq : Dblk = Matrix.fromBlocks
      (fun a b => Dblk (Sum.inl a) (Sum.inl b))
      (fun a b => Dblk (Sum.inl a) (Sum.inr b))
      0
      (fun a b => Dblk (Sum.inr a) (Sum.inr b)) := by
    ext a b; rcases a with a | a <;> rcases b with b | b
    · rfl
    · rfl
    · exact hlow0 a b
    · rfl
  change Dblk.det ≠ 0
  rw [hblk_eq]
  erw [Matrix.det_fromBlocks_zero₂₁]
  have hTL : (Matrix.of fun (a b : Fin 46 × Fin 9) => Dblk (Sum.inl a) (Sum.inl b)).det ≠ 0 := by
    have hEq : (Matrix.of fun (a b : Fin 46 × Fin 9) => Dblk (Sum.inl a) (Sum.inl b)) =
        Matrix.blockDiagonal (fun _ : Fin 9 => g4bB0Mat fallback x) := by
      ext ⟨r1, ln1⟩ ⟨r2, ln2⟩
      change g4dSchurMatRaw fallback x (Fin.castAdd 1080 ⟨46 * ln1.val + r1.val, by omega⟩)
          (Fin.castAdd 1080 ⟨46 * ln2.val + r2.val, by omega⟩) =
        Matrix.blockDiagonal (fun _ : Fin 9 => g4bB0Mat fallback x) (r1, ln1) (r2, ln2)
      simp only [Matrix.blockDiagonal_apply, g4dSchurMatRaw, Matrix.of_apply, Fin.val_castAdd]
      have hr1 := r1.isLt; have hr2 := r2.isLt; have hln1 := ln1.isLt; have hln2 := ln2.isLt
      rw [dite_eq_left (by omega)]
      have hdiv1 : (46 * ln1.val + r1.val) / 46 = ln1.val := by omega
      have hmod1 : (46 * ln1.val + r1.val) % 46 = r1.val := by omega
      have hcl : (g4dColLane (Fin.castAdd 1080 ⟨46 * ln2.val + r2.val, by omega⟩)).val = ln2.val := by
        unfold g4dColLane; rw [dite_eq_left (by simp only [Fin.val_castAdd]; omega)]; simp only [Fin.val_castAdd]; omega
      have hcr : g4dColRow (Fin.castAdd 1080 ⟨46 * ln2.val + r2.val, by omega⟩) = ownRows (eC112 (Sum.inl r2)) := by
        unfold g4dColRow eC112 g4bColOfBlock
        simp only [Fin.val_castAdd, show 46 * ln2.val + r2.val < 414 by omega, ↓reduceDIte,
          show (46 * ln2.val + r2.val) % 46 = r2.val by omega]; rfl
      rw [hdiv1, hcl]
      by_cases hln : ln1 = ln2
      · subst hln
        simp only [↓reduceIte, hcr]
        have hr1fin : (⟨(46 * ln1.val + r1.val) % 46, by omega⟩ : Fin 46) = r1 := Fin.ext hmod1
        rw [hr1fin]
        have hB0eq := g4b_leftPhi112_own_inl_inl fallback x r1 r2
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix] using hB0eq
      · have hne : ln1.val ≠ ln2.val := fun h => hln (Fin.ext h)
        rw [ite_eq_right hne, ite_eq_right hln]
    change (Matrix.of fun (a b : Fin 46 × Fin 9) => Dblk (Sum.inl a) (Sum.inl b)).det ≠ 0
    rw [hEq, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]
    exact pow_ne_zero 9 hB0
  have hBR : (Matrix.of fun (a b : Fin 22 × Fin 15) => Dblk (Sum.inr a) (Sum.inr b)).det ≠ 0 := by
    have hEq : (Matrix.of fun (a b : Fin 22 × Fin 15) => Dblk (Sum.inr a) (Sum.inr b)) =
        Matrix.blockDiagonal (fun _ : Fin 15 => g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))) := by
      ext ⟨q1, u1⟩ ⟨q2, u2⟩
      change g4dSchurMatRaw fallback x (Fin.castAdd 1080 ⟨414 + 22 * u1.val + q1.val, by omega⟩)
          (Fin.castAdd 1080 ⟨414 + 22 * u2.val + q2.val, by omega⟩) =
        Matrix.blockDiagonal (fun _ : Fin 15 => g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))) (q1, u1) (q2, u2)
      rw [g4dSchurMatRaw_mid_apply, Matrix.blockDiagonal_apply]
      have hq1 := q1.isLt; have hq2 := q2.isLt; have hu1 := u1.isLt; have hu2 := u2.isLt
      have hdiv2 : (414 + 22 * u2.val + q2.val - 414) / 22 = u2.val := by clear *- hq2 hu2; omega
      have hmod2 : (414 + 22 * u2.val + q2.val - 414) % 22 = q2.val := by clear *- hq2 hu2; omega
      have hcl2 : (g4dColLane (Fin.castAdd 1080 ⟨414 + 22 * u2.val + q2.val, by omega⟩)).val = (g4dS123Blocks.getD u2.val (0, 1)).1 := by
        unfold g4dColLane
        simp only [Fin.val_castAdd, show ¬ (414 + 22 * u2.val + q2.val < 414) by omega,
          show 414 + 22 * u2.val + q2.val < 744 by omega, ↓reduceDIte, hdiv2]
        exact Nat.mod_eq_of_lt (g4dS123Blocks_fst_lt10 u2)
      have hb1_s := g4dS123Blocks_snd_mem u1
      have hb2_s := g4dS123Blocks_snd_mem u2
      have hcr2 : g4dColRow (Fin.castAdd 1080 ⟨414 + 22 * u2.val + q2.val, by omega⟩) =
          ownRows (eC112 (Sum.inr (⟨(g4dS123Blocks.getD u2.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u2.val u2.isLt⟩, q2))) := by
        have hca : Fin.castAdd 1080 (⟨414 + 22 * u2.val + q2.val, by omega⟩ : Fin 744) =
            ⟨414 + 22 * u2.val + q2.val, by omega⟩ := Fin.ext (Fin.val_castAdd _ _)
        rw [hca, g4dColRow_mid ⟨414 + 22 * u2.val + q2.val, by omega⟩ (by dsimp; omega)]
        have hfin := g4d_s123_fin_eq (ha := by clear *- hq2 hu2; omega) (hb := by clear *- hq2 hu2; omega) hdiv2 hmod2
        rw [hfin]
      rw [hcl2, hcr2]
      by_cases hu : u1 = u2
      · subst hu
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hV1eq := g4b_leftPhi112_own_inr_inr fallback x
          ⟨(g4dS123Blocks.getD u1.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u1.val u1.isLt⟩ q1
          ⟨(g4dS123Blocks.getD u1.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u1.val u1.isLt⟩ q2
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix] using hV1eq
      · rw [ite_eq_right hu]
        by_cases hln : (g4dS123Blocks.getD u1.val (0, 1)).1 = (g4dS123Blocks.getD u2.val (0, 1)).1
        · rw [ite_eq_left hln]
          have hsne : (⟨(g4dS123Blocks.getD u1.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u1.val u1.isLt⟩ : Fin 3) ≠
              ⟨(g4dS123Blocks.getD u2.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u2.val u2.isLt⟩ := by
            intro hs_eq
            apply hu
            have hpair : g4dS123Blocks.getD u1.val (0, 1) = g4dS123Blocks.getD u2.val (0, 1) := by
              have hv := congrArg Fin.val hs_eq; dsimp at hv
              exact Prod.ext hln (by rcases hb1_s with h1 | h1 | h1 <;> rcases hb2_s with h2 | h2 | h2 <;> omega)
            have hinj : ∀ a b : Fin 15, g4dS123Blocks.getD a.val (0, 1) = g4dS123Blocks.getD b.val (0, 1) → a = b := by
              decide
            exact hinj u1 u2 hpair
          have hV1eq := g4b_leftPhi112_own_inr_inr fallback x
            ⟨(g4dS123Blocks.getD u1.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u1.val u1.isLt⟩ q1
            ⟨(g4dS123Blocks.getD u2.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u2.val u2.isLt⟩ q2
          rw [ite_eq_right (Ne.symm hsne)] at hV1eq
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix] using hV1eq
        · rw [ite_eq_right hln]
    change (Matrix.of fun (a b : Fin 22 × Fin 15) => Dblk (Sum.inr a) (Sum.inr b)).det ≠ 0
    rw [hEq, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]
    exact pow_ne_zero 15 hV1
  exact mul_ne_zero hTL hBR

private noncomputable def g4dV744 (fallback : QM31 × QM31) (x : AttemptChallenge) (j : Fin 1080) :
    Fin 744 → M31 := fun i744 =>
  let (lnJ, rowJ) := semanticCell j
  let coeffFull := (ownMatrix (issuedOf fallback x))⁻¹.mulVec (balancedRaw (issuedOf fallback x) 0 rowJ)
  if h1 : i744.val < 414 then
    if i744.val / 46 = lnJ.val then coeffFull (eC112 (Sum.inl ⟨i744.val % 46, by omega⟩)) else 0
  else
    let b := g4dS123Blocks.getD ((i744.val - 414) / 22) (0, 1)
    if b.1 = lnJ.val then
      coeffFull (eC112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt _ (by omega)⟩, ⟨(i744.val - 414) % 22, by omega⟩)))
    else 0

private theorem g4d_sum744_eq (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (j : Fin 1080) (f : Fin 112 → M31) :
    (∑ k744 : Fin 744,
      (if h1 : k744.val < 414 then
        if k744.val / 46 = (semanticCell j).1.val then
          f (eC112 (Sum.inl ⟨k744.val % 46, by omega⟩)) * g4dV744 fallback x j k744
        else 0
       else
        let b := g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)
        if b.1 = (semanticCell j).1.val then
          f (eC112 (Sum.inr (⟨b.2 - 1, g4dS123Blocks_snd_lt _ (by omega)⟩, ⟨(k744.val - 414) % 22, by omega⟩))) *
            g4dV744 fallback x j k744
        else 0)) =
    ∑ i112 : Fin 112, f i112 *
      ((ownMatrix (issuedOf fallback x))⁻¹.mulVec (balancedRaw (issuedOf fallback x) 0 (semanticCell j).2)) i112 := by
  set lnJ := (semanticCell j).1
  have hlnJ9 : lnJ.val < 9 := by
    have hact := List.all_eq_true.mp semCell_block_active_check j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hact; exact hact.1
  rw [← eC112.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [← g4dE744'.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨lnJ.val, hlnJ9⟩ : Fin 9)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hr := r.isLt
      have hlt : (g4dE744' (Sum.inl (⟨lnJ.val, hlnJ9⟩, r))).val < 414 := by dsimp [g4dE744']; omega
      have hdiv : (g4dE744' (Sum.inl (⟨lnJ.val, hlnJ9⟩, r))).val / 46 = lnJ.val := by dsimp [g4dE744']; omega
      have hmod : (⟨(g4dE744' (Sum.inl (⟨lnJ.val, hlnJ9⟩, r))).val % 46, by omega⟩ : Fin 46) = r :=
        Fin.ext (by dsimp [g4dE744']; omega)
      unfold g4dV744; dsimp only
      rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_left hdiv, ite_eq_left hdiv, hmod]
    · intro ln _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr := r.isLt; have hln := ln.isLt
      have hlt : (g4dE744' (Sum.inl (ln, r))).val < 414 := by dsimp [g4dE744']; omega
      have hne' : (g4dE744' (Sum.inl (ln, r))).val / 46 ≠ lnJ.val := by
        dsimp [g4dE744']; intro heq; apply hne; exact Fin.ext (by dsimp only; omega)
      rw [dite_eq_left hlt, ite_eq_right hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Fintype.sum_prod_type]
    rw [← g4d_sum_s123_eq lnJ.val
      (fun s q => f (eC112 (Sum.inr (s, q))) *
        ((ownMatrix (issuedOf fallback x))⁻¹.mulVec (balancedRaw (issuedOf fallback x) 0 (semanticCell j).2)) (eC112 (Sum.inr (s, q))))
      (fun s q hnot => by rw [g4d_coeff_zero_inactive fallback x hB0 hV1 j s q hnot, mul_zero])]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ => ?_
    have hq := q.isLt; have hu := u.isLt
    have hge : ¬ ((g4dE744' (Sum.inr (u, q))).val < 414) := by dsimp [g4dE744']; omega
    have hdiv : ((g4dE744' (Sum.inr (u, q))).val - 414) / 22 = u.val := by dsimp [g4dE744']; omega
    have hqf : (⟨((g4dE744' (Sum.inr (u, q))).val - 414) % 22, by omega⟩ : Fin 22) = q :=
      Fin.ext (by dsimp [g4dE744']; omega)
    unfold g4dV744; dsimp only
    rw [dite_eq_right hge, dite_eq_right hge]
    simp only [hdiv, hqf]
    split_ifs <;> rfl

private theorem g4d_Dv_top (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (j : Fin 1080) (i744 : Fin 744) (hi1 : i744.val < 414) :
    (g4dDownBlk fallback x).mulVec (g4dV744 fallback x j) i744 = g4dBBlk fallback x i744 j := by
  set c := issuedOf fallback x
  set cx : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).re
  set cy : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).im
  set lnJ := (semanticCell j).1
  set rowJ := (semanticCell j).2
  have hOwn_det : (ownMatrix c).det ≠ 0 := g4b_own_det_ne_zero fallback x hB0 hV1
  have hcoeff_eq : (leftPhi112 cx cy * ownMatrix c).mulVec ((ownMatrix c)⁻¹.mulVec (balancedRaw c 0 rowJ)) =
      (leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hOwn_det), Matrix.mul_one]
  rw [Matrix.mulVec, dotProduct]
  have hca : ∀ k744 : Fin 744, Fin.castAdd 1080 k744 = ⟨k744.val, by omega⟩ :=
    fun k => Fin.ext (Fin.val_castAdd _ _)
  simp only [g4dDownBlk, g4dBBlk, g4dSchurMatRaw, Matrix.of_apply,
    hca, g4dColLane_natAdd, g4dColRow_natAdd, dite_eq_left hi1]
  by_cases hlnI : i744.val / 46 = lnJ.val
  · rw [ite_eq_left hlnI]
    have hrow := congrFun hcoeff_eq (eR112 (Sum.inl ⟨i744.val % 46, by omega⟩))
    rw [← hrow, Matrix.mulVec, dotProduct, ← g4d_sum744_eq fallback x hB0 hV1 j]
    refine Finset.sum_congr rfl fun k744 _ => ?_
    by_cases hk1 : k744.val < 414
    · have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = k744.val / 46 := by
        unfold g4dColLane; rw [dite_eq_left hk1]
      have hcr : g4dColRow ⟨k744.val, by omega⟩ = ownRows (eC112 (Sum.inl ⟨k744.val % 46, by omega⟩)) := by
        unfold g4dColRow eC112 g4bColOfBlock; rw [dite_eq_left hk1]; rfl
      rw [dite_eq_left hk1, hcl, hcr, hlnI]
      by_cases hkl : k744.val / 46 = lnJ.val
      · rw [ite_eq_left hkl.symm, ite_eq_left hkl]
        refine congrArg (· * g4dV744 fallback x j k744) ?_
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix, cx, cy, c]
      · rw [ite_eq_right (fun h => hkl h.symm), ite_eq_right hkl, zero_mul]
    · have hdiv : (k744.val - 414) / 22 < 15 := by omega
      have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 := by
        unfold g4dColLane; rw [dite_eq_right hk1, dite_eq_left k744.isLt]
        exact Nat.mod_eq_of_lt (g4dS123Blocks_fst_lt10 ⟨(k744.val - 414) / 22, hdiv⟩)
      rw [dite_eq_right hk1, hcl, g4dColRow_mid k744 hk1, hlnI]
      by_cases hkl : (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 = lnJ.val
      · rw [ite_eq_left hkl.symm, ite_eq_left hkl]
        refine congrArg (· * g4dV744 fallback x j k744) ?_
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix, cx, cy, c]
      · rw [ite_eq_right (fun h => hkl h.symm), ite_eq_right hkl, zero_mul]
  · rw [ite_eq_right hlnI]
    refine Finset.sum_eq_zero fun k744 _ => ?_
    by_cases hk1 : k744.val < 414
    · have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = k744.val / 46 := by
        unfold g4dColLane; rw [dite_eq_left hk1]
      by_cases hkl : k744.val / 46 = lnJ.val
      · rw [hcl, ite_eq_right (by omega), zero_mul]
      · unfold g4dV744; dsimp only; rw [dite_eq_left hk1, ite_eq_right hkl, mul_zero]
    · have hdiv : (k744.val - 414) / 22 < 15 := by omega
      have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 := by
        unfold g4dColLane; rw [dite_eq_right hk1, dite_eq_left k744.isLt]
        exact Nat.mod_eq_of_lt (g4dS123Blocks_fst_lt10 ⟨(k744.val - 414) / 22, hdiv⟩)
      by_cases hkl : (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 = lnJ.val
      · rw [hcl, ite_eq_right (by omega), zero_mul]
      · unfold g4dV744; dsimp only; rw [dite_eq_right hk1, ite_eq_right hkl, mul_zero]

private theorem g4d_Dv_bot (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (j : Fin 1080) (i744 : Fin 744) (hi1 : ¬ i744.val < 414) :
    (g4dDownBlk fallback x).mulVec (g4dV744 fallback x j) i744 = g4dBBlk fallback x i744 j := by
  set c := issuedOf fallback x
  set cx : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).re
  set cy : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).im
  set lnJ := (semanticCell j).1
  set rowJ := (semanticCell j).2
  have hOwn_det : (ownMatrix c).det ≠ 0 := g4b_own_det_ne_zero fallback x hB0 hV1
  have hcoeff_eq : (leftPhi112 cx cy * ownMatrix c).mulVec ((ownMatrix c)⁻¹.mulVec (balancedRaw c 0 rowJ)) =
      (leftPhi112 cx cy).mulVec (balancedRaw c 0 rowJ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hOwn_det), Matrix.mul_one]
  rw [Matrix.mulVec, dotProduct]
  have hca : ∀ k744 : Fin 744, Fin.castAdd 1080 k744 = ⟨k744.val, by omega⟩ :=
    fun k => Fin.ext (Fin.val_castAdd _ _)
  simp only [g4dDownBlk, g4dBBlk, g4dSchurMatRaw, Matrix.of_apply,
    hca, g4dColLane_natAdd, g4dColRow_natAdd, dite_eq_right hi1, dite_eq_left i744.isLt]
  let bI := g4dS123Blocks.getD ((i744.val - 414) / 22) (0, 1)
  by_cases hlnI : bI.1 = lnJ.val
  · rw [ite_eq_left hlnI]
    have hrow := congrFun hcoeff_eq (eR112 (Sum.inr (⟨bI.2 - 1, g4dS123Blocks_snd_lt _ (by omega)⟩, ⟨(i744.val - 414) % 22, by omega⟩)))
    rw [← hrow, Matrix.mulVec, dotProduct, ← g4d_sum744_eq fallback x hB0 hV1 j]
    refine Finset.sum_congr rfl fun k744 _ => ?_
    by_cases hk1 : k744.val < 414
    · have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = k744.val / 46 := by
        unfold g4dColLane; rw [dite_eq_left hk1]
      have hcr : g4dColRow ⟨k744.val, by omega⟩ = ownRows (eC112 (Sum.inl ⟨k744.val % 46, by omega⟩)) := by
        unfold g4dColRow eC112 g4bColOfBlock; rw [dite_eq_left hk1]; rfl
      rw [dite_eq_left hk1, hcl, hcr, hlnI]
      by_cases hkl : k744.val / 46 = lnJ.val
      · rw [ite_eq_left hkl.symm, ite_eq_left hkl]
        refine congrArg (· * g4dV744 fallback x j k744) ?_
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix, cx, cy, c]; rfl
      · rw [ite_eq_right (fun h => hkl h.symm), ite_eq_right hkl, zero_mul]
    · have hdiv : (k744.val - 414) / 22 < 15 := by omega
      have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 := by
        unfold g4dColLane; rw [dite_eq_right hk1, dite_eq_left k744.isLt]
        exact Nat.mod_eq_of_lt (g4dS123Blocks_fst_lt10 ⟨(k744.val - 414) / 22, hdiv⟩)
      rw [dite_eq_right hk1, hcl, g4dColRow_mid k744 hk1, hlnI]
      by_cases hkl : (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 = lnJ.val
      · rw [ite_eq_left hkl.symm, ite_eq_left hkl]
        refine congrArg (· * g4dV744 fallback x j k744) ?_
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, ownMatrix, cx, cy, c]; rfl
      · rw [ite_eq_right (fun h => hkl h.symm), ite_eq_right hkl, zero_mul]
  · rw [ite_eq_right hlnI]
    refine Finset.sum_eq_zero fun k744 _ => ?_
    by_cases hk1 : k744.val < 414
    · have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = k744.val / 46 := by
        unfold g4dColLane; rw [dite_eq_left hk1]
      by_cases hkl : k744.val / 46 = lnJ.val
      · rw [hcl, ite_eq_right (by dsimp only [bI] at hlnI; omega), zero_mul]
      · unfold g4dV744; dsimp only; rw [dite_eq_left hk1, ite_eq_right hkl, mul_zero]
    · have hdiv : (k744.val - 414) / 22 < 15 := by omega
      have hcl : (g4dColLane ⟨k744.val, by omega⟩).val = (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 := by
        unfold g4dColLane; rw [dite_eq_right hk1, dite_eq_left k744.isLt]
        exact Nat.mod_eq_of_lt (g4dS123Blocks_fst_lt10 ⟨(k744.val - 414) / 22, hdiv⟩)
      by_cases hkl : (g4dS123Blocks.getD ((k744.val - 414) / 22) (0, 1)).1 = lnJ.val
      · rw [hcl, ite_eq_right (by dsimp only [bI] at hlnI; omega), zero_mul]
      · unfold g4dV744; dsimp only; rw [dite_eq_right hk1, ite_eq_right hkl, mul_zero]

private theorem matrix_mul_col_eq_mulVec {m n k : Type*} [Fintype n] {R : Type*} [Semiring R]
    (A : Matrix m n R) (B : Matrix n k R) (j : k) :
    (A * B).col j = A.mulVec (B.col j) := by
  funext i; rfl

private theorem g4d_schur_col_eq (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (j : Fin 1080) :
    ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x).col j = g4dV744 fallback x j := by
  have hDown_unit : IsUnit (g4dDownBlk fallback x).det :=
    isUnit_iff_ne_zero.mpr (g4d_DownBlk_det_ne_zero fallback x hB0 hV1)
  have hDv : (g4dDownBlk fallback x).mulVec (g4dV744 fallback x j) = (g4dBBlk fallback x).col j := by
    funext i744
    rw [Matrix.col_apply]
    by_cases hi1 : i744.val < 414
    · exact g4d_Dv_top fallback x hB0 hV1 j i744 hi1
    · exact g4d_Dv_bot fallback x hB0 hV1 j i744 hi1
  have hinv_eq := congrArg ((g4dDownBlk fallback x)⁻¹.mulVec) hDv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDown_unit, Matrix.one_mulVec] at hinv_eq
  rw [matrix_mul_col_eq_mulVec, ← hinv_eq]

private theorem g4d_schur_minor_eq (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0) :
    g4dYBlk fallback x - g4dCBlk fallback x * (g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x =
      Matrix.of fun (coord j : Fin 1080) => semanticResidual (issuedOf fallback x) j ⟨coord.val, by omega⟩ := by
  set c := issuedOf fallback x
  ext coord j
  rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.of_apply]
  set lnJ := (semanticCell j).1
  set rowJ := (semanticCell j).2
  have hY : g4dYBlk fallback x coord j = compensated c lnJ rowJ ⟨coord.val, by omega⟩ := by
    unfold g4dYBlk g4dSchurMatRaw
    simp only [Matrix.of_apply, Fin.val_natAdd, show ¬ (744 + coord.val < 414) by omega,
      show ¬ (744 + coord.val < 744) by omega, ↓reduceDIte, g4dColLane_natAdd, g4dColRow_natAdd]
    have hsub : (⟨744 + coord.val - 744, by omega⟩ : Fin 1084) = ⟨coord.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hsub]
  rw [hY]
  unfold semanticResidual
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg (compensated c lnJ rowJ ⟨coord.val, by omega⟩ - ·) ?_
  have hcolj := g4d_schur_col_eq fallback x hB0 hV1 j
  have hlnJ9 : lnJ.val < 9 := by
    have hact := List.all_eq_true.mp semCell_block_active_check j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hact; exact hact.1
  rw [← g4dE744'.sum_comp, Fintype.sum_sum_type, ← eC112.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨lnJ.val, hlnJ9⟩ : Fin 9)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hr := r.isLt
      have hcol_k : ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x) ⟨46 * lnJ.val + r.val, by omega⟩ j =
          ((ownMatrix c)⁻¹.mulVec (balancedRaw c 0 rowJ)) (eC112 (Sum.inl r)) := by
        have h := congrFun hcolj ⟨46 * lnJ.val + r.val, by omega⟩
        rw [Matrix.col_apply] at h
        rw [h]; unfold g4dV744; dsimp only
        rw [dite_eq_left (by omega), ite_eq_left (by omega)]
        have hrfin : (⟨(46 * lnJ.val + r.val) % 46, by omega⟩ : Fin 46) = r := Fin.ext (by dsimp; omega)
        rw [hrfin]
      change g4dCBlk fallback x coord ⟨46 * lnJ.val + r.val, by omega⟩ *
          ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x) ⟨46 * lnJ.val + r.val, by omega⟩ j = _
      rw [hcol_k, mul_comm]
      refine congrArg (_ * ·) ?_
      unfold g4dCBlk g4dSchurMatRaw
      simp only [Matrix.of_apply, Fin.val_natAdd, show ¬ (744 + coord.val < 414) by omega,
        show ¬ (744 + coord.val < 744) by omega, ↓reduceDIte]
      have hcl : g4dColLane (Fin.castAdd 1080 ⟨46 * lnJ.val + r.val, by omega⟩) = lnJ := by
        unfold g4dColLane; rw [dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
        exact Fin.ext (by simp only [Fin.val_castAdd]; omega)
      have hcr : g4dColRow (Fin.castAdd 1080 ⟨46 * lnJ.val + r.val, by omega⟩) = ownRows (eC112 (Sum.inl r)) := by
        unfold g4dColRow eC112 g4bColOfBlock
        simp only [Fin.val_castAdd, show 46 * lnJ.val + r.val < 414 by omega, ↓reduceDIte,
          show (46 * lnJ.val + r.val) % 46 = r.val by omega]; rfl
      have hsub : (⟨744 + coord.val - 744, by omega⟩ : Fin 1084) = ⟨coord.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hcl, hcr, hsub]
    · intro ln _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr := r.isLt; have hln := ln.isLt
      have hne' : ln.val ≠ lnJ.val := fun h => hne (Fin.ext h)
      have hcol_k : ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x) ⟨46 * ln.val + r.val, by omega⟩ j = 0 := by
        have h := congrFun hcolj ⟨46 * ln.val + r.val, by omega⟩
        rw [Matrix.col_apply] at h
        rw [h]; unfold g4dV744; dsimp only
        rw [dite_eq_left (by omega), ite_eq_right (by omega)]
      change g4dCBlk fallback x coord ⟨46 * ln.val + r.val, by omega⟩ *
          ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x) ⟨46 * ln.val + r.val, by omega⟩ j = 0
      rw [hcol_k, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [← g4d_sum_s123_eq lnJ.val
      (fun s q => ((ownMatrix c)⁻¹.mulVec (balancedRaw c 0 rowJ)) (eC112 (Sum.inr (s, q))) *
        compensated c lnJ (ownRows (eC112 (Sum.inr (s, q)))) ⟨coord.val, by omega⟩)
      (fun s q hnot => by dsimp only [c, rowJ]; rw [g4d_coeff_zero_inactive fallback x hB0 hV1 j s q hnot, zero_mul])]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ => ?_
    have hu := u.isLt; have hq := q.isLt
    have hcol_k : ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x) ⟨414 + 22 * u.val + q.val, by omega⟩ j =
        if (g4dS123Blocks.getD u.val (0, 1)).1 = lnJ.val then
          ((ownMatrix c)⁻¹.mulVec (balancedRaw c 0 rowJ))
            (eC112 (Sum.inr (⟨(g4dS123Blocks.getD u.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u.val u.isLt⟩, q)))
        else 0 := by
      have h := congrFun hcolj ⟨414 + 22 * u.val + q.val, by omega⟩
      rw [Matrix.col_apply] at h
      rw [h]; unfold g4dV744; dsimp only
      rw [dite_eq_right (by omega)]
      have hdiv : (414 + 22 * u.val + q.val - 414) / 22 = u.val := by omega
      have hmod : (414 + 22 * u.val + q.val - 414) % 22 = q.val := by omega
      have hfin := g4d_s123_fin_eq (ha := by clear *- hu hq; omega) (hb := by clear *- hu hq; omega) hdiv hmod
      rw [hfin]
      have hfst : (g4dS123Blocks.getD ((414 + 22 * u.val + q.val - 414) / 22) (0, 1)).1 =
          (g4dS123Blocks.getD u.val (0, 1)).1 := by rw [hdiv]
      rw [hfst]
    change g4dCBlk fallback x coord ⟨414 + 22 * u.val + q.val, by omega⟩ *
        ((g4dDownBlk fallback x)⁻¹ * g4dBBlk fallback x) ⟨414 + 22 * u.val + q.val, by omega⟩ j = _
    rw [hcol_k]
    by_cases hln : (g4dS123Blocks.getD u.val (0, 1)).1 = lnJ.val
    · rw [ite_eq_left hln, ite_eq_left hln, mul_comm]
      refine congrArg (_ * ·) ?_
      unfold g4dCBlk g4dSchurMatRaw
      simp only [Matrix.of_apply, Fin.val_natAdd, show ¬ (744 + coord.val < 414) by omega,
        show ¬ (744 + coord.val < 744) by omega, ↓reduceDIte]
      have hcl : g4dColLane (Fin.castAdd 1080 ⟨414 + 22 * u.val + q.val, by omega⟩) = lnJ := by
        unfold g4dColLane
        simp only [Fin.val_castAdd, show ¬ (414 + 22 * u.val + q.val < 414) by omega,
          show 414 + 22 * u.val + q.val < 744 by omega, ↓reduceDIte,
          show (414 + 22 * u.val + q.val - 414) / 22 = u.val by omega]
        exact Fin.ext (by dsimp only; rw [hln]; exact Nat.mod_eq_of_lt lnJ.isLt)
      have hcr : g4dColRow (Fin.castAdd 1080 ⟨414 + 22 * u.val + q.val, by omega⟩) =
          ownRows (eC112 (Sum.inr (⟨(g4dS123Blocks.getD u.val (0, 1)).2 - 1, g4dS123Blocks_snd_lt u.val u.isLt⟩, q))) := by
        have hca : Fin.castAdd 1080 (⟨414 + 22 * u.val + q.val, by omega⟩ : Fin 744) =
            ⟨414 + 22 * u.val + q.val, by omega⟩ := Fin.ext (Fin.val_castAdd _ _)
        rw [hca, g4dColRow_mid ⟨414 + 22 * u.val + q.val, by omega⟩ (by dsimp; omega)]
        have hdiv : (414 + 22 * u.val + q.val - 414) / 22 = u.val := by omega
        have hmod : (414 + 22 * u.val + q.val - 414) % 22 = q.val := by omega
        dsimp only
        have hfin := g4d_s123_fin_eq (ha := by clear *- hu hq; omega) (hb := by clear *- hu hq; omega) hdiv hmod
        rw [hfin]
      have hsub : (⟨744 + coord.val - 744, by omega⟩ : Fin 1084) = ⟨coord.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hcl, hcr, hsub]
    · rw [ite_eq_right hln, ite_eq_right hln, mul_zero]

/-- Schur-complement factorization: if `B0.det ≠ 0` and `V1.det ≠ 0` (so `ownMatrix` and `D_own` are
invertible), then `g4dSchurMatRaw.det ≠ 0 → G4d (matricesFixed (issuedOf fallback x))`! -/
theorem g4d_of_schurMatRaw_det_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (hSchur : (g4dSchurMatRaw fallback x).det ≠ 0) :
    PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x)) := by
  set c := issuedOf fallback x
  let eSplit : _root_.Equiv (Fin 744 ⊕ Fin 1080) (Fin 1824) := finSumFinEquiv
  have hMblk_det : ((g4dSchurMatRaw fallback x).submatrix eSplit eSplit).det ≠ 0 := by
    rwa [Matrix.det_submatrix_equiv_self]
  have hMblk_eq : (g4dSchurMatRaw fallback x).submatrix eSplit eSplit =
      Matrix.fromBlocks (g4dDownBlk fallback x) (g4dBBlk fallback x)
        (g4dCBlk fallback x) (g4dYBlk fallback x) := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
  have hDown_unit : IsUnit (g4dDownBlk fallback x).det :=
    isUnit_iff_ne_zero.mpr (g4d_DownBlk_det_ne_zero fallback x hB0 hV1)
  have : Invertible (g4dDownBlk fallback x) := Matrix.invertibleOfIsUnitDet _ hDown_unit
  rw [hMblk_eq, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hMblk_det
  have hSchur_ne : (Matrix.of fun (coord j : Fin 1080) => semanticResidual c j ⟨coord.val, by omega⟩).det ≠ 0 := by
    rw [← g4d_schur_minor_eq fallback x hB0 hV1]
    exact right_ne_zero_of_mul hMblk_det
  rw [PTOP.SearchRank.G4d_iff_linear]
  set R : Matrix (Fin 1084) (Fin 1080) M31 := Matrix.of fun r j => (matricesFixed c).residuals j r
  have hinj : Function.Injective R.mulVecLin := by
    intro u w h
    have hsub : R.mulVec (u - w) = 0 := by
      rw [← Matrix.mulVecLin_apply, map_sub, h, sub_self]
    have htop : (Matrix.of fun (coord j : Fin 1080) => semanticResidual c j ⟨coord.val, by omega⟩).mulVec (u - w) = 0 := by
      funext coord
      exact congrFun hsub ⟨coord.val, by omega⟩
    exact sub_eq_zero.mp (mulVec_eq_zero_of_det_ne_zero _ hSchur_ne _ htop)
  have hker : LinearMap.ker R.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrg := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrg
  exact hrg

/-- Complete evaluation-to-`G4d` theorem: if `g4dSchurPoly.det ≠ 0` at `x` (plus `G4b`, `G4c`, and
circle-pole nonvanishing), then `G4d (matricesFixed (issuedOf fallback x))` holds! -/
theorem g4d_of_schurPoly_eval_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (ht1 : 1 + x.t1 ^ 2 ≠ 0)
    (hgd : gammaDet (issuedOf fallback x) ≠ 0)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (hpoly : evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) g4dSchurPoly.det ≠ 0) :
    PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x)) := by
  have hev := g4dSchurPoly_eval_eq_clear_mul fallback x ht0 ht1 hgd
  have hdet_eq : evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) g4dSchurPoly.det =
      (g4dClearLeft ((1 + x.t0 ^ 2) ^ 512) ((1 + x.t1 ^ 2) ^ 512) (gammaDet (issuedOf fallback x))).det *
        (g4dSchurMatRaw fallback x).det := by
    rw [← evalTwoHom56_apply, RingHom.map_det, RingHom.mapMatrix_apply, hev, Matrix.det_mul]
  rw [hdet_eq] at hpoly
  exact g4d_of_schurMatRaw_det_ne_zero fallback x hB0 hV1 (right_ne_zero_of_mul hpoly)

private theorem failFrac_or5_le {α : Type*} [Fintype α] (P1 P2 P3 P4 P5 : α → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] [DecidablePred P4] [DecidablePred P5]
    [DecidablePred (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x)] :
    failFrac (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x) ≤
      failFrac P1 + failFrac P2 + failFrac P3 + failFrac P4 + failFrac P5 := by
  unfold failFrac
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x) ⊆
      Finset.univ.filter P1 ∪ Finset.univ.filter P2 ∪ Finset.univ.filter P3 ∪
        Finset.univ.filter P4 ∪ Finset.univ.filter P5 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    tauto
  have h0 := Finset.card_le_card hsub
  have h1 := Finset.card_union_le (Finset.univ.filter P1 ∪ Finset.univ.filter P2 ∪ Finset.univ.filter P3 ∪ Finset.univ.filter P4) (Finset.univ.filter P5)
  have h2 := Finset.card_union_le (Finset.univ.filter P1 ∪ Finset.univ.filter P2 ∪ Finset.univ.filter P3) (Finset.univ.filter P4)
  have h3 := Finset.card_union_le (Finset.univ.filter P1 ∪ Finset.univ.filter P2) (Finset.univ.filter P3)
  have h4 := Finset.card_union_le (Finset.univ.filter P1) (Finset.univ.filter P2)
  have hcard : (Finset.univ.filter (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x)).card ≤
      (Finset.univ.filter P1).card + (Finset.univ.filter P2).card +
        (Finset.univ.filter P3).card + (Finset.univ.filter P4).card +
        (Finset.univ.filter P5).card := by omega
  exact_mod_cast hcard

/-- Master Guard 5 (`G4d`) reduction: given ONLY the polynomial nonvanishing `g4dSchurPoly.det ≠ 0`,
proves `failFrac (fun x => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ 384 / 1000`! -/
theorem g4d_real_failFrac_of_det_ne_zero (fallback : QM31 × QM31)
    (hne : g4dSchurPoly.det ≠ 0) :
    failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤
      (384 : NNRat) / 1000 := by
  let E_V1 : AttemptChallenge → Prop := fun x =>
    (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det = 0
  let E_B0 : AttemptChallenge → Prop := fun x => (g4bB0Mat fallback x).det = 0
  let E_G4c : AttemptChallenge → Prop := fun x => ¬ PTOP.EndLink.G4c (matricesFixed (issuedOf fallback x))
  let E_t01 : AttemptChallenge → Prop := fun x => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0
  let E_poly : AttemptChallenge → Prop := fun x =>
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec56Of x) g4dSchurPoly.det = 0
  have hsub : ∀ x : AttemptChallenge,
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x)) →
      E_V1 x ∨ E_B0 x ∨ E_G4c x ∨ E_t01 x ∨ E_poly x := by
    intro x hnot
    by_contra hall
    push Not at hall
    rcases hall with ⟨hV1, hB0, hG4c, ht01, hpoly⟩
    dsimp only [E_V1, E_B0, E_G4c, E_t01, E_poly] at hV1 hB0 hG4c ht01 hpoly
    push Not at hG4c ht01
    have ht0 : 1 + x.t0 ^ 2 ≠ 0 := by intro h; apply ht01.1; linear_combination h
    have ht1 : 1 + x.t1 ^ 2 ≠ 0 := by intro h; apply ht01.2; linear_combination h
    have hgd : gammaDet (issuedOf fallback x) ≠ 0 := by
      simpa [PTOP.EndLink.G4c, matricesFixed, PTOP.GuardModel.matrices, PTOP.GuardModel.pair, gammaDet] using hG4c
    exact hnot (g4d_of_schurPoly_eval_ne_zero fallback x ht0 ht1 hgd hB0 hV1 hpoly)
  have hu := failFrac_mono _ _ hsub
  have hu1 := failFrac_or5_le E_V1 E_B0 E_G4c E_t01 E_poly
  have hV1_le : failFrac E_V1 ≤ ((1001 : NNRat) / 1000) * ((546 : NNRat) / 65536) := g4b_v1_real_failFrac_le
  have hB0_le : failFrac E_B0 ≤
      (4 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((1001 : NNRat) / 1000) * ((1008 : NNRat) / 65536 + (8216 : NNRat) / (FieldInstance54.P : NNRat)) :=
    g4b_b0_real_failFrac_le fallback
  have hG4c_le : failFrac E_G4c ≤ (1 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 :=
    le_of_eq (g4c_real_failFrac_eq fallback)
  have ht01_le : failFrac E_t01 ≤ (4 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 :=
    g4a_t01_bad_failFrac_le
  have hpoly_le : failFrac E_poly ≤
      ((1001 : NNRat) / 1000) * (((99526 - 24 * 231 : ℕ) : NNRat) / 262144 + (174600 : NNRat) / (FieldInstance54.P : NNRat)) :=
    van_factor_failFrac_le g4dSchurPoly.det 24 99526 174600 (by decide)
      g4dSchurPoly_van_dvd g4dSchurPoly_totalDegree g4dSchurPoly_coeffDeg hne
  refine (hu.trans hu1).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add hV1_le hB0_le) hG4c_le) ht01_le) hpoly_le).trans ?_
  rw [← NNRat.coe_le_coe]
  push_cast
  norm_num

end AspisG36.G4dPoly
