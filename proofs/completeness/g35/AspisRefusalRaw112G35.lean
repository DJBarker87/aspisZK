import AspisRefusalG4aG34
import AspisRefusalQRingG35

/-! # G35 Shared 112×112 M31 Infrastructure (used by both `G4b` and `traceGuard`)

Provides:
1. `qm31Equiv : QRing M31 ≃+* QM31`, `qEvalM : (Fin 48 → M31) → ChalQPoly →+* QM31`,
   `limbVec48Of : AttemptChallenge → Fin 48 → M31`, and `failFrac_of_queries_chal48`.
2. `phiMatrixM31`, `leftPhi112 : (Fin 22 → M31) → (Fin 22 → M31) → Matrix (Fin 112) (Fin 112) M31`,
   and `phi112_raw_query_entry` reducing `raw` query rows on any physical row `r = tau (4*k + s0)`
   to `if s0 = s then lineBasis k (nativeLineNode (x.queries q)) else 0`.
3. `rawWeight` evaluation lemmas for all 6 kinds (`1..4` via `qEvalM`, and `5..6` via `circleEval`
   for ANY channel `s0 : Fin 4`), plus `linePolyUniZ_eval_qm31`.
4. `QNat` ↔ `QM31` casting lemmas for kernel-checked `Nat` witness certificates. -/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace AspisG35.Raw112

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic AspisG34.RankGeneric AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 1. `QRing M31 ≃+* QM31`, `qEvalM`, and 48-limb challenge equivalence -/

def qm31Equiv : QRing M31 ≃+* QM31 where
  toFun x := ⟨⟨x.a0, x.a1⟩, ⟨x.a2, x.a3⟩⟩
  invFun z := ⟨z.re.re, z.re.im, z.im.re, z.im.im⟩
  left_inv x := by cases x; rfl
  right_inv z := by cases z with | mk r im => cases r; cases im; rfl
  map_mul' x y := by
    have h := qmul4_limb ⟨⟨x.a0, x.a1⟩, ⟨x.a2, x.a3⟩⟩ ⟨⟨y.a0, y.a1⟩, ⟨y.a2, y.a3⟩⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [qmul4, limb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    cases hxy : (⟨⟨x.a0, x.a1⟩, ⟨x.a2, x.a3⟩⟩ * ⟨⟨y.a0, y.a1⟩, ⟨y.a2, y.a3⟩⟩ : QM31) with
    | mk r im =>
      cases r; cases im
      rw [hxy] at h0 h1 h2 h3
      dsimp only at h0 h1 h2 h3
      exact congrArg₂ QuadraticAlgebra.mk
        (congrArg₂ QuadraticAlgebra.mk h0 h1)
        (congrArg₂ QuadraticAlgebra.mk h2 h3)
  map_add' x y := rfl

theorem qm31Equiv_limb (x : QRing M31) (l : Fin 4) :
    limb (qm31Equiv x) l = x.limb l := by
  fin_cases l <;> rfl

theorem qm31Equiv_symm_limb (z : QM31) (l : Fin 4) :
    (qm31Equiv.symm z).limb l = limb z l := by
  fin_cases l <;> rfl

theorem mulMat4_qm31_mulVec (z w : QM31) :
    (QRing.mulMat4 (qm31Equiv.symm z)).mulVec (limb w) = limb (z * w) := by
  have h1 := QRing.mulMat4_mulVec (qm31Equiv.symm z) (qm31Equiv.symm w)
  have hzw : (qm31Equiv.symm z * qm31Equiv.symm w).limb = limb (z * w) := by
    rw [← map_mul qm31Equiv.symm]
    funext l; exact qm31Equiv_symm_limb (z * w) l
  have hw : (qm31Equiv.symm w).limb = limb w := by
    funext l; exact qm31Equiv_symm_limb w l
  rw [hw, hzw] at h1
  exact h1

theorem blockDiagClear46_qm31_det_ne_zero (z0 z1 : QM31) (h0 : z0 ≠ 0) (h1 : z1 ≠ 0) :
    (QRing.blockDiagClear46 (qm31Equiv.symm z0) (qm31Equiv.symm z1)).det ≠ 0 := by
  refine QRing.blockDiagClear46_det_ne_zero _ _ (qm31Equiv.symm z0⁻¹) (qm31Equiv.symm z1⁻¹) ?_ ?_
  · rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  · rw [← map_mul, mul_inv_cancel₀ h1, map_one]

noncomputable def qEvalM (y : Fin 48 → M31) : ChalQPoly →+* QM31 :=
  qm31Equiv.toRingHom.comp (QRing.map (MvPolynomial.eval y))

theorem limb_qEvalM (y : Fin 48 → M31) (p : ChalQPoly) (l : Fin 4) :
    limb (qEvalM y p) l = MvPolynomial.eval y (p.limb l) := by
  unfold qEvalM
  simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, Function.comp_apply, RingEquiv.coe_toRingHom]
  rw [qm31Equiv_limb, QRing.map_limb]

def chal12To48Equiv : _root_.Equiv (Fin 12 → QM31) (Fin 48 → M31) where
  toFun f i := limb (f ⟨i.val / 4, by omega⟩) ⟨i.val % 4, by omega⟩
  invFun g k :=
    ⟨⟨g ⟨4 * k.val, by omega⟩, g ⟨4 * k.val + 1, by omega⟩⟩,
     ⟨g ⟨4 * k.val + 2, by omega⟩, g ⟨4 * k.val + 3, by omega⟩⟩⟩
  left_inv f := by
    funext k
    have h0 : (⟨(4 * k.val) / 4, by omega⟩ : Fin 12) = k := Fin.ext (by dsimp; omega)
    have h1 : (⟨(4 * k.val + 1) / 4, by omega⟩ : Fin 12) = k := Fin.ext (by dsimp; omega)
    have h2 : (⟨(4 * k.val + 2) / 4, by omega⟩ : Fin 12) = k := Fin.ext (by dsimp; omega)
    have h3 : (⟨(4 * k.val + 3) / 4, by omega⟩ : Fin 12) = k := Fin.ext (by dsimp; omega)
    have m0 : (⟨(4 * k.val) % 4, by omega⟩ : Fin 4) = 0 := Fin.ext (by dsimp; omega)
    have m1 : (⟨(4 * k.val + 1) % 4, by omega⟩ : Fin 4) = 1 := Fin.ext (by dsimp; omega)
    have m2 : (⟨(4 * k.val + 2) % 4, by omega⟩ : Fin 4) = 2 := Fin.ext (by dsimp; omega)
    have m3 : (⟨(4 * k.val + 3) % 4, by omega⟩ : Fin 4) = 3 := Fin.ext (by dsimp; omega)
    dsimp only
    rw [h0, h1, h2, h3, m0, m1, m2, m3]
    exact limb_ofLimb (f k)
  right_inv g := by
    funext i
    dsimp only
    have hi := i.isLt
    have hm : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 0 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val_zero]; congr 1; exact Fin.ext (by dsimp; omega)
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 1 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; exact Fin.ext (by dsimp; omega)
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 2 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val]; congr 1; exact Fin.ext (by dsimp; omega)
    · have hfin : (⟨i.val % 4, by omega⟩ : Fin 4) = 3 := Fin.ext h
      rw [hfin]; simp only [limb, Matrix.cons_val]; congr 1; exact Fin.ext (by dsimp; omega)

def limbVec48Of (x : AttemptChallenge) : Fin 48 → M31 :=
  chal12To48Equiv (chalVecOf x)

theorem qEvalM_qVar (y : Fin 48 → M31) (k : Fin 12) :
    qEvalM y (qVar k) = chal12To48Equiv.symm y k := by
  unfold qEvalM qVar chal12To48Equiv qm31Equiv QRing.map
  simp

theorem qEvalM_qAlpha_of_x (x : AttemptChallenge) (i : Fin 10) :
    qEvalM (limbVec48Of x) (qAlpha i) = x.alpha i := by
  unfold qAlpha limbVec48Of
  rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]
  simp [chalVecOf, i.isLt]

theorem qEvalM_qT0_of_x (x : AttemptChallenge) :
    qEvalM (limbVec48Of x) qT0 = x.t0 := by
  unfold qT0 limbVec48Of
  rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]
  simp [chalVecOf]

theorem qEvalM_qT1_of_x (x : AttemptChallenge) :
    qEvalM (limbVec48Of x) qT1 = x.t1 := by
  unfold qT1 limbVec48Of
  rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]
  simp [chalVecOf]

theorem failFrac_of_queries_chal48
    (P : (Fin 22 ↪ Fin (4 * 65536)) → (Fin 48 → M31) → Prop)
    [d₁ : DecidablePred (fun x : AttemptChallenge => P x.queries (limbVec48Of x))]
    [d₂ : DecidablePred (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) => P p.1 p.2)] :
    @failFrac AttemptChallenge _ (fun x => P x.queries (limbVec48Of x)) d₁ =
      @failFrac ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31)) _ (fun p => P p.1 p.2) d₂ := by
  have h12 := @failFrac_of_queries_chal12
    (fun q c => P q (chal12To48Equiv c)) d₁ (fun p => d₂ (p.1, chal12To48Equiv p.2))
  unfold limbVec48Of
  rw [h12]
  let e := Equiv.prodCongr (Equiv.refl (Fin 22 ↪ Fin (4 * 65536))) chal12To48Equiv
  have heq := @failFrac_equiv _ _ _ _ e (fun p => P p.1 p.2) d₂
  exact (failFrac_dec_irrel _ _ _).trans heq

/-! ## 2. `leftPhi112` over `M31` and query-row reduction -/

def phiMatrixM31 (x y : M31) : Matrix (Fin 4) (Fin 4) M31 :=
  Matrix.of ![
    ![1 / 4, 1 / 4, 1 / 4, 1 / 4],
    ![1 / 4 / y, -(1 / 4) / y, -(1 / 4) / y, 1 / 4 / y],
    ![1 / 4 / x, 1 / 4 / x, -(1 / 4) / x, -(1 / 4) / x],
    ![1 / 4 / x / y, -(1 / 4) / x / y, 1 / 4 / x / y, -(1 / 4) / x / y]
  ]

theorem phiMatrixM31_mulVec (x y : M31) (v : Fin 4 → M31) :
    (phiMatrixM31 x y).mulVec v = PTOP.ProtocolRecords.phi x y v := by
  funext i
  fin_cases i <;>
    simp [phiMatrixM31, PTOP.ProtocolRecords.phi, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

def leftPhi112 (cx cy : Fin 22 → M31) : Matrix (Fin 112) (Fin 112) M31 :=
  Matrix.of fun i k =>
    if i.val < 24 then (if i = k then 1 else 0)
    else if k.val < 24 then 0
    else if (i.val - 24) / 4 = (k.val - 24) / 4 then
      let q : Fin 22 := ⟨(i.val - 24) / 4, by omega⟩
      phiMatrixM31 (cx q) (cy q) ⟨(i.val - 24) % 4, by omega⟩ ⟨(k.val - 24) % 4, by omega⟩
    else 0

theorem leftPhi112_mul_weight (cx cy : Fin 22 → M31) (M : Matrix (Fin 112) (Fin 112) M31)
    (i : Fin 24) (j : Fin 112) :
    (leftPhi112 cx cy * M) ⟨i.val, by omega⟩ j = M ⟨i.val, by omega⟩ j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin 112)]
  · simp [leftPhi112, i.isLt]
  · intro k _ hne
    simp [leftPhi112, i.isLt, hne.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem leftPhi112_mul_query (cx cy : Fin 22 → M31) (M : Matrix (Fin 112) (Fin 112) M31)
    (q : Fin 22) (s : Fin 4) (j : Fin 112) :
    (leftPhi112 cx cy * M) ⟨24 + 4 * q.val + s.val, by omega⟩ j =
      PTOP.ProtocolRecords.phi (cx q) (cy q)
        (fun t : Fin 4 => M ⟨24 + 4 * q.val + t.val, by omega⟩ j) s := by
  rw [← phiMatrixM31_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hs_lt := s.isLt
  have hsplit : ∑ k : Fin 112, leftPhi112 cx cy ⟨24 + 4 * q.val + s.val, by omega⟩ k * M k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 112 => 24 ≤ k.val ∧ (k.val - 24) / 4 = q.val),
        leftPhi112 cx cy ⟨24 + 4 * q.val + s.val, by omega⟩ k * M k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk
    unfold leftPhi112
    simp only [Matrix.of_apply]
    have hi24 : ¬ (24 + 4 * q.val + s.val < 24) := by omega
    rw [ite_eq_right hi24]
    by_cases hk24 : k.val < 24
    · rw [ite_eq_left hk24, zero_mul]
    · rw [ite_eq_right hk24]
      have hqne : (24 + 4 * q.val + s.val - 24) / 4 ≠ (k.val - 24) / 4 := by
        have h1 : (24 + 4 * q.val + s.val - 24) / 4 = q.val := by omega
        rw [h1]
        exact Ne.symm (hk (by omega))
      rw [ite_eq_right hqne, zero_mul]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (t : Fin 4) _ => (⟨24 + 4 * q.val + t.val, by omega⟩ : Fin 112))
    ?_ ?_ ?_ ?_
  · intro t _; have ht_lt := t.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro t₁ _ t₂ _ h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨(k.val - 24) % 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro t _
    have ht_lt := t.isLt
    unfold leftPhi112
    simp only [Matrix.of_apply]
    have hi24 : ¬ (24 + 4 * q.val + s.val < 24) := by omega
    have hk24 : ¬ (24 + 4 * q.val + t.val < 24) := by omega
    have hqeq : (24 + 4 * q.val + s.val - 24) / 4 = (24 + 4 * q.val + t.val - 24) / 4 := by omega
    rw [ite_eq_right hi24, ite_eq_right hk24, ite_eq_left hqeq]
    have hq1 : (⟨(24 + 4 * q.val + s.val - 24) / 4, by omega⟩ : Fin 22) = q := Fin.ext (by dsimp; omega)
    have hs1 : (⟨(24 + 4 * q.val + s.val - 24) % 4, by omega⟩ : Fin 4) = s := Fin.ext (by dsimp; omega)
    have ht1 : (⟨(24 + 4 * q.val + t.val - 24) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hq1, hs1, ht1]

private theorem circleChannels_map_m31' (order : _root_.Equiv (Fin (4 * 256)) (Fin 10 → Bool)) (row : Fin 1024)
    (xm : M31) (s' : Fin 4) :
    PTOP.ProtocolRecords.circleChannels
      (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : QM31)))
      (algebraMap M31 QM31 xm) s' =
    algebraMap M31 QM31 (PTOP.ProtocolRecords.circleChannels
      (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : M31))) xm s') := by
  unfold PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  congr 1
  · change (Pi.single (physicalRow row) (1 : QM31) : (Fin 10 → Bool) → QM31) _ =
      algebraMap M31 QM31 ((Pi.single (physicalRow row) (1 : M31) : (Fin 10 → Bool) → M31) _)
    simp only [Pi.single_apply]
    split_ifs <;> simp
  · have h2x : 2 * algebraMap M31 QM31 xm * algebraMap M31 QM31 xm - 1 =
        algebraMap M31 QM31 (2 * xm * xm - 1) := by
      simp only [map_sub, map_mul, map_ofNat, map_one]
    rw [h2x]
    exact lineBasis_map (algebraMap M31 QM31) k.val (2 * xm * xm - 1)

private theorem circleFibre_map_m31' (order : _root_.Equiv (Fin (4 * 256)) (Fin 10 → Bool)) (row : Fin 1024)
    (xm ym : M31) (t : Fin 4) :
    PTOP.ProtocolRecords.circleFibre
      (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : QM31)))
      (algebraMap M31 QM31 xm) (algebraMap M31 QM31 ym) t =
    algebraMap M31 QM31 (PTOP.ProtocolRecords.circleFibre
      (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : M31))) xm ym t) := by
  have hch : ∀ s' : Fin 4,
      PTOP.ProtocolRecords.circleChannels
        (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : QM31)))
        (algebraMap M31 QM31 xm) s' =
      algebraMap M31 QM31 (PTOP.ProtocolRecords.circleChannels
        (PTOP.LateRows.coefficient order (Pi.single (physicalRow row) (1 : M31))) xm s') :=
    circleChannels_map_m31' order row xm
  fin_cases t <;>
    simp [PTOP.ProtocolRecords.circleFibre, PTOP.ProtocolRecords.phiInverse, hch]

private theorem fibreL_apply' (x y : QM31) (v : Fin (4 * 256) → QM31) :
    PTOP.LateRows.fibreL x y v = PTOP.ProtocolRecords.circleFibre v x y := rfl

/-- For any `row = tau (4 * k + s0)`, applying `phi` at query `q` to the 4 query coordinates of
`raw (issuedOf fallback x) row` yields `if s0 = s then lineBasis k (nativeLineNode (x.queries q)) else 0`. -/
theorem phi112_raw_query_entry (fallback : QM31 × QM31) (x : AttemptChallenge)
    (q : Fin 22) (s : Fin 4) (row : Fin 1024) (k : ℕ) (s0 : Fin 4)
    (hk : 4 * k + s0.val < 1024) (htau : tau (4 * k + s0.val) = row.val) :
    PTOP.ProtocolRecords.phi
      (Native.circlePower (x.queries q).val).re (Native.circlePower (x.queries q).val).im
      (fun t : Fin 4 => raw (issuedOf fallback x) row ⟨24 + 4 * q.val + t.val, by omega⟩) s =
    if s0 = s then PTOP.ProtocolRecords.lineBasis k (nativeLineNode (x.queries q).val) else 0 := by
  set c := issuedOf fallback x
  set xm : M31 := (Native.circlePower (x.queries q).val).re
  set ym : M31 := (Native.circlePower (x.queries q).val).im
  have hvec : (fun t : Fin 4 => raw c row ⟨24 + 4 * q.val + t.val, by omega⟩) =
      PTOP.ProtocolRecords.circleFibre
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) (1 : M31))) xm ym := by
    funext t
    unfold raw
    have hge : ¬ (24 + 4 * q.val + t.val < 24) := by omega
    rw [dite_eq_right hge]
    have hq_eq : (⟨(24 + 4 * q.val + t.val - 24) / 4, by omega⟩ : Fin 22) = q :=
      Fin.ext (by dsimp; have := t.isLt; omega)
    have ht_eq : (⟨(24 + 4 * q.val + t.val - 24) % 4, by omega⟩ : Fin 4) = t :=
      Fin.ext (by dsimp; have := t.isLt; omega)
    rw [hq_eq, ht_eq]
    dsimp only
    rw [fibreL_apply', issuedOf_cx fallback x q, issuedOf_cy fallback x q,
        circleFibre_map_m31', limb_algebraMap]
  rw [hvec]
  have hcx_ne : xm ≠ 0 := circlePower_re_ne_zero (x.queries q).val
  have hcy_ne : ym ≠ 0 := circlePower_im_ne_zero (x.queries q).val
  have h4_ne : (4 : M31) ≠ 0 := by decide
  rw [PTOP.ProtocolRecords.circleFibre,
      PTOP.ProtocolRecords.phi_inverse_identity xm ym _ hcx_ne hcy_ne h4_ne]
  have hch := circleChannels_coeff_single c (issuedOf_order fallback x)
    ⟨4 * k + s0.val, hk⟩ row htau (algebraMap M31 QM31 xm) s
  -- Simplify `circleChannels` over `M31` via `algebraMap` injectivity or direct `circleChannels`
  have hmap : algebraMap M31 QM31
      (PTOP.ProtocolRecords.circleChannels
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) (1 : M31))) xm s) =
      algebraMap M31 QM31 (if s0 = s then PTOP.ProtocolRecords.lineBasis k (nativeLineNode (x.queries q).val) else 0) := by
    rw [← circleChannels_map_m31' c.order row xm s, hch]
    have hmod : (4 * k + s0.val) % 4 = s0.val := by have := s0.isLt; omega
    have hdiv : (4 * k + s0.val) / 4 = k := by have := s0.isLt; omega
    have hiff : (4 * k + s0.val) % 4 = s.val ↔ s0 = s := by
      rw [hmod]; exact Fin.ext_iff.symm
    rw [hdiv]
    by_cases hs : s0 = s
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
      have h2x : 2 * algebraMap M31 QM31 xm * algebraMap M31 QM31 xm - 1 =
          algebraMap M31 QM31 (nativeLineNode (x.queries q).val) := by
        unfold nativeLineNode; simp only [xm, map_sub, map_mul, map_ofNat, map_one]
      rw [h2x]; exact lineBasis_map (algebraMap M31 QM31) k _
    · rw [ite_eq_right (fun h => hs (hiff.mp h)), ite_eq_right hs, map_zero]
  exact algebraMap_m31_qm31_injective hmap

/-! ## 3. `linePolyUniZ` ↔ `lineBasis` and `rawWeight` evaluation via `qEvalM` -/

theorem linePolyUniZ_eval_qm31 (n : ℕ) (u : QM31) :
    Polynomial.eval u ((linePolyUniZ n).map (Int.castRingHom QM31)) =
      PTOP.ProtocolRecords.lineBasis n u := by
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    conv_lhs => rw [linePolyUniZ]
    conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
    by_cases hn : n = 0
    · simp [hn]
    · rw [dite_eq_right hn, ite_eq_right hn, Polynomial.map_mul, Polynomial.map_comp,
          Polynomial.eval_mul, Polynomial.eval_comp]
      have harg : Polynomial.eval u
          ((Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 - 1).map (Int.castRingHom QM31)) =
          2 * u * u - 1 := by
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        norm_num; ring
      rw [harg, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 0 <;> simp [hm]

theorem qSuccCarry_eval (x : AttemptChallenge) : ∀ k : ℕ,
    qEvalM (limbVec48Of x) (qSuccCarry k) =
      MvPolynomial.eval (chalVecOf x) (succCarryPoly k)
  | 0 => by simp [qSuccCarry, succCarryPoly]
  | k + 1 => by
    simp only [qSuccCarry, succCarryPoly, map_mul, qSuccCarry_eval x k]
    congr 1
    split_ifs with h
    · rw [qEvalM_qAlpha_of_x]; simp [aVar, chalVecOf, show 9 - k < 10 by omega]
    · simp

theorem qSuccPoint_eval (x : AttemptChallenge) (c : Fin 10) :
    qEvalM (limbVec48Of x) (qSuccPoint c) =
      MvPolynomial.eval (chalVecOf x) (succPointPoly c) := by
  simp only [qSuccPoint, succPointPoly, map_sub, map_add, map_mul, qSuccCarry_eval, qEvalM_qAlpha_of_x]
  simp [aVar, chalVecOf, c.isLt]

theorem qXor12Point_eval (x : AttemptChallenge) (c : Fin 10) :
    qEvalM (limbVec48Of x) (qXor12Point c) =
      MvPolynomial.eval (chalVecOf x) (xor12PointPoly c) := by
  unfold qXor12Point xor12PointPoly
  split_ifs
  · simp [qEvalM_qAlpha_of_x, aVar, chalVecOf, c.isLt]
  · simp [qEvalM_qAlpha_of_x, aVar, chalVecOf, c.isLt]

theorem qEqPoly_eval (x : AttemptChallenge) (row : ℕ)
    (ptsQ : Fin 10 → ChalQPoly) (ptsC : Fin 10 → ChalPoly)
    (hpts : ∀ c : Fin 10, qEvalM (limbVec48Of x) (ptsQ c) = MvPolynomial.eval (chalVecOf x) (ptsC c)) :
    qEvalM (limbVec48Of x) (qEqPoly row ptsQ) =
      MvPolynomial.eval (chalVecOf x) (eqPoly row ptsC) := by
  unfold qEqPoly eqPoly
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact hpts i
  · simp [hpts i]

theorem qExtraPoly_eval (x : AttemptChallenge) (d : ℕ) :
    qEvalM (limbVec48Of x) (qExtraPoly d) =
      MvPolynomial.eval (chalVecOf x) (extraPoly d) := by
  unfold qExtraPoly extraPoly
  split_ifs
  · simp [qEvalM_qAlpha_of_x, aVar, chalVecOf]
  · simp [qEvalM_qAlpha_of_x, aVar, chalVecOf]
  · simp

private theorem mleL_apply' {n : ℕ} (pts : List QM31) (v : (Fin n → Bool) → QM31) :
    PTOP.EarlyRows.mleL pts v = PTOP.EarlyRows.mle v pts := rfl

private theorem claimPoints_0' (s : Fin 2 → List QM31 → List QM31) (x : List QM31) :
    PTOP.EarlyRows.claimPoints s x 0 = x := rfl

private theorem claimPoints_1' (s : Fin 2 → List QM31 → List QM31) (x : List QM31) :
    PTOP.EarlyRows.claimPoints s x 1 = s 0 x := rfl

private theorem claimPoints_2' (s : Fin 2 → List QM31 → List QM31) (x : List QM31) :
    PTOP.EarlyRows.claimPoints s x 2 = s 1 x := rfl

private theorem circleL_comp_apply' {n r : ℕ} (order : _root_.Equiv (Fin (4 * r)) (Fin n → Bool))
    (x y : QM31) (v : (Fin n → Bool) → QM31) :
    ((PTOP.LateRows.circleL x y).comp (PTOP.LateRows.coefficient order).toLinearMap) v =
      PTOP.ProtocolRecords.circleEval (PTOP.LateRows.coefficient order v) x y := rfl

private theorem native_shift0_ofFn' (f : Fin 10 → QM31) :
    PTOP.Satisfier.Native.shift 0 (List.ofFn f) =
      List.ofFn (fun k : Fin 10 => R0P.SemSource.successorPoint f k) := by
  unfold PTOP.Satisfier.Native.shift
  rw [ite_eq_left rfl]
  congr 1; funext k; congr 1; funext c
  change (List.ofFn f).getD c.val 0 = f c
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp

private theorem native_shift1_ofFn' (f : Fin 10 → QM31) :
    PTOP.Satisfier.Native.shift 1 (List.ofFn f) =
      List.ofFn (fun k : Fin 10 => R0P.SemSource.xor12Point f k) := by
  unfold PTOP.Satisfier.Native.shift
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  congr 1; funext k; congr 1; funext c
  change (List.ofFn f).getD c.val 0 = f c
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp

private theorem rawWeight_row5' {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨5, by omega⟩ row =
      PTOP.ProtocolRecords.circleEval
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1))
        (c.zx 0) (c.zy 0) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨5, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero, circleL_comp_apply']

private theorem rawWeight_row6' {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨6, by omega⟩ row =
      PTOP.ProtocolRecords.circleEval
        (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow row) 1))
        (c.zx 1) (c.zy 1) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨6, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      circleL_comp_apply']

private theorem rawWeight_row1' {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨1, by omega⟩ row =
      PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (List.ofFn c.alpha) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨1, by omega⟩ : Fin 7) = Fin.succ 0 from rfl, Matrix.cons_val_succ, Matrix.cons_val_zero,
      mleL_apply', claimPoints_0']

private theorem rawWeight_row2' {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨2, by omega⟩ row =
      PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (c.shift 0 (List.ofFn c.alpha)) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨2, by omega⟩ : Fin 7) = Fin.succ (Fin.succ 0) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      mleL_apply', claimPoints_1']

private theorem rawWeight_row3' {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row : Fin 1024) :
    rawWeight c ⟨3, by omega⟩ row =
      PTOP.EarlyRows.mle (Pi.single (physicalRow row) 1) (c.shift 1 (List.ofFn c.alpha)) := by
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨3, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero,
      mleL_apply', claimPoints_2']

theorem rawWeight_eval_1 (fallback : QM31 × QM31) (x : AttemptChallenge) (row : Fin 1024) :
    rawWeight (issuedOf fallback x) ⟨1, by omega⟩ row =
      qEvalM (limbVec48Of x) (qEqPoly row.val qAlpha) := by
  rw [rawWeight_row1', qEqPoly_eval x row.val qAlpha aVar
      (fun c => by rw [qEvalM_qAlpha_of_x]; simp [aVar, chalVecOf, c.isLt]),
      eqPoly_eval_mle row aVar (chalVecOf x)]
  congr 1; congr 1; funext c
  rw [issuedOf_alpha]; simp [aVar, chalVecOf, c.isLt]

theorem rawWeight_eval_2 (fallback : QM31 × QM31) (x : AttemptChallenge) (row : Fin 1024) :
    rawWeight (issuedOf fallback x) ⟨2, by omega⟩ row =
      qEvalM (limbVec48Of x) (qEqPoly row.val qSuccPoint) := by
  rw [rawWeight_row2', issuedOf_shift, qEqPoly_eval x row.val qSuccPoint succPointPoly (qSuccPoint_eval x),
      eqPoly_eval_mle row succPointPoly (chalVecOf x)]
  have halpha : List.ofFn (issuedOf fallback x).alpha = List.ofFn x.alpha :=
    congrArg List.ofFn (funext (issuedOf_alpha fallback x))
  rw [halpha]
  apply congrArg (PTOP.EarlyRows.mle (Pi.single (physicalRow row) (1 : QM31)))
  refine (native_shift0_ofFn' x.alpha).trans ?_
  apply congrArg List.ofFn; funext c
  have ha_eq : (fun k : Fin 10 => chalVecOf x ⟨k.val, by omega⟩) = x.alpha := by
    funext k; simp [chalVecOf, k.isLt]
  rw [succPointPoly_eval, ha_eq]

theorem rawWeight_eval_3 (fallback : QM31 × QM31) (x : AttemptChallenge) (row : Fin 1024) :
    rawWeight (issuedOf fallback x) ⟨3, by omega⟩ row =
      qEvalM (limbVec48Of x) (qEqPoly row.val qXor12Point) := by
  rw [rawWeight_row3', issuedOf_shift, qEqPoly_eval x row.val qXor12Point xor12PointPoly (qXor12Point_eval x),
      eqPoly_eval_mle row xor12PointPoly (chalVecOf x)]
  have halpha : List.ofFn (issuedOf fallback x).alpha = List.ofFn x.alpha :=
    congrArg List.ofFn (funext (issuedOf_alpha fallback x))
  rw [halpha]
  apply congrArg (PTOP.EarlyRows.mle (Pi.single (physicalRow row) (1 : QM31)))
  refine (native_shift1_ofFn' x.alpha).trans ?_
  apply congrArg List.ofFn; funext c
  have ha_eq : (fun k : Fin 10 => chalVecOf x ⟨k.val, by omega⟩) = x.alpha := by
    funext k; simp [chalVecOf, k.isLt]
  rw [xor12PointPoly_eval, ha_eq]

theorem rawWeight_eval_4 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (d row : Fin 1024) (htd : tau d.val = row.val) :
    rawWeight (issuedOf fallback x) ⟨4, by omega⟩ row =
      qEvalM (limbVec48Of x) (qExtraPoly d.val) := by
  rw [qExtraPoly_eval x d.val]
  unfold rawWeight weightAt PTOP.LateRows.functionals
  rw [show (⟨4, by omega⟩ : Fin 7) = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) from rfl,
      Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_succ,
      Matrix.cons_val_succ, Matrix.cons_val_zero]
  have halpha : List.ofFn (issuedOf fallback x).alpha = List.ofFn x.alpha :=
    congrArg List.ofFn (funext (issuedOf_alpha fallback x))
  rw [halpha]
  unfold PTOP.EarlyRows.extraL
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have ha8 : (List.ofFn x.alpha).getD 8 0 = x.alpha ⟨8, by omega⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
  have ha9 : (List.ofFn x.alpha).getD 9 0 = x.alpha ⟨9, by omega⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
  rw [ha8, ha9]
  have hcoeff56 : ∀ (idx : Fin 56),
      PTOP.LateRows.extraCoefficients (issuedOf fallback x).order (issuedOf fallback x).first
        (Pi.single (physicalRow row) (1 : QM31)) idx =
      if idx.val = d.val then 1 else 0 := by
    intro idx
    change (Pi.single (physicalRow row) (1 : QM31) : (Fin 10 → Bool) → QM31)
      ((issuedOf fallback x).order ((issuedOf fallback x).first idx)) = _
    rw [Pi.single_apply, issuedOf_order]
    have hiff : physicalRow (PTOP.ProtocolRecords.s2Row ((issuedOf fallback x).first idx)) =
        physicalRow row ↔ idx.val = d.val := by
      change PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ((issuedOf fallback x).first idx)) =
        PTOP.TracePhysP.physEquiv row ↔ idx.val = d.val
      rw [Equiv.apply_eq_iff_eq, Fin.ext_iff, source_tau]
      have hf : ((issuedOf fallback x).first idx).val = idx.val := rfl
      rw [hf, ← htd]
      constructor
      · intro htau_eq
        exact congrArg Fin.val (tau_inj_fin1024 ⟨idx.val, by omega⟩ d htau_eq)
      · intro hv; rw [hv]
    simp only [hiff]
  simp only [hcoeff56]
  unfold extraPoly
  by_cases hd28 : d.val < 28
  · rw [ite_eq_left hd28]
    rw [Finset.sum_eq_single (⟨d.val, hd28⟩ : Fin 28)]
    · simp [aVar, chalVecOf, show (8 : ℕ) < 10 by omega, show ¬ (28 + d.val = d.val) by omega]
    · intro k _ hne
      have h1 : k.val ≠ d.val := fun hv => hne (Fin.ext hv)
      have h2 : 28 + k.val ≠ d.val := by omega
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · by_cases hd56 : d.val < 56
    · rw [ite_eq_right hd28, ite_eq_left hd56]
      rw [Finset.sum_eq_single (⟨d.val - 28, by omega⟩ : Fin 28)]
      · simp [aVar, chalVecOf, show (9 : ℕ) < 10 by omega,
          show ¬ (d.val - 28 = d.val) by omega, show 28 + (d.val - 28) = d.val by omega]
      · intro k _ hne
        have h1 : k.val ≠ d.val := by omega
        have h2 : 28 + k.val ≠ d.val := fun hv => hne (Fin.ext (by dsimp; omega))
        simp [h1, h2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hd28, ite_eq_right hd56, map_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : k.val ≠ d.val := by omega
      have h2 : 28 + k.val ≠ d.val := by omega
      simp [h1, h2]

/-- General `rawWeight` evaluation for circle kinds `5` (`p = 0`) and `6` (`p = 1`) for ANY
channel `d.val % 4 ∈ {0, 1, 2, 3}`. -/
theorem rawWeight_eval_circle (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (d row : Fin 1024) (htd : tau d.val = row.val) :
    rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row =
      (match d.val % 4 with
        | 0 => (1 : QM31)
        | 1 => (issuedOf fallback x).zy p
        | 2 => (issuedOf fallback x).zx p
        | _ => (issuedOf fallback x).zx p * (issuedOf fallback x).zy p) *
      PTOP.ProtocolRecords.lineBasis (d.val / 4)
        (2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1) := by
  have hce : rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ row =
      PTOP.ProtocolRecords.circleEval
        (PTOP.LateRows.coefficient (issuedOf fallback x).order (Pi.single (physicalRow row) 1))
        ((issuedOf fallback x).zx p) ((issuedOf fallback x).zy p) := by
    fin_cases p
    · exact rawWeight_row5' (issuedOf fallback x) row
    · exact rawWeight_row6' (issuedOf fallback x) row
  rw [hce]
  unfold PTOP.ProtocolRecords.circleEval
  dsimp only
  rw [circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 0,
      circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 1,
      circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 2,
      circleChannels_coeff_single _ (issuedOf_order fallback x) d row htd _ 3]
  have hm : d.val % 4 = 0 ∨ d.val % 4 = 1 ∨ d.val % 4 = 2 ∨ d.val % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [h] <;> ring

/-! ## 4. `QNat` ↔ `QM31` casting lemmas -/

abbrev QNat4 := ℕ × ℕ × ℕ × ℕ

def qNatToQM31 (x : QNat4) : QM31 :=
  ⟨⟨(x.1 : M31), (x.2.1 : M31)⟩, ⟨(x.2.2.1 : M31), (x.2.2.2 : M31)⟩⟩

theorem limb_qNatToQM31 (x : QNat4) (l : Fin 4) :
    limb (qNatToQM31 x) l =
      match l.val with
      | 0 => (x.1 : M31)
      | 1 => (x.2.1 : M31)
      | 2 => (x.2.2.1 : M31)
      | _ => (x.2.2.2 : M31) := by
  fin_cases l <;> rfl

theorem qNat_add_cast (x y : QNat4) :
    qNatToQM31 ((x.1 + y.1) % 2147483647, (x.2.1 + y.2.1) % 2147483647,
      (x.2.2.1 + y.2.2.1) % 2147483647, (x.2.2.2 + y.2.2.2) % 2147483647) =
    qNatToQM31 x + qNatToQM31 y := by
  unfold qNatToQM31
  have h : ∀ a b : ℕ, (((a + b) % 2147483647 : ℕ) : M31) = (a : M31) + (b : M31) :=
    fun a b => addP_cast a b
  congr 1 <;> congr 1 <;> exact h _ _

theorem qNat_sub_cast (x y : QNat4) :
    qNatToQM31 ((x.1 + (2147483647 - y.1 % 2147483647)) % 2147483647,
      (x.2.1 + (2147483647 - y.2.1 % 2147483647)) % 2147483647,
      (x.2.2.1 + (2147483647 - y.2.2.1 % 2147483647)) % 2147483647,
      (x.2.2.2 + (2147483647 - y.2.2.2 % 2147483647)) % 2147483647) =
    qNatToQM31 x - qNatToQM31 y := by
  unfold qNatToQM31
  have h : ∀ a b : ℕ, (((a + (2147483647 - b % 2147483647)) % 2147483647 : ℕ) : M31) = (a : M31) - (b : M31) :=
    fun a b => subP_cast a b
  congr 1 <;> congr 1 <;> exact h _ _

private theorem qm31Equiv_qNat (x : QNat4) :
    qm31Equiv ⟨(x.1 : M31), (x.2.1 : M31), (x.2.2.1 : M31), (x.2.2.2 : M31)⟩ = qNatToQM31 x := rfl

theorem qNat_mul_cast (x y : QNat4) :
    let addP := fun a b : ℕ => (a + b) % 2147483647
    let subP := fun a b : ℕ => (a + (2147483647 - b % 2147483647)) % 2147483647
    let mulP := fun a b : ℕ => (a * b) % 2147483647
    let e0 := subP (mulP x.2.2.1 y.2.2.1) (mulP x.2.2.2 y.2.2.2)
    let e1 := addP (mulP x.2.2.1 y.2.2.2) (mulP x.2.2.2 y.2.2.1)
    qNatToQM31
      (addP (subP (mulP x.1 y.1) (mulP x.2.1 y.2.1)) (subP (addP e0 e0) e1),
       addP (addP (mulP x.1 y.2.1) (mulP x.2.1 y.1)) (addP (addP e1 e1) e0),
       addP (subP (mulP x.1 y.2.2.1) (mulP x.2.1 y.2.2.2)) (subP (mulP x.2.2.1 y.1) (mulP x.2.2.2 y.2.1)),
       addP (addP (mulP x.1 y.2.2.2) (mulP x.2.1 y.2.2.1)) (addP (mulP x.2.2.1 y.2.1) (mulP x.2.2.2 y.1))) =
    qNatToQM31 x * qNatToQM31 y := by
  dsimp only
  have hadd : ∀ a b : ℕ, (((a + b) % 2147483647 : ℕ) : M31) = (a : M31) + (b : M31) := addP_cast
  have hsub : ∀ a b : ℕ, (((a + (2147483647 - b % 2147483647)) % 2147483647 : ℕ) : M31) = (a : M31) - (b : M31) := subP_cast
  have hmul : ∀ a b : ℕ, (((a * b) % 2147483647 : ℕ) : M31) = (a : M31) * (b : M31) := mulP_cast
  rw [← qm31Equiv_qNat x, ← qm31Equiv_qNat y, ← map_mul qm31Equiv, ← qm31Equiv_qNat]
  congr 1
  ext <;> dsimp only <;>
    simp only [QRing.mul_a0, QRing.mul_a1, QRing.mul_a2, QRing.mul_a3] <;>
    (repeat first | rw [hsub] | rw [hadd] | rw [hmul])

end AspisG35.Raw112
