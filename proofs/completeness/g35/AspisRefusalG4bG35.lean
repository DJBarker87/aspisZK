import AspisRefusalG4aG34
import AspisRefusalQRingG35
import AspisRefusalRaw112G35
import AspisRefusalG4bCertG35

/-! # G35 Guard 1: Unconditional Closure of `G4b` (`OWN` `112×112` over `M31`, `≤ 24 / 1000`)

Closes `PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))` unconditionally on
`AttemptChallenge` with failure fraction `≤ 24 / 1000`:
- `leftPhi112` block-upper-triangular reduction (`g4b_of_v1_b0_det_ne_zero`) into
  `B0` (`46×46` over `M31`, channel `s = 0`, respecting the 38 inactive / 8 active rows of `ownRows`)
  and three identical copies of `V1` (`22×22` over `M31`, channels `s = 1, 2, 3`, in `v_q = cosetNode (Q_q / 4)`).
- `g4b_v1_real_failFrac_le`: degree `≤ 546` on `S₄²²`, kernel-checked `22×22` inverse certificate `g4bV1_ok`.
- `g4b_b0_real_failFrac_le`: two-block degree `(≤ 1008 in S₄²², ≤ 8216 in 48 M31 challenge limbs)` via
  `blockDiagClear46` left-multiplication by `mulMat4 ((1 + t_p^2)^488)`, row-split `46×46` inverse
  certificates `g4bB0_ok_0..11`, and `schwartz_zippel_two_block` over `M31`.
- `real_perAttempt_refusal_bound_of_four_open_guards`: 11 guards closed (`≤ 48 / 1000`), 4 open
  (`earlySearch`, `traceGuard`, `G4d`, `G4eTailPass`). -/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace AspisG35.G4b

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic AspisG34.RankGeneric AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric AspisG35.Raw112 AspisG35.G4bCert

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 1. Row/column block equivalences for `112 = 46 + 3 × 22` -/

def eR112 : _root_.Equiv (Fin 46 ⊕ Fin 3 × Fin 22) (Fin 112) where
  toFun
    | Sum.inl i =>
      if h : i.val < 24 then ⟨i.val, by omega⟩
      else ⟨24 + 4 * (i.val - 24), by omega⟩
    | Sum.inr (s, q) => ⟨24 + 4 * q.val + (s.val + 1), by omega⟩
  invFun k :=
    if h : k.val < 24 then Sum.inl ⟨k.val, by omega⟩
    else if h0 : (k.val - 24) % 4 = 0 then
      Sum.inl ⟨24 + (k.val - 24) / 4, by omega⟩
    else
      Sum.inr (⟨(k.val - 24) % 4 - 1, by omega⟩, ⟨(k.val - 24) / 4, by omega⟩)
  left_inv x := by
    rcases x with i | ⟨s, q⟩
    · by_cases hi : i.val < 24
      · simp [hi]
      · simp only [dite_eq_right hi]
        have hge : ¬ (24 + 4 * (i.val - 24) < 24) := by omega
        have hm0 : (24 + 4 * (i.val - 24) - 24) % 4 = 0 := by omega
        simp only [dite_eq_right hge, dite_eq_left hm0]
        congr 1; exact Fin.ext (by dsimp; omega)
    · have hs := s.isLt; have hq := q.isLt
      have hge : ¬ (24 + 4 * q.val + (s.val + 1) < 24) := by omega
      have hne0 : ¬ ((24 + 4 * q.val + (s.val + 1) - 24) % 4 = 0) := by omega
      simp only [dite_eq_right hge, dite_eq_right hne0]
      congr 1; apply Prod.ext <;> exact Fin.ext (by dsimp; omega)
  right_inv k := by
    by_cases hk : k.val < 24
    · simp [hk]
    · simp only [dite_eq_right hk]
      by_cases hm0 : (k.val - 24) % 4 = 0
      · simp only [dite_eq_left hm0]
        have hge : ¬ (24 + (k.val - 24) / 4 < 24) := by omega
        simp only [dite_eq_right hge]
        exact Fin.ext (by dsimp; omega)
      · simp only [dite_eq_right hm0]
        exact Fin.ext (by dsimp; omega)

def g4bColOfBlock : Fin 46 ⊕ Fin 3 × Fin 22 → Fin 112
  | Sum.inl i => ⟨g4bS0Idx.getD i.val 0 % 112, Nat.mod_lt _ (by decide)⟩
  | Sum.inr (s, q) =>
    let lst := if s.val = 0 then g4bS1Idx else if s.val = 1 then g4bS2Idx else g4bS3Idx
    ⟨lst.getD q.val 0 % 112, Nat.mod_lt _ (by decide)⟩

def g4bBlockOfCol (j : Fin 112) : Fin 46 ⊕ Fin 3 × Fin 22 :=
  let b := g4bInvBlock.getD j.val 0
  let p := g4bInvPos.getD j.val 0
  if b = 0 then Sum.inl ⟨p % 46, Nat.mod_lt _ (by decide)⟩
  else Sum.inr (⟨(b - 1) % 3, Nat.mod_lt _ (by decide)⟩, ⟨p % 22, Nat.mod_lt _ (by decide)⟩)

private theorem g4bCol_left_inv_0 :
    (List.range 46).all (fun i =>
      let j := g4bS0Idx.getD i 0 % 112
      g4bInvBlock.getD j 0 == 0 && g4bInvPos.getD j 0 % 46 == i) = true := by decide

private theorem g4bCol_left_inv_1 :
    (List.range 22).all (fun q =>
      let j1 := g4bS1Idx.getD q 0 % 112
      let j2 := g4bS2Idx.getD q 0 % 112
      let j3 := g4bS3Idx.getD q 0 % 112
      (g4bInvBlock.getD j1 0 == 1 && g4bInvPos.getD j1 0 % 22 == q) &&
      (g4bInvBlock.getD j2 0 == 2 && g4bInvPos.getD j2 0 % 22 == q) &&
      (g4bInvBlock.getD j3 0 == 3 && g4bInvPos.getD j3 0 % 22 == q)) = true := by decide

private theorem g4bCol_right_inv_list :
    (List.range 112).all (fun j =>
      let b := g4bInvBlock.getD j 0
      let p := g4bInvPos.getD j 0
      if b == 0 then g4bS0Idx.getD (p % 46) 0 % 112 == j
      else if (b - 1) % 3 == 0 then g4bS1Idx.getD (p % 22) 0 % 112 == j
      else if (b - 1) % 3 == 1 then g4bS2Idx.getD (p % 22) 0 % 112 == j
      else g4bS3Idx.getD (p % 22) 0 % 112 == j) = true := by decide

theorem g4bCol_left_inv : ∀ x : Fin 46 ⊕ Fin 3 × Fin 22, g4bBlockOfCol (g4bColOfBlock x) = x := by
  intro x
  rcases x with i | ⟨s, q⟩
  · have hi := List.all_eq_true.mp g4bCol_left_inv_0 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    unfold g4bColOfBlock g4bBlockOfCol
    simp only [hi.1, ↓reduceIte]
    congr 1; exact Fin.ext hi.2
  · have hq := List.all_eq_true.mp g4bCol_left_inv_1 q.val (List.mem_range.mpr q.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    fin_cases s
    · unfold g4bColOfBlock g4bBlockOfCol
      simp only [Fin.zero_eta, ↓reduceIte, hq.1.1.1, show (1 : ℕ) ≠ 0 by decide]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hq.1.1.2))
    · unfold g4bColOfBlock g4bBlockOfCol
      simp only [Fin.mk_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hq.1.2.1,
        show (2 : ℕ) ≠ 0 by decide]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hq.1.2.2))
    · unfold g4bColOfBlock g4bBlockOfCol
      simp only [Fin.reduceFinMk, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, hq.2.1, show (3 : ℕ) ≠ 0 by decide]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hq.2.2))

theorem g4bCol_right_inv : ∀ j : Fin 112, g4bColOfBlock (g4bBlockOfCol j) = j := by
  intro j
  have hj := List.all_eq_true.mp g4bCol_right_inv_list j.val (List.mem_range.mpr j.isLt)
  unfold g4bBlockOfCol g4bColOfBlock
  by_cases hb : g4bInvBlock.getD j.val 0 = 0
  · simp only [beq_iff_eq, hb, ↓reduceIte] at hj ⊢
    exact Fin.ext hj
  · simp only [beq_iff_eq, hb, ↓reduceIte] at hj ⊢
    by_cases h0 : (g4bInvBlock.getD j.val 0 - 1) % 3 = 0
    · simp only [beq_iff_eq, h0, ↓reduceIte] at hj ⊢
      exact Fin.ext hj
    · simp only [beq_iff_eq, h0, ↓reduceIte] at hj ⊢
      by_cases h1 : (g4bInvBlock.getD j.val 0 - 1) % 3 = 1
      · simp only [beq_iff_eq, h1, ↓reduceIte] at hj ⊢
        exact Fin.ext hj
      · simp only [beq_iff_eq, h1, ↓reduceIte] at hj ⊢
        exact Fin.ext hj

def eC112 : _root_.Equiv (Fin 46 ⊕ Fin 3 × Fin 22) (Fin 112) where
  toFun := g4bColOfBlock
  invFun := g4bBlockOfCol
  left_inv := g4bCol_left_inv
  right_inv := g4bCol_right_inv

private theorem g4bS0_tau_match_list :
    (List.range 46).all (fun j =>
      let m := g4bS0M.getD j 0
      let r := (ownRows ⟨g4bS0Idx.getD j 0 % 112, Nat.mod_lt _ (by decide)⟩).val
      (16 * m < 1024) &&
      (tau (16 * m) == r) &&
      (g4bS0Row.getD j 0 == r) &&
      ((!(R0P.copyActiveRowMasks ⟨r / 16, by omega⟩).testBit (r % 16)) == g4bS0Inactive.getD j false)) = true := by
  decide

theorem g4bS0_tau_match :
    ∀ j : Fin 46,
      16 * g4bS0M.getD j.val 0 < 1024 ∧
      tau (16 * g4bS0M.getD j.val 0) = (ownRows (eC112 (Sum.inl j))).val ∧
      g4bS0Row.getD j.val 0 = (ownRows (eC112 (Sum.inl j))).val ∧
      decide (¬ R0P.CopyActiveRow (ownRows (eC112 (Sum.inl j)))) = g4bS0Inactive.getD j.val false := by
  intro j
  have hj := List.all_eq_true.mp g4bS0_tau_match_list j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  refine ⟨hj.1.1.1, hj.1.1.2, hj.1.2, ?_⟩
  rw [← hj.2]
  unfold R0P.CopyActiveRow
  change decide (¬ (R0P.copyActiveRowMasks ⟨(ownRows ⟨g4bS0Idx.getD j.val 0 % 112, _⟩).val / 16, _⟩).testBit
      ((ownRows ⟨g4bS0Idx.getD j.val 0 % 112, _⟩).val % 16) = true) = _
  cases (R0P.copyActiveRowMasks ⟨(ownRows ⟨g4bS0Idx.getD j.val 0 % 112, _⟩).val / 16, by omega⟩).testBit
      ((ownRows ⟨g4bS0Idx.getD j.val 0 % 112, _⟩).val % 16) <;> rfl

private theorem g4bS123_tau_match_list :
    (List.range 22).all (fun j =>
      let m := g4bV1M.getD j 0
      (16 * m + 1 < 1024 && tau (16 * m + 1) == (ownRows ⟨g4bS1Idx.getD j 0 % 112, Nat.mod_lt _ (by decide)⟩).val) &&
      (16 * m + 2 < 1024 && tau (16 * m + 2) == (ownRows ⟨g4bS2Idx.getD j 0 % 112, Nat.mod_lt _ (by decide)⟩).val) &&
      (16 * m + 3 < 1024 && tau (16 * m + 3) == (ownRows ⟨g4bS3Idx.getD j 0 % 112, Nat.mod_lt _ (by decide)⟩).val)) = true := by
  decide

theorem g4bS123_tau_match :
    ∀ (s : Fin 3) (j : Fin 22),
      16 * g4bV1M.getD j.val 0 + (s.val + 1) < 1024 ∧
      tau (16 * g4bV1M.getD j.val 0 + (s.val + 1)) = (ownRows (eC112 (Sum.inr (s, j)))).val := by
  intro s j
  have hj := List.all_eq_true.mp g4bS123_tau_match_list j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
  fin_cases s
  · exact ⟨hj.1.1.1, hj.1.1.2⟩
  · exact ⟨hj.1.2.1, hj.1.2.2⟩
  · exact ⟨hj.2.1, hj.2.2⟩

/-! ## 2. Block-upper-triangular reduction of `G4b` into `V1` (`22×22`) and `B0` (`46×46`) over `M31` -/

def g4bV1Mat (v : Fin 22 → M31) : Matrix (Fin 22) (Fin 22) M31 :=
  Matrix.of fun q j => PTOP.ProtocolRecords.lineBasis (g4bV1M.getD j.val 0) (v q)

noncomputable def g4bB0Mat (fallback : QM31 × QM31) (x : AttemptChallenge) : Matrix (Fin 46) (Fin 46) M31 :=
  Matrix.of fun i j =>
    let r := ownRows (eC112 (Sum.inl j))
    let ia := g4bS0Inactive.getD j.val false
    if h : i.val < 24 then
      let kind : Fin 7 := ⟨1 + i.val / 4, by omega⟩
      let l : Fin 4 := ⟨i.val % 4, by omega⟩
      let wr := rawWeight (issuedOf fallback x) kind r
      let w0 := rawWeight (issuedOf fallback x) kind 0
      limb (if ia then wr - w0 else wr) l
    else
      let q : Fin 22 := ⟨i.val - 24, by omega⟩
      let v := PTOP.ProtocolRecords.lineBasis (g4bS0M.getD j.val 0) (cosetNode (coset4Tuple x.queries q))
      if ia then v - 1 else v

private theorem lineBasis_mul4_coset (m : ℕ) (n : Fin (4 * 65536)) :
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

private theorem phi112_balanced_query_entry (fallback : QM31 × QM31) (x : AttemptChallenge)
    (q : Fin 22) (s : Fin 4) (j : Fin 112) (m : ℕ) (s0 : Fin 4)
    (hm : 16 * m + s0.val < 1024) (htau : tau (16 * m + s0.val) = (ownRows j).val) :
    (leftPhi112 (fun q' => (Native.circlePower (x.queries q').val).re)
        (fun q' => (Native.circlePower (x.queries q').val).im) *
      Matrix.of (fun (k j' : Fin 112) => balancedRaw (issuedOf fallback x) 0 (ownRows j') k))
      ⟨24 + 4 * q.val + s.val, by omega⟩ j =
    (if s0 = s then PTOP.ProtocolRecords.lineBasis m (cosetNode (coset4Tuple x.queries q)) else 0) -
      if inactive (issuedOf fallback x) (ownRows j) then (if s = 0 then 1 else 0) else 0 := by
  set c := issuedOf fallback x
  set cx := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).re
  set cy := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).im
  rw [leftPhi112_mul_query cx cy _ q s j]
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
  have hcoset := lineBasis_mul4_coset m (x.queries q)
  have hct : (⟨(x.queries q).val / 4, by have := (x.queries q).isLt; omega⟩ : Fin 65536) =
      coset4Tuple x.queries q := rfl
  rw [hct] at hcoset
  by_cases hia : inactive c (ownRows j)
  · have hvec : (fun t : Fin 4 =>
        (Matrix.of fun (k j' : Fin 112) => balancedRaw c 0 (ownRows j') k) ⟨24 + 4 * q.val + t.val, by omega⟩ j) =
        (fun t : Fin 4 => raw c (ownRows j) ⟨24 + 4 * q.val + t.val, by omega⟩ -
          raw c 0 ⟨24 + 4 * q.val + t.val, by omega⟩) := by
      funext t; simp [balancedRaw, hia]
    rw [hvec, hphi_sub, hr, h0, hcoset, ite_eq_left hia]
    have hiff : ((0 : Fin 4) = s) ↔ (s = 0) := eq_comm
    simp [hiff]
  · have hvec : (fun t : Fin 4 =>
        (Matrix.of fun (k j' : Fin 112) => balancedRaw c 0 (ownRows j') k) ⟨24 + 4 * q.val + t.val, by omega⟩ j) =
        (fun t : Fin 4 => raw c (ownRows j) ⟨24 + 4 * q.val + t.val, by omega⟩) := by
      funext t; simp [balancedRaw, hia]
    rw [hvec, hr, hcoset, ite_eq_right hia, sub_zero]

theorem g4b_of_v1_b0_det_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hV1 : (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det ≠ 0)
    (hB0 : (g4bB0Mat fallback x).det ≠ 0) :
    PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x)) := by
  rw [PTOP.SearchRank.G4b_iff_linear]
  intro l _
  set c := issuedOf fallback x
  set cx := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).re
  set cy := fun q' : Fin 22 => (Native.circlePower (x.queries q').val).im
  set M : Matrix (Fin 112) (Fin 112) M31 := Matrix.of fun k j => balancedRaw c 0 (ownRows j) k
  change M.rank = 112
  apply rank_eq_of_left_mul_submatrix_det_ne_zero (leftPhi112 cx cy) M eR112 eC112
  apply block_upper4_det_ne_zero
  · intro s q j
    simp only [Matrix.submatrix_apply, eR112, Equiv.coe_fn_mk]
    have htm := g4bS0_tau_match j
    have he := phi112_balanced_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC112 (Sum.inl j))
      (g4bS0M.getD j.val 0) 0 (by simpa using htm.1) (by simpa using htm.2.1)
    rw [he]
    have h1 : (0 : Fin 4) ≠ ⟨s.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := h1.symm
    simp [h1, h2]
  · intro s t q j hst
    simp only [Matrix.submatrix_apply, eR112, Equiv.coe_fn_mk]
    have htm := g4bS123_tau_match t j
    have he := phi112_balanced_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC112 (Sum.inr (t, j)))
      (g4bV1M.getD j.val 0) ⟨t.val + 1, by omega⟩ htm.1 htm.2
    rw [he]
    have h1 : (⟨t.val + 1, by omega⟩ : Fin 4) ≠ ⟨s.val + 1, by omega⟩ := by
      intro h; apply hst; have hv := congrArg Fin.val h; dsimp at hv; exact (Fin.ext (by omega)).symm
    have h2 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, h2]
  · have hEq : (Matrix.of fun i j : Fin 46 =>
        ((leftPhi112 cx cy * M).submatrix eR112 eC112) (Sum.inl i) (Sum.inl j)) =
        g4bB0Mat fallback x := by
      apply Matrix.ext; intro i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, g4bB0Mat]
      have htm := g4bS0_tau_match j
      have hia_iff : inactive c (ownRows (eC112 (Sum.inl j))) ↔ g4bS0Inactive.getD j.val false = true := by
        rw [issuedOf_inactive_iff, R0P.copyInactiveRows, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        rw [← htm.2.2.2, decide_eq_true_eq]
      by_cases hi : i.val < 24
      · rw [dite_eq_left hi]
        have heR : eR112 (Sum.inl i) = ⟨i.val, by omega⟩ := by simp [eR112, hi]
        rw [heR, leftPhi112_mul_weight cx cy M ⟨i.val, hi⟩ (eC112 (Sum.inl j))]
        change balancedRaw c 0 (ownRows (eC112 (Sum.inl j))) ⟨i.val, by omega⟩ = _
        unfold balancedRaw
        by_cases hia : inactive c (ownRows (eC112 (Sum.inl j)))
        · rw [ite_eq_left hia, ite_eq_left (hia_iff.mp hia)]
          simp only [Pi.sub_apply, raw, dite_eq_left hi, ← limb_sub]
          rfl
        · rw [ite_eq_right hia, ite_eq_right (fun h => hia (hia_iff.mpr h))]
          simp only [raw, dite_eq_left hi]
          rfl
      · rw [dite_eq_right hi]
        have heR : eR112 (Sum.inl i) = ⟨24 + 4 * (i.val - 24) + (0 : Fin 4).val, by omega⟩ := by
          simp [eR112, hi]
        rw [heR]
        have he := phi112_balanced_query_entry fallback x ⟨i.val - 24, by omega⟩ 0 (eC112 (Sum.inl j))
          (g4bS0M.getD j.val 0) 0 (by simpa using htm.1) (by simpa using htm.2.1)
        rw [he]
        by_cases hia : inactive c (ownRows (eC112 (Sum.inl j)))
        · rw [ite_eq_left hia, ite_eq_left (hia_iff.mp hia)]; simp
        · rw [ite_eq_right hia, ite_eq_right (fun h => hia (hia_iff.mpr h))]; simp
    rw [hEq]; exact hB0
  · intro s
    have hEq : (Matrix.of fun q j : Fin 22 =>
        ((leftPhi112 cx cy * M).submatrix eR112 eC112) (Sum.inr (s, q)) (Sum.inr (s, j))) =
        g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q)) := by
      apply Matrix.ext; intro q j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, g4bV1Mat]
      have heR : eR112 (Sum.inr (s, q)) = ⟨24 + 4 * q.val + (s.val + 1), by omega⟩ := rfl
      rw [heR]
      have htm := g4bS123_tau_match s j
      have he := phi112_balanced_query_entry fallback x q ⟨s.val + 1, by omega⟩ (eC112 (Sum.inr (s, j)))
        (g4bV1M.getD j.val 0) ⟨s.val + 1, by omega⟩ htm.1 htm.2
      rw [he]
      have hne0 : (⟨s.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne0]
    rw [hEq]; exact hV1

/-! ## 3. `V1` (`22×22` over `M31`): degree `≤ 546`, witness check, and failure fraction bound -/

noncomputable def g4bV1Poly : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 22) M31) :=
  Matrix.of fun q j => linePolyMv (g4bV1M.getD j.val 0) (MvPolynomial.X q)

theorem g4bV1Poly_eval (v : Fin 22 → M31) :
    MvPolynomial.eval v g4bV1Poly.det = (g4bV1Mat v).det := by
  rw [RingHom.map_det (MvPolynomial.eval v) g4bV1Poly]
  congr 1
  ext q j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, g4bV1Poly, g4bV1Mat, Matrix.of_apply]
  have h := linePolyMv_eval (RingHom.id M31) v (g4bV1M.getD j.val 0) (MvPolynomial.X q)
  simpa using h

theorem g4bV1Poly_det_deg : g4bV1Poly.det.totalDegree ≤ 546 := by
  have hcol : ∀ (q j : Fin 22), (g4bV1Poly q j).totalDegree ≤ g4bV1M.getD j.val 0 := by
    intro q j
    simp only [g4bV1Poly, Matrix.of_apply]
    have hx : (MvPolynomial.X q : MvPolynomial (Fin 22) M31).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (linePolyMv_totalDegree (g4bV1M.getD j.val 0) (MvPolynomial.X q)).trans
      (by simpa using Nat.mul_le_mul_left (g4bV1M.getD j.val 0) hx)
  have hsum : (∑ j : Fin 22, g4bV1M.getD j.val 0) = 546 := by decide
  exact (totalDegree_det_le_columns g4bV1Poly (fun j => g4bV1M.getD j.val 0) hcol).trans_eq hsum

private theorem lineBasisNat_g4b_cast (n x : ℕ) (hn : n < 1024) :
    (AspisG35.G4bCert.lineBasisNat n x : M31) = PTOP.ProtocolRecords.lineBasis n (x : M31) := by
  have haux : ∀ (fuel k y : ℕ), k < 2 ^ fuel →
      (AspisG35.G4bCert.lineBasisNatAux fuel k y : M31) = PTOP.ProtocolRecords.lineBasis k (y : M31) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k y hk
      have hk0 : k = 0 := by omega
      subst hk0; simp [AspisG35.G4bCert.lineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
    | succ f ih =>
      intro k y hk
      rw [AspisG35.G4bCert.lineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hlt : k / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        change ((AspisG35.G4bCert.mulP _ _ : ℕ) : M31) = _
        have hmul : ∀ a b : ℕ, (AspisG35.G4bCert.mulP a b : M31) = (a : M31) * (b : M31) := mulP_cast
        have hsub : ∀ a b : ℕ, (AspisG35.G4bCert.subP a b : M31) = (a : M31) - (b : M31) := subP_cast
        rw [hmul, ih (k / 2) _ hlt, hsub, hmul, hmul]
        have hnx : ((2 : ℕ) : M31) * ((y : M31) * (y : M31)) - ((1 : ℕ) : M31) =
            2 * (y : M31) * (y : M31) - 1 := by norm_num; ring
        rw [hnx]
        by_cases hev : k % 2 = 0
        · simp [hev]
        · simp only [hev, ↓reduceIte, ZMod.natCast_mod]
  exact haux 11 n x (by omega)

theorem g4bV1Poly_det_ne_zero : g4bV1Poly.det ≠ 0 := by
  intro h0
  have hev : (g4bV1Mat (fun q => ((2 + q.val : ℕ) : M31))).det = 0 := by
    rw [← g4bV1Poly_eval, h0, map_zero]
  have hmat : g4bV1Mat (fun q => ((2 + q.val : ℕ) : M31)) =
      Matrix.of fun q j : Fin 22 => (((g4bV1A.getD q.val []).getD j.val 0 : ℕ) : M31) := by
    ext q j
    simp only [g4bV1Mat, Matrix.of_apply]
    have hnat : (g4bV1A.getD q.val []).getD j.val 0 =
        AspisG35.G4bCert.lineBasisNat (g4bV1M.getD j.val 0) (2 + q.val) := by
      have hall := g4bV1A_nat_ok
      rw [List.all_eq_true] at hall
      have hq := hall q.val (List.mem_range.mpr q.isLt)
      unfold checkV1NatRow at hq
      rw [List.all_eq_true] at hq
      have hj := hq j.val (List.mem_range.mpr j.isLt)
      exact beq_iff_eq.mp hj
    have hm_lt : g4bV1M.getD j.val 0 < 1024 := by
      have : ∀ k : Fin 22, g4bV1M.getD k.val 0 < 1024 := by decide
      exact this j
    rw [hnat, lineBasisNat_g4b_cast _ _ hm_lt]
  have hne : (Matrix.of fun q j : Fin 22 => (((g4bV1A.getD q.val []).getD j.val 0 : ℕ) : M31)).det ≠ 0 := by
    have hd := g4bV1_dims
    have hA : ∀ i : Fin 22, (g4bV1A.getD i.val []).length = 22 := by
      intro i
      have hi := (List.all_eq_true.mp hd.2.2) i.val (List.mem_range.mpr i.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      exact hi.1
    have hBT : ∀ j : Fin 22, (g4bV1BT.getD j.val []).length = 22 := by
      intro j
      have hj := (List.all_eq_true.mp hd.2.2) j.val (List.mem_range.mpr j.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      exact hj.2
    exact det_ne_zero_of_list_inv (P := 2147483647) g4bV1A g4bV1BT hA hBT g4bV1_ok
  rw [hmat] at hev
  exact hne hev

private theorem card_filter_dec_irrel {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1; ext x; simp

private theorem card_filter_comp_le_piFinset_image {K : Type*} {n N : ℕ} [DecidableEq K]
    (f : Fin N → K) (hf : Function.Injective f)
    (Q : (Fin n → K) → Prop) [DecidablePred Q]
    [DecidablePred (fun c : Fin n → Fin N => Q (fun i => f (c i)))] :
    (Finset.univ.filter (fun c : Fin n → Fin N => Q (fun i => f (c i)))).card ≤
      ((Fintype.piFinset (fun _ : Fin n => Finset.univ.image f)).filter Q).card := by
  let g : (Fin n → Fin N) → (Fin n → K) := fun c i => f (c i)
  have hg_inj : Function.Injective g := fun c₁ c₂ h => funext fun i => hf (congrFun h i)
  refine Finset.card_le_card_of_injOn g ?_ (fun _ _ _ _ h => hg_inj h)
  intro c hc
  rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
  exact ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem f (Finset.mem_univ (c i)), hc.2⟩

private theorem failFrac_coset4_sz_le (f : Fin 65536 → M31) (hf : Function.Injective f)
    (P : MvPolynomial (Fin 22) M31) (d : ℕ) (hdeg : P.totalDegree ≤ d) (hne : P ≠ 0) :
    failFrac (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d : NNRat) / 65536) := by
  let S4 : Finset M31 := Finset.univ.image f
  have hS4_card : S4.card = 65536 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hne S4
  have hsz_d :
      (((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
        (fun v => MvPolynomial.eval v P = 0)).card : NNRat) / (65536 : NNRat) ^ 22 ≤
        (d : NNRat) / 65536 := by
    rw [hS4_card] at hsz
    rw [card_filter_dec_irrel (Fintype.piFinset (fun _ : Fin 22 => S4)) (fun v => MvPolynomial.eval v P = 0) _ _]
    exact hsz.trans (div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))
  have h65536pos : (0 : NNRat) < (65536 : NNRat) ^ 22 := pow_pos (by norm_num) 22
  have hbox_le :
      (((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
        (fun v => MvPolynomial.eval v P = 0)).card : NNRat) ≤
        ((d : NNRat) / 65536) * (65536 : NNRat) ^ 22 :=
    (div_le_iff₀ h65536pos).mp hsz_d
  have hcard_emb :
      (Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
        MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0)).card ≤
      4 ^ 22 * ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
        (fun v => MvPolynomial.eval v P = 0)).card := by
    have h1 := coset4_emb_card_le (fun c : Fin 22 → Fin 65536 =>
      MvPolynomial.eval (fun i => f (c i)) P = 0)
    rw [card_filter_dec_irrel Finset.univ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0) _ _]
    refine h1.trans (Nat.mul_le_mul_left (4 ^ 22) ?_)
    rw [card_filter_dec_irrel Finset.univ (fun c : Fin 22 → Fin 65536 =>
      MvPolynomial.eval (fun i => f (c i)) P = 0) _ _]
    exact card_filter_comp_le_piFinset_image f hf (fun v => MvPolynomial.eval v P = 0)
  unfold failFrac
  have htot : (Fintype.card (Fin 22 ↪ Fin (4 * 65536)) : NNRat) =
      ((Nat.descFactorial 262144 22 : ℕ) : NNRat) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [htot]
  set D22 : NNRat := ((Nat.descFactorial 262144 22 : ℕ) : NNRat)
  set N22 : NNRat := (262144 : NNRat) ^ 22
  have hDpos : (0 : NNRat) < D22 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide))
  have h4 : (4 : NNRat) ^ 22 * (65536 : NNRat) ^ 22 = N22 := by
    dsimp only [N22]; rw [← mul_pow]; norm_num
  have hnum : ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (coset4Tuple q i)) P = 0)).card : NNRat) ≤
      ((d : NNRat) / 65536) * N22 := by
    calc ((Finset.univ.filter _).card : NNRat)
        ≤ (4 : NNRat) ^ 22 * (((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
            (fun v => MvPolynomial.eval v P = 0)).card : NNRat) := by exact_mod_cast hcard_emb
      _ ≤ (4 : NNRat) ^ 22 * (((d : NNRat) / 65536) * (65536 : NNRat) ^ 22) :=
          mul_le_mul_of_nonneg_left hbox_le (by positivity)
      _ = ((d : NNRat) / 65536) * N22 := by rw [mul_left_comm, h4]
  calc ((Finset.univ.filter _).card : NNRat) / D22
      ≤ (((d : NNRat) / 65536) * N22) / D22 := div_le_div_of_nonneg_right hnum (le_of_lt hDpos)
    _ = (N22 / D22) * ((d : NNRat) / 65536) := by rw [mul_div_assoc, mul_comm]
    _ ≤ ((1001 : NNRat) / 1000) * ((d : NNRat) / 65536) :=
        mul_le_mul_of_nonneg_right emb_prod_ratio_262144_22 (by positivity)

theorem g4b_v1_real_failFrac_le :
    failFrac (fun x : AttemptChallenge =>
      (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det = 0) ≤
      ((1001 : NNRat) / 1000) * ((546 : NNRat) / 65536) := by
  rw [failFrac_of_queries (fun q => (g4bV1Mat (fun i => cosetNode (coset4Tuple q i))).det = 0)]
  rw [failFrac_congr _ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
    MvPolynomial.eval (fun i => cosetNode (coset4Tuple q i)) g4bV1Poly.det = 0) fun q => by
      rw [g4bV1Poly_eval]]
  exact (failFrac_dec_irrel _ _ _).trans_le
    (failFrac_coset4_sz_le cosetNode cosetNode_injective g4bV1Poly.det 546
      g4bV1Poly_det_deg g4bV1Poly_det_ne_zero)

/-! ## 4. `B0` (`46×46` over `M31`): two-block polynomial, degrees `(1008, 8216)`, witness, and bound -/

noncomputable def g4bWeightQPoly (k : Fin 6) (j : Fin 46) : ChalQPoly :=
  let m := g4bS0M.getD j.val 0
  let r := g4bS0Row.getD j.val 0
  let ia := g4bS0Inactive.getD j.val false
  match k.val with
  | 0 => if ia then qEqPoly r qAlpha - qEqPoly 0 qAlpha else qEqPoly r qAlpha
  | 1 => if ia then qEqPoly r qSuccPoint - qEqPoly 0 qSuccPoint else qEqPoly r qSuccPoint
  | 2 => if ia then qEqPoly r qXor12Point - qEqPoly 0 qXor12Point else qEqPoly r qXor12Point
  | 3 => if ia then qExtraPoly (16 * m) - qExtraPoly 0 else qExtraPoly (16 * m)
  | 4 =>
    let f : Polynomial ℤ := if ia then linePolyUniZ (4 * m) - 1 else linePolyUniZ (4 * m)
    clearedLinePolyGen f 244 qT0
  | _ =>
    let f : Polynomial ℤ := if ia then linePolyUniZ (4 * m) - 1 else linePolyUniZ (4 * m)
    clearedLinePolyGen f 244 qT1

noncomputable def g4bB0Poly :
    Matrix (Fin 46) (Fin 46) (MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) :=
  Matrix.of fun i j =>
    if h : i.val < 24 then
      MvPolynomial.C ((g4bWeightQPoly ⟨i.val / 4, by omega⟩ j).limb ⟨i.val % 4, by omega⟩)
    else
      let q : Fin 22 := ⟨i.val - 24, by omega⟩
      let m := g4bS0M.getD j.val 0
      let ia := g4bS0Inactive.getD j.val false
      if ia then linePolyMv m (MvPolynomial.X q) - 1 else linePolyMv m (MvPolynomial.X q)

theorem g4bB0Poly_totalDegree : g4bB0Poly.det.totalDegree ≤ 1008 := by
  let rowActive : Fin 46 → Bool := fun i => decide (24 ≤ i.val)
  let colDeg : Fin 46 → ℕ := fun j => g4bS0M.getD j.val 0
  let B : Finset (Fin 46) := Finset.univ.filter (fun j : Fin 46 => j.val < 24)
  have hact : (Finset.univ.filter (fun i : Fin 46 => rowActive i = true)).card = 46 - B.card := by decide
  have hlo : ∀ j ∈ B, colDeg j ≤ 31 := by decide
  have hhi : ∀ j ∉ B, 31 ≤ colDeg j := by decide
  have hsum : (∑ j ∈ Bᶜ, colDeg j) = 1008 := by decide
  rw [← hsum]
  refine det_totalDegree_le_topK g4bB0Poly rowActive colDeg B 31 hact hlo hhi ?_ ?_
  · intro i j hi
    have hlt : i.val < 24 := by simp [rowActive] at hi; omega
    simp only [g4bB0Poly, Matrix.of_apply, dite_eq_left hlt, MvPolynomial.totalDegree_C]
  · intro i j hi
    have hge : 24 ≤ i.val := by simpa [rowActive] using hi
    simp only [g4bB0Poly, Matrix.of_apply, dite_eq_right (show ¬ i.val < 24 by omega)]
    have hx : (MvPolynomial.X (⟨i.val - 24, by omega⟩ : Fin 22) :
        MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have hlp : (linePolyMv (g4bS0M.getD j.val 0)
        (MvPolynomial.X (⟨i.val - 24, by omega⟩ : Fin 22) :
          MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31))).totalDegree ≤ colDeg j :=
      (linePolyMv_totalDegree _ _).trans (by simpa [colDeg] using Nat.mul_le_mul_left (colDeg j) hx)
    split_ifs
    · rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hlp ?_)
      have h1 : (-1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)).totalDegree ≤ 0 := by
        rw [show (-1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) = MvPolynomial.C (-1) by simp]
        simp
      exact h1.trans (Nat.zero_le _)
    · exact hlp

theorem g4bB0Poly_coeffDeg : coeffDeg g4bB0Poly.det ≤ 8216 := by
  let rowDeg : Fin 46 → ℕ := fun i =>
    if i.val < 4 then 10
    else if i.val < 8 then 55
    else if i.val < 12 then 10
    else if i.val < 16 then 27
    else if i.val < 24 then 976
    else 0
  have hsum : ∑ i : Fin 46, rowDeg i = 8216 := by decide
  refine (det_coeffDeg_le_rows g4bB0Poly rowDeg fun i j => ?_).trans_eq hsum
  simp only [g4bB0Poly, Matrix.of_apply]
  by_cases hi : i.val < 24
  · rw [dite_eq_left hi]
    refine (coeffDeg_C _).trans ((totalDegree_qLimb_le _ _).trans ?_)
    unfold g4bWeightQPoly
    have h4 : i.val / 4 = 0 ∨ i.val / 4 = 1 ∨ i.val / 4 = 2 ∨ i.val / 4 = 3 ∨
        i.val / 4 = 4 ∨ i.val / 4 = 5 := by omega
    rcases h4 with hk | hk | hk | hk | hk | hk
    · have hrd : rowDeg i = 10 := by simp [rowDeg, show i.val < 4 by omega]
      rw [hrd]; simp only [hk]
      have hd : ∀ r, qdeg (qEqPoly r qAlpha) ≤ 10 := fun r =>
        (qdeg_qEqPoly r qAlpha (fun _ => 1) fun c => qdeg_qVar _).trans (by simp)
      split_ifs
      · exact (qdeg_sub_le _ _).trans (max_le (hd _) (hd _))
      · exact hd _
    · have hrd : rowDeg i = 55 := by
        simp [rowDeg, show ¬ i.val < 4 by omega, show i.val < 8 by omega]
      rw [hrd]; simp only [hk]
      have hd : ∀ r, qdeg (qEqPoly r qSuccPoint) ≤ 55 := fun r =>
        (qdeg_qEqPoly r qSuccPoint (fun c => 10 - c.val) qdeg_qSuccPoint).trans (by decide)
      split_ifs
      · exact (qdeg_sub_le _ _).trans (max_le (hd _) (hd _))
      · exact hd _
    · have hrd : rowDeg i = 10 := by
        simp [rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega, show i.val < 12 by omega]
      rw [hrd]; simp only [hk]
      have hd : ∀ r, qdeg (qEqPoly r qXor12Point) ≤ 10 := fun r =>
        (qdeg_qEqPoly r qXor12Point (fun _ => 1) qdeg_qXor12Point).trans (by simp)
      split_ifs
      · exact (qdeg_sub_le _ _).trans (max_le (hd _) (hd _))
      · exact hd _
    · have hrd : rowDeg i = 27 := by
        simp [rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
          show ¬ i.val < 12 by omega, show i.val < 16 by omega]
      rw [hrd]; simp only [hk]
      split_ifs
      · exact (qdeg_sub_le _ _).trans (max_le (qdeg_qExtraPoly _) (qdeg_qExtraPoly _))
      · exact qdeg_qExtraPoly _
    · have hrd : rowDeg i = 976 := by
        simp [rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
          show ¬ i.val < 12 by omega, show ¬ i.val < 16 by omega, show i.val < 24 by omega]
      rw [hrd]; simp only [hk]
      exact (qdeg_clearedLinePolyGen _ 244 qT0 (qdeg_qVar _)).trans (by omega)
    · have hrd : rowDeg i = 976 := by
        simp [rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
          show ¬ i.val < 12 by omega, show ¬ i.val < 16 by omega, show i.val < 24 by omega]
      rw [hrd]; simp only [hk]
      exact (qdeg_clearedLinePolyGen _ 244 qT1 (qdeg_qVar _)).trans (by omega)
  · rw [dite_eq_right hi]
    have hrd : rowDeg i = 0 := by
      simp [rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, show ¬ i.val < 16 by omega, show ¬ i.val < 24 by omega]
    rw [hrd]
    have hlp : coeffDeg (linePolyMv (g4bS0M.getD j.val 0)
        (MvPolynomial.X (⟨i.val - 24, by omega⟩ : Fin 22) :
          MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31))) = 0 :=
      linePolyMv_coeffDeg_zero _ _ (coeffDeg_X _)
    split_ifs
    · have h1 : coeffDeg (1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) ≤ 0 := by
        rw [show (1 : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) = MvPolynomial.C 1 by simp]
        exact (coeffDeg_C _).trans (by simp)
      exact (coeffDeg_sub _ _).trans (max_le (le_of_eq hlp) h1)
    · exact le_of_eq hlp

private noncomputable def evalTwoHom (v : Fin 22 → M31) (y : Fin 48 → M31) :
    MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31) →+* M31 :=
  (MvPolynomial.eval v).comp (MvPolynomial.map (MvPolynomial.eval y))

private theorem evalTwoHom_apply (v : Fin 22 → M31) (y : Fin 48 → M31)
    (p : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) :
    evalTwoHom v y p = evalTwo v y p := rfl

private theorem evalTwo_C_m31 (v : Fin 22 → M31) (y : Fin 48 → M31) (p : MvPolynomial (Fin 48) M31) :
    evalTwo v y (MvPolynomial.C p) = MvPolynomial.eval y p := by
  unfold evalTwo
  simp [MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem evalTwo_linePolyMv_m31 (v : Fin 22 → M31) (y : Fin 48 → M31) (m : ℕ) (q : Fin 22) :
    evalTwo v y (linePolyMv m (MvPolynomial.X q)) = PTOP.ProtocolRecords.lineBasis m (v q) := by
  have h1 : ∀ (k : ℕ) (p : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)),
      evalTwo v y (linePolyMv k p) = PTOP.ProtocolRecords.lineBasis k (evalTwo v y p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p
      conv_lhs => rw [linePolyMv]
      conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
      by_cases hk : k = 0
      · simp [hk, evalTwo]
      · rw [dite_eq_right hk, ite_eq_right hk]
        change evalTwoHom v y _ = _
        rw [map_mul, evalTwoHom_apply, evalTwoHom_apply,
            ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))]
        have harg : evalTwo v y (2 * p * p - 1) = 2 * evalTwo v y p * evalTwo v y p - 1 := by
          rw [← evalTwoHom_apply, map_sub, map_mul, map_mul, map_ofNat, map_one, evalTwoHom_apply]
        rw [harg]
        by_cases hm : k % 2 = 0
        · simp only [hm, ↓reduceIte, ← evalTwoHom_apply, map_one, one_mul]
        · simp only [hm, ↓reduceIte]
  rw [h1]
  have hx : evalTwo v y (MvPolynomial.X q) = v q := by
    unfold evalTwo; simp [MvPolynomial.map_X, MvPolynomial.eval_X]
  rw [hx]

private theorem g4bS0M_le_61 : ∀ j : Fin 46, g4bS0M.getD j.val 0 ≤ 61 := by decide

private theorem g4bB0Poly_eval_lt16 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (i : Fin 46) (j : Fin 46) (hi16 : i.val < 16) :
    evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (g4bB0Poly i j) =
      g4bB0Mat fallback x i j := by
  have hi24 : i.val < 24 := by omega
  have htm := g4bS0_tau_match j
  have hrow_eq : ownRows (eC112 (Sum.inl j)) = ⟨g4bS0Row.getD j.val 0, by omega⟩ :=
    Fin.ext htm.2.2.1.symm
  simp only [g4bB0Poly, Matrix.of_apply, dite_eq_left hi24]
  change evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (MvPolynomial.C _) = _
  rw [evalTwo_C_m31, ← limb_qEvalM]
  simp only [g4bB0Mat, Matrix.of_apply, dite_eq_left hi24]
  congr 1
  unfold g4bWeightQPoly
  have hk4 : i.val / 4 = 0 ∨ i.val / 4 = 1 ∨ i.val / 4 = 2 ∨ i.val / 4 = 3 := by omega
  rcases hk4 with hk | hk | hk | hk
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkind, hrow_eq, rawWeight_eval_1, rawWeight_eval_1]
    simp only [hk]
    split_ifs <;> simp [map_sub]
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkind, hrow_eq, rawWeight_eval_2, rawWeight_eval_2]
    simp only [hk]
    split_ifs <;> simp [map_sub]
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkind, hrow_eq, rawWeight_eval_3, rawWeight_eval_3]
    simp only [hk]
    split_ifs <;> simp [map_sub]
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨4, by omega⟩ := Fin.ext (by dsimp; omega)
    have h4r := rawWeight_eval_4 fallback x ⟨16 * g4bS0M.getD j.val 0, htm.1⟩
      (ownRows (eC112 (Sum.inl j))) htm.2.1
    have h40 := rawWeight_eval_4 fallback x 0 0 (by decide)
    simp only [hk, hkind, h4r, h40]
    split_ifs <;> simp [map_sub]

private theorem g4bB0Poly_eval_circle (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (tp : QM31) (htp : 1 + tp ^ 2 ≠ 0)
    (hzx : (issuedOf fallback x).zx p = (1 - tp ^ 2) / (1 + tp ^ 2))
    (j : Fin 46) :
    let m := g4bS0M.getD j.val 0
    let ia := g4bS0Inactive.getD j.val false
    let f := if ia then linePolyUniZ (4 * m) - 1 else linePolyUniZ (4 * m)
    clearedLinePolyGen f 244 tp =
      (1 + tp ^ 2) ^ (2 * 244) *
        (if ia then
          rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ (ownRows (eC112 (Sum.inl j))) -
            rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ 0
        else rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ (ownRows (eC112 (Sum.inl j)))) := by
  dsimp only
  have htm := g4bS0_tau_match j
  have hm_le : g4bS0M.getD j.val 0 ≤ 61 := g4bS0M_le_61 j
  have hdeg_f : (if g4bS0Inactive.getD j.val false then
      linePolyUniZ (4 * g4bS0M.getD j.val 0) - 1 else linePolyUniZ (4 * g4bS0M.getD j.val 0)).natDegree ≤ 244 := by
    split_ifs
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((linePolyUniZ_natDegree_le _).trans (by omega)) (by simp))
    · exact (linePolyUniZ_natDegree_le _).trans (by omega)
  rw [clearedLinePolyGen_eval_field _ 244 hdeg_f tp htp]
  have hrw := rawWeight_eval_circle fallback x p ⟨16 * g4bS0M.getD j.val 0, htm.1⟩
    (ownRows (eC112 (Sum.inl j))) htm.2.1
  have hrw0 := rawWeight_eval_circle fallback x p 0 0 (by decide)
  have h2u : 2 * ((1 - tp ^ 2) / (1 + tp ^ 2)) ^ 2 - 1 =
      2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1 := by
    rw [hzx]; ring
  have hlb0 : PTOP.ProtocolRecords.lineBasis 0 (2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1) = 1 := by
    rw [PTOP.ProtocolRecords.lineBasis]; simp
  have hdiv4 : (16 * g4bS0M.getD j.val 0) / 4 = 4 * g4bS0M.getD j.val 0 := by omega
  have hmod4 : (16 * g4bS0M.getD j.val 0) % 4 = 0 := by omega
  simp only [hmod4, hdiv4, one_mul] at hrw
  simp only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, one_mul, hlb0] at hrw0
  apply congrArg ((1 + tp ^ 2) ^ (2 * 244) * ·)
  split_ifs
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one,
      h2u, linePolyUniZ_eval_qm31, hrw, hrw0]
  · simp only [h2u, linePolyUniZ_eval_qm31, hrw]

private theorem issuedOf_zx_param (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (tp : QM31) (htp : 1 + tp ^ 2 ≠ 0)
    (hp : (if p = 0 then x.t0 else x.t1) = tp) :
    (issuedOf fallback x).zx p = (1 - tp ^ 2) / (1 + tp ^ 2) := by
  rw [issuedOf_zx fallback x p]
  by_cases hp0 : p = 0
  · rw [if_pos hp0] at hp ⊢; rw [hp]; unfold circleOf; simp [htp]
  · rw [if_neg hp0] at hp ⊢; rw [hp]; unfold circleOf; simp [htp]

private theorem g4bB0Poly_eval_16_19 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (D0 D1 : QM31) (hD0 : D0 = (1 + x.t0 ^ 2) ^ (2 * 244))
    (i : Fin 46) (j : Fin 46) (hi16 : ¬ i.val < 16) (hi20 : i.val < 20) :
    evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (g4bB0Poly i j) =
      (QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * g4bB0Mat fallback x) i j := by
  have hi24 : i.val < 24 := by omega
  have hi_eq : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
  conv_rhs => rw [hi_eq]
  rw [QRing.blockDiagClear46_mul_16_19 _ _ _ ⟨i.val - 16, by omega⟩ j]
  have hvec : (fun t : Fin 4 => g4bB0Mat fallback x ⟨16 + t.val, by omega⟩ j) =
      limb (if g4bS0Inactive.getD j.val false then
        rawWeight (issuedOf fallback x) ⟨5, by omega⟩ (ownRows (eC112 (Sum.inl j))) -
          rawWeight (issuedOf fallback x) ⟨5, by omega⟩ 0
      else rawWeight (issuedOf fallback x) ⟨5, by omega⟩ (ownRows (eC112 (Sum.inl j)))) := by
    funext t
    simp only [g4bB0Mat, Matrix.of_apply, dite_eq_left (show 16 + t.val < 24 by omega)]
    have hk : (⟨1 + (16 + t.val) / 4, by omega⟩ : Fin 7) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl : (⟨(16 + t.val) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hk, hl]
  rw [hvec, mulMat4_qm31_mulVec]
  simp only [g4bB0Poly, Matrix.of_apply, dite_eq_left hi24]
  change evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (MvPolynomial.C _) = _
  rw [evalTwo_C_m31, ← limb_qEvalM]
  have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 16, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hl_eq]; congr 1
  have hk_eq : i.val / 4 = 4 := by omega
  unfold g4bWeightQPoly
  simp only [hk_eq]
  rw [clearedLinePolyGen_map, qEvalM_qT0_of_x, hD0]
  exact g4bB0Poly_eval_circle fallback x 0 x.t0 ht0
    (issuedOf_zx_param fallback x 0 x.t0 ht0 rfl) j

private theorem g4bB0Poly_eval_20_23 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht1 : 1 + x.t1 ^ 2 ≠ 0) (D0 D1 : QM31) (hD1 : D1 = (1 + x.t1 ^ 2) ^ (2 * 244))
    (i : Fin 46) (j : Fin 46) (hi20 : ¬ i.val < 20) (hi24 : i.val < 24) :
    evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (g4bB0Poly i j) =
      (QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * g4bB0Mat fallback x) i j := by
  have hi_eq : i = ⟨20 + (i.val - 20), by omega⟩ := Fin.ext (by dsimp; omega)
  conv_rhs => rw [hi_eq]
  rw [QRing.blockDiagClear46_mul_20_23 _ _ _ ⟨i.val - 20, by omega⟩ j]
  have hvec : (fun t : Fin 4 => g4bB0Mat fallback x ⟨20 + t.val, by omega⟩ j) =
      limb (if g4bS0Inactive.getD j.val false then
        rawWeight (issuedOf fallback x) ⟨6, by omega⟩ (ownRows (eC112 (Sum.inl j))) -
          rawWeight (issuedOf fallback x) ⟨6, by omega⟩ 0
      else rawWeight (issuedOf fallback x) ⟨6, by omega⟩ (ownRows (eC112 (Sum.inl j)))) := by
    funext t
    simp only [g4bB0Mat, Matrix.of_apply, dite_eq_left (show 20 + t.val < 24 by omega)]
    have hk : (⟨1 + (20 + t.val) / 4, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl : (⟨(20 + t.val) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hk, hl]
  rw [hvec, mulMat4_qm31_mulVec]
  simp only [g4bB0Poly, Matrix.of_apply, dite_eq_left hi24]
  change evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (MvPolynomial.C _) = _
  rw [evalTwo_C_m31, ← limb_qEvalM]
  have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 20, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hl_eq]; congr 1
  have hk_eq : i.val / 4 = 5 := by omega
  unfold g4bWeightQPoly
  simp only [hk_eq]
  rw [clearedLinePolyGen_map, qEvalM_qT1_of_x, hD1]
  exact g4bB0Poly_eval_circle fallback x 1 x.t1 ht1
    (issuedOf_zx_param fallback x 1 x.t1 ht1 rfl) j

private theorem g4bB0Poly_eval_ge24 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (D0 D1 : QM31) (i : Fin 46) (j : Fin 46) (hi24 : ¬ i.val < 24) :
    evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) (g4bB0Poly i j) =
      (QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * g4bB0Mat fallback x) i j := by
  rw [QRing.blockDiagClear46_mul_ge24 _ _ _ _ _ (by omega)]
  simp only [g4bB0Poly, g4bB0Mat, Matrix.of_apply, dite_eq_right hi24]
  split_ifs
  · rw [← evalTwoHom_apply, map_sub, map_one, evalTwoHom_apply]
    exact congrArg (· - 1) (evalTwo_linePolyMv_m31 _ _ _ _)
  · exact evalTwo_linePolyMv_m31 _ _ _ _

theorem g4bB0Poly_eval_det (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (ht1 : 1 + x.t1 ^ 2 ≠ 0) :
    evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) g4bB0Poly.det =
      (QRing.blockDiagClear46
        (qm31Equiv.symm ((1 + x.t0 ^ 2) ^ (2 * 244)))
        (qm31Equiv.symm ((1 + x.t1 ^ 2) ^ (2 * 244)))).det *
      (g4bB0Mat fallback x).det := by
  set v := fun q : Fin 22 => cosetNode (coset4Tuple x.queries q)
  set y := limbVec48Of x
  set D0 : QM31 := (1 + x.t0 ^ 2) ^ (2 * 244)
  set D1 : QM31 := (1 + x.t1 ^ 2) ^ (2 * 244)
  set L := QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
  have hmat : g4bB0Poly.map (evalTwoHom v y) = L * g4bB0Mat fallback x := by
    ext i j
    rw [Matrix.map_apply, evalTwoHom_apply]
    by_cases hi16 : i.val < 16
    · rw [QRing.blockDiagClear46_mul_lt16 _ _ _ _ _ hi16]
      exact g4bB0Poly_eval_lt16 fallback x i j hi16
    · by_cases hi20 : i.val < 20
      · exact g4bB0Poly_eval_16_19 fallback x ht0 D0 D1 rfl i j hi16 hi20
      · by_cases hi24 : i.val < 24
        · exact g4bB0Poly_eval_20_23 fallback x ht1 D0 D1 rfl i j hi20 hi24
        · exact g4bB0Poly_eval_ge24 fallback x D0 D1 i j hi24
  rw [← Matrix.det_mul, ← hmat, ← evalTwoHom_apply, ← map_det_eq (evalTwoHom v y) g4bB0Poly]

/-! ## 5. Witness nonvanishing of `g4bB0Poly.det` from row-split certificates `g4bB0_ok_0..11` -/

private def witY48 : Fin 48 → M31 :=
  chal12To48Equiv fun k =>
    if h : k.val < 10 then qNatToQM31 (witAlphaNat k.val)
    else if k.val = 10 then qNatToQM31 witT0Nat
    else qNatToQM31 witT1Nat

private def witV22 : Fin 22 → M31 := fun q => ((2 + q.val : ℕ) : M31)

private theorem qAddNat_cast (x y : QNat4) : qNatToQM31 (qAddNat x y) = qNatToQM31 x + qNatToQM31 y :=
  qNat_add_cast x y

private theorem qSubNat_cast (x y : QNat4) : qNatToQM31 (qSubNat x y) = qNatToQM31 x - qNatToQM31 y :=
  qNat_sub_cast x y

private theorem qMulNat_cast (x y : QNat4) : qNatToQM31 (qMulNat x y) = qNatToQM31 x * qNatToQM31 y :=
  qNat_mul_cast x y

private theorem qPowNat_cast (x : QNat4) : ∀ n : ℕ,
    qNatToQM31 (qPowNat x n) = qNatToQM31 x ^ n
  | 0 => by simp [qPowNat, qOneNat, qNatToQM31]
  | n + 1 => by
    rw [qPowNat, pow_succ, ← qPowNat_cast x n]
    exact qMulNat_cast _ _

private theorem qNatToQM31_nat (n : ℕ) : qNatToQM31 (n, 0, 0, 0) = (n : QM31) := by
  have hq : ∀ k : ℕ, (k : QRing M31) = ⟨(k : M31), 0, 0, 0⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih]
      apply QRing.ext <;> simp [Nat.cast_succ] <;> rfl
  rw [← map_natCast qm31Equiv n, hq n]
  rfl

private theorem qLineBasisNat_cast (n : ℕ) (x : QNat4) (hn : n < 1024) :
    qNatToQM31 (qLineBasisNat n x) = PTOP.ProtocolRecords.lineBasis n (qNatToQM31 x) := by
  have haux : ∀ (fuel k : ℕ) (y : QNat4), k < 2 ^ fuel →
      qNatToQM31 (qLineBasisNatAux fuel k y) = PTOP.ProtocolRecords.lineBasis k (qNatToQM31 y) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k y hk
      have hk0 : k = 0 := by omega
      subst hk0
      unfold qLineBasisNatAux qOneNat qNatToQM31 PTOP.ProtocolRecords.lineBasis
      simp
    | succ f ih =>
      intro k y hk
      rw [qLineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
      by_cases hk0 : k = 0
      · subst hk0; unfold qOneNat qNatToQM31; simp
      · simp only [hk0, ↓reduceIte]
        have hlt : k / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        rw [qMulNat_cast, ih (k / 2) _ hlt, qSubNat_cast, qMulNat_cast, qMulNat_cast]
        have h2 : qNatToQM31 (2, 0, 0, 0) = (2 : QM31) := by
          simpa using qNatToQM31_nat 2
        have h1 : qNatToQM31 qOneNat = (1 : QM31) := rfl
        rw [h2, h1, show (2 : QM31) * (qNatToQM31 y * qNatToQM31 y) - 1 =
            2 * qNatToQM31 y * qNatToQM31 y - 1 by ring]
        by_cases hev : k % 2 = 0
        · simp [hev, h1]
        · simp [hev]
  exact haux 11 n x (by omega)

private theorem qEvalM_wit_qAlpha (i : Fin 10) :
    qEvalM witY48 (qAlpha i) = qNatToQM31 (witAlphaNat i.val) := by
  unfold qAlpha witY48
  rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]
  simp [i.isLt]

private theorem qEvalM_wit_qT0 : qEvalM witY48 qT0 = qNatToQM31 witT0Nat := by
  unfold qT0 witY48; rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]; simp

private theorem qEvalM_wit_qT1 : qEvalM witY48 qT1 = qNatToQM31 witT1Nat := by
  unfold qT1 witY48; rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]; simp

private theorem qSuccCarryNat_wit_cast : ∀ k : ℕ, k ≤ 10 →
    qNatToQM31 (qSuccCarryNat k) = qEvalM witY48 (qSuccCarry k)
  | 0, _ => by simp [qSuccCarryNat, qSuccCarry, qOneNat, qNatToQM31]
  | k + 1, hk => by
    simp only [qSuccCarryNat, qSuccCarry, show k < 10 by omega, ↓reduceDIte, map_mul]
    rw [qMulNat_cast, qSuccCarryNat_wit_cast k (by omega), qEvalM_wit_qAlpha]

private theorem qSuccPointNat_wit_cast (c : Fin 10) :
    qNatToQM31 (qSuccPointNat c.val) = qEvalM witY48 (qSuccPoint c) := by
  unfold qSuccPointNat qSuccPoint
  dsimp only
  simp only [map_sub, map_add, map_mul]
  rw [qSubNat_cast, qAddNat_cast, qAddNat_cast, qMulNat_cast,
      qSuccCarryNat_wit_cast (9 - c.val) (by omega), qEvalM_wit_qAlpha]

private theorem qXor12PointNat_wit_cast (c : Fin 10) :
    qNatToQM31 (qXor12PointNat c.val) = qEvalM witY48 (qXor12Point c) := by
  unfold qXor12PointNat qXor12Point
  split_ifs
  · rw [qSubNat_cast, map_sub, map_one, qEvalM_wit_qAlpha]; rfl
  · exact (qEvalM_wit_qAlpha c).symm

private theorem qEqNat_wit_cast (row : ℕ) (ptsN : ℕ → QNat4) (ptsQ : Fin 10 → ChalQPoly)
    (hpts : ∀ c : Fin 10, qNatToQM31 (ptsN c.val) = qEvalM witY48 (ptsQ c)) :
    qNatToQM31 (qEqNat row ptsN) = qEvalM witY48 (qEqPoly row ptsQ) := by
  unfold qEqNat qEqPoly
  rw [map_prod]
  have hfold : ∀ (l : List (Fin 10)) (acc : QNat4),
      qNatToQM31 (l.foldl (fun a (i : Fin 10) =>
        qMulNat a (if row.testBit (9 - i.val) then ptsN i.val else qSubNat qOneNat (ptsN i.val))) acc) =
      qNatToQM31 acc * (l.map fun i : Fin 10 =>
        if row.testBit (9 - i.val) then qEvalM witY48 (ptsQ i) else 1 - qEvalM witY48 (ptsQ i)).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, qMulNat_cast, mul_assoc]
      congr 1; congr 1
      split_ifs
      · exact hpts hd
      · rw [qSubNat_cast, hpts hd]; rfl
  have hr10 : List.range 10 = (List.finRange 10).map Fin.val := by decide
  rw [hr10, List.foldl_map]
  have h1 := hfold (List.finRange 10) qOneNat
  rw [h1]
  have h1q : qNatToQM31 qOneNat = 1 := rfl
  rw [h1q, one_mul]
  rw [← Fin.prod_univ_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem qExtraNat_wit_cast (d : ℕ) :
    qNatToQM31 (qExtraNat d) = qEvalM witY48 (qExtraPoly d) := by
  unfold qExtraNat qExtraPoly
  split_ifs
  · rw [qPowNat_cast, map_pow, qEvalM_wit_qAlpha]
  · rw [qPowNat_cast, map_pow, qEvalM_wit_qAlpha]
  · simp [qZeroNat, qNatToQM31]

private theorem qNatToQM31_ne_zero_of_fst_ne (x : QNat4)
    (hlt : x.1 < 2147483647) (hne : x.1 ≠ 0) : qNatToQM31 x ≠ 0 := by
  intro h0
  have hre : (x.1 : M31) = 0 := congrArg (fun z : QM31 => z.re.re) h0
  have hdvd : 2147483647 ∣ x.1 := (ZMod.natCast_eq_zero_iff x.1 2147483647).mp hre
  exact hne (Nat.eq_zero_of_dvd_of_lt hdvd hlt)

private theorem witT0_den_ne_zero_qm31 : (1 : QM31) + qNatToQM31 witT0Nat ^ 2 ≠ 0 := by
  have hcast : qNatToQM31 (qAddNat qOneNat (qMulNat witT0Nat witT0Nat)) =
      1 + qNatToQM31 witT0Nat ^ 2 := by
    rw [qAddNat_cast, qMulNat_cast, sq]; rfl
  rw [← hcast]
  exact qNatToQM31_ne_zero_of_fst_ne _ (by decide) (by decide)

private theorem witT1_den_ne_zero_qm31 : (1 : QM31) + qNatToQM31 witT1Nat ^ 2 ≠ 0 := by
  have hcast : qNatToQM31 (qAddNat qOneNat (qMulNat witT1Nat witT1Nat)) =
      1 + qNatToQM31 witT1Nat ^ 2 := by
    rw [qAddNat_cast, qMulNat_cast, sq]; rfl
  rw [← hcast]
  exact qNatToQM31_ne_zero_of_fst_ne _ (by decide) (by decide)

private theorem witU0_eq_qm31 :
    qNatToQM31 witU0Nat =
      2 * ((1 - qNatToQM31 witT0Nat ^ 2) / (1 + qNatToQM31 witT0Nat ^ 2)) ^ 2 - 1 := by
  have hrel0 : qMulNat (qMulNat (qAddNat qOneNat (qMulNat witT0Nat witT0Nat))
        (qAddNat qOneNat (qMulNat witT0Nat witT0Nat))) witU0Nat =
      qAddNat (qSubNat qOneNat (qMulNat (6, 0, 0, 0) (qMulNat witT0Nat witT0Nat)))
        (qMulNat (qMulNat witT0Nat witT0Nat) (qMulNat witT0Nat witT0Nat)) := witU0Nat_rel
  have hrel := congrArg qNatToQM31 hrel0
  simp only [qMulNat_cast, qAddNat_cast, qSubNat_cast] at hrel
  have h1 : qNatToQM31 qOneNat = (1 : QM31) := rfl
  have h6 : qNatToQM31 (6, 0, 0, 0) = (6 : QM31) := by simpa using qNatToQM31_nat 6
  rw [h1, h6] at hrel
  have ht0 := witT0_den_ne_zero_qm31
  have hden_ne : (1 + qNatToQM31 witT0Nat ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hrel' : (1 + qNatToQM31 witT0Nat ^ 2) ^ 2 * qNatToQM31 witU0Nat =
      1 - 6 * qNatToQM31 witT0Nat ^ 2 + qNatToQM31 witT0Nat ^ 4 := by
    linear_combination hrel
  have hdiv : qNatToQM31 witU0Nat =
      (1 - 6 * qNatToQM31 witT0Nat ^ 2 + qNatToQM31 witT0Nat ^ 4) / (1 + qNatToQM31 witT0Nat ^ 2) ^ 2 :=
    eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hrel')
  rw [hdiv]
  field_simp [ht0]; ring

private theorem witU1_eq_qm31 :
    qNatToQM31 witU1Nat =
      2 * ((1 - qNatToQM31 witT1Nat ^ 2) / (1 + qNatToQM31 witT1Nat ^ 2)) ^ 2 - 1 := by
  have hrel0 : qMulNat (qMulNat (qAddNat qOneNat (qMulNat witT1Nat witT1Nat))
        (qAddNat qOneNat (qMulNat witT1Nat witT1Nat))) witU1Nat =
      qAddNat (qSubNat qOneNat (qMulNat (6, 0, 0, 0) (qMulNat witT1Nat witT1Nat)))
        (qMulNat (qMulNat witT1Nat witT1Nat) (qMulNat witT1Nat witT1Nat)) := witU1Nat_rel
  have hrel := congrArg qNatToQM31 hrel0
  simp only [qMulNat_cast, qAddNat_cast, qSubNat_cast] at hrel
  have h1 : qNatToQM31 qOneNat = (1 : QM31) := rfl
  have h6 : qNatToQM31 (6, 0, 0, 0) = (6 : QM31) := by simpa using qNatToQM31_nat 6
  rw [h1, h6] at hrel
  have ht1 := witT1_den_ne_zero_qm31
  have hden_ne : (1 + qNatToQM31 witT1Nat ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht1
  have hrel' : (1 + qNatToQM31 witT1Nat ^ 2) ^ 2 * qNatToQM31 witU1Nat =
      1 - 6 * qNatToQM31 witT1Nat ^ 2 + qNatToQM31 witT1Nat ^ 4 := by
    linear_combination hrel
  have hdiv : qNatToQM31 witU1Nat =
      (1 - 6 * qNatToQM31 witT1Nat ^ 2 + qNatToQM31 witT1Nat ^ 4) / (1 + qNatToQM31 witT1Nat ^ 2) ^ 2 :=
    eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hrel')
  rw [hdiv]
  field_simp [ht1]; ring

private theorem g4bB0_ok_all (i : Fin 46) :
    checkRowFn 46 g4bB0ARow g4bB0BTRow i.val = true := by
  have hmem : ∀ s c : ℕ, s ≤ i.val → i.val < s + c → i.val ∈ List.range' s c := fun s c h1 h2 =>
    List.mem_range'.mpr ⟨i.val - s, by omega, by omega⟩
  by_cases h0 : i.val < 4
  · exact List.all_eq_true.mp g4bB0_ok_0 i.val (hmem 0 4 (by omega) h0)
  · by_cases h1 : i.val < 8
    · exact List.all_eq_true.mp g4bB0_ok_1 i.val (hmem 4 4 (by omega) h1)
    · by_cases h2 : i.val < 12
      · exact List.all_eq_true.mp g4bB0_ok_2 i.val (hmem 8 4 (by omega) h2)
      · by_cases h3 : i.val < 16
        · exact List.all_eq_true.mp g4bB0_ok_3 i.val (hmem 12 4 (by omega) h3)
        · by_cases h4 : i.val < 20
          · exact List.all_eq_true.mp g4bB0_ok_4 i.val (hmem 16 4 (by omega) h4)
          · by_cases h5 : i.val < 24
            · exact List.all_eq_true.mp g4bB0_ok_5 i.val (hmem 20 4 (by omega) h5)
            · by_cases h6 : i.val < 28
              · exact List.all_eq_true.mp g4bB0_ok_6 i.val (hmem 24 4 (by omega) h6)
              · by_cases h7 : i.val < 32
                · exact List.all_eq_true.mp g4bB0_ok_7 i.val (hmem 28 4 (by omega) h7)
                · by_cases h8 : i.val < 36
                  · exact List.all_eq_true.mp g4bB0_ok_8 i.val (hmem 32 4 (by omega) h8)
                  · by_cases h9 : i.val < 40
                    · exact List.all_eq_true.mp g4bB0_ok_9 i.val (hmem 36 4 (by omega) h9)
                    · by_cases h10 : i.val < 44
                      · exact List.all_eq_true.mp g4bB0_ok_10 i.val (hmem 40 4 (by omega) h10)
                      · exact List.all_eq_true.mp g4bB0_ok_11 i.val (hmem 44 2 (by omega) (by omega))

private theorem g4bB0A_nat_match (i j : Fin 46) :
    (g4bB0ARow i.val).getD j.val 0 = witB0EntryNat i.val j.val := by
  have hrow : checkB0NatRow i.val = true := by
    have hmem : ∀ s c : ℕ, s ≤ i.val → i.val < s + c → i.val ∈ List.range' s c := fun s c h1 h2 =>
      List.mem_range'.mpr ⟨i.val - s, by omega, by omega⟩
    by_cases h0 : i.val < 4
    · exact List.all_eq_true.mp g4bB0A_nat_ok_0 i.val (hmem 0 4 (by omega) h0)
    · by_cases h1 : i.val < 8
      · exact List.all_eq_true.mp g4bB0A_nat_ok_1 i.val (hmem 4 4 (by omega) h1)
      · by_cases h2 : i.val < 12
        · exact List.all_eq_true.mp g4bB0A_nat_ok_2 i.val (hmem 8 4 (by omega) h2)
        · by_cases h3 : i.val < 16
          · exact List.all_eq_true.mp g4bB0A_nat_ok_3 i.val (hmem 12 4 (by omega) h3)
          · by_cases h4 : i.val < 20
            · exact List.all_eq_true.mp g4bB0A_nat_ok_4 i.val (hmem 16 4 (by omega) h4)
            · by_cases h5 : i.val < 24
              · exact List.all_eq_true.mp g4bB0A_nat_ok_5 i.val (hmem 20 4 (by omega) h5)
              · by_cases h6 : i.val < 28
                · exact List.all_eq_true.mp g4bB0A_nat_ok_6 i.val (hmem 24 4 (by omega) h6)
                · by_cases h7 : i.val < 32
                  · exact List.all_eq_true.mp g4bB0A_nat_ok_7 i.val (hmem 28 4 (by omega) h7)
                  · by_cases h8 : i.val < 36
                    · exact List.all_eq_true.mp g4bB0A_nat_ok_8 i.val (hmem 32 4 (by omega) h8)
                    · by_cases h9 : i.val < 40
                      · exact List.all_eq_true.mp g4bB0A_nat_ok_9 i.val (hmem 36 4 (by omega) h9)
                      · by_cases h10 : i.val < 44
                        · exact List.all_eq_true.mp g4bB0A_nat_ok_10 i.val (hmem 40 4 (by omega) h10)
                        · exact List.all_eq_true.mp g4bB0A_nat_ok_11 i.val (hmem 44 2 (by omega) (by omega))
  unfold checkB0NatRow at hrow
  exact beq_iff_eq.mp (List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt))

theorem g4bB0Poly_det_ne_zero : g4bB0Poly.det ≠ 0 := by
  intro h0
  have hev0 : evalTwo witV22 witY48 g4bB0Poly.det = 0 := by
    rw [← evalTwoHom_apply, h0, map_zero]
  set D0 : QM31 := (1 + qNatToQM31 witT0Nat ^ 2) ^ 488
  set D1 : QM31 := (1 + qNatToQM31 witT1Nat ^ 2) ^ 488
  set L := QRing.blockDiagClear46 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
  set A : Matrix (Fin 46) (Fin 46) M31 :=
    Matrix.of fun i j => (((g4bB0ARow i.val).getD j.val 0 : ℕ) : M31)
  have hmat_eq : g4bB0Poly.map (evalTwoHom witV22 witY48) = L * A := by
    ext i j
    simp only [Matrix.map_apply, g4bB0Poly, Matrix.of_apply]
    have hm_le : g4bS0M.getD j.val 0 ≤ 61 := g4bS0M_le_61 j
    have hqLimb_cast : ∀ (x : QNat4) (l : Fin 4), ((qLimbNat x l.val : ℕ) : M31) = limb (qNatToQM31 x) l := by
      intro x l; fin_cases l <;> rfl
    by_cases hi16 : i.val < 16
    · rw [QRing.blockDiagClear46_mul_lt16 _ _ _ _ _ hi16]
      have hi24 : i.val < 24 := by omega
      rw [dite_eq_left hi24]
      change evalTwo witV22 witY48 (MvPolynomial.C _) = (((g4bB0ARow i.val).getD j.val 0 : ℕ) : M31)
      rw [evalTwo_C_m31, ← limb_qEvalM, g4bB0A_nat_match]
      unfold witB0EntryNat
      simp only [hi24, ↓reduceIte]
      rw [hqLimb_cast _ ⟨i.val % 4, by omega⟩]
      congr 1
      unfold g4bWeightQPoly
      have hk4 : i.val / 4 = 0 ∨ i.val / 4 = 1 ∨ i.val / 4 = 2 ∨ i.val / 4 = 3 := by omega
      rcases hk4 with hk | hk | hk | hk
      · simp only [hk]
        split_ifs
        · rw [map_sub, qSubNat_cast, qEqNat_wit_cast _ _ qAlpha (fun c => (qEvalM_wit_qAlpha c).symm),
              qEqNat_wit_cast _ _ qAlpha (fun c => (qEvalM_wit_qAlpha c).symm)]
        · exact (qEqNat_wit_cast _ _ qAlpha (fun c => (qEvalM_wit_qAlpha c).symm)).symm
      · simp only [hk]
        split_ifs
        · rw [map_sub, qSubNat_cast, qEqNat_wit_cast _ _ qSuccPoint qSuccPointNat_wit_cast,
              qEqNat_wit_cast _ _ qSuccPoint qSuccPointNat_wit_cast]
        · exact (qEqNat_wit_cast _ _ qSuccPoint qSuccPointNat_wit_cast).symm
      · simp only [hk]
        split_ifs
        · rw [map_sub, qSubNat_cast, qEqNat_wit_cast _ _ qXor12Point qXor12PointNat_wit_cast,
              qEqNat_wit_cast _ _ qXor12Point qXor12PointNat_wit_cast]
        · exact (qEqNat_wit_cast _ _ qXor12Point qXor12PointNat_wit_cast).symm
      · simp only [hk]
        split_ifs
        · rw [map_sub, qSubNat_cast, qExtraNat_wit_cast, qExtraNat_wit_cast]
        · exact (qExtraNat_wit_cast _).symm
    · by_cases hi20 : i.val < 20
      · have hi24 : i.val < 24 := by omega
        rw [dite_eq_left hi24]
        have hi_eq : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_rhs => rw [hi_eq]
        rw [QRing.blockDiagClear46_mul_16_19 _ _ _ ⟨i.val - 16, by omega⟩ j]
        have hvec : (fun t : Fin 4 => A ⟨16 + t.val, by omega⟩ j) =
            limb (if g4bS0Inactive.getD j.val false then
              PTOP.ProtocolRecords.lineBasis (4 * g4bS0M.getD j.val 0) (qNatToQM31 witU0Nat) - 1
            else PTOP.ProtocolRecords.lineBasis (4 * g4bS0M.getD j.val 0) (qNatToQM31 witU0Nat)) := by
          funext t
          simp only [A, Matrix.of_apply, g4bB0A_nat_match]
          unfold witB0EntryNat
          have hlt : 16 + t.val < 24 := by omega
          have hk4 : (16 + t.val) / 4 = 4 := by omega
          have hl : (16 + t.val) % 4 = t.val := by omega
          simp only [hlt, ↓reduceIte, hk4, hl]
          rw [hqLimb_cast _ t]
          congr 1
          split_ifs
          · rw [qSubNat_cast, qLineBasisNat_cast _ _ (by omega)]; rfl
          · exact qLineBasisNat_cast _ _ (by omega)
        rw [hvec, mulMat4_qm31_mulVec]
        change evalTwo witV22 witY48 (MvPolynomial.C _) = _
        rw [evalTwo_C_m31, ← limb_qEvalM]
        have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 16, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hl_eq]; congr 1
        have hk_eq : i.val / 4 = 4 := by omega
        unfold g4bWeightQPoly
        simp only [hk_eq]
        rw [clearedLinePolyGen_map, qEvalM_wit_qT0]
        have hdeg_f : (if g4bS0Inactive.getD j.val false then
            linePolyUniZ (4 * g4bS0M.getD j.val 0) - 1 else linePolyUniZ (4 * g4bS0M.getD j.val 0)).natDegree ≤ 244 := by
          split_ifs
          · exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le ((linePolyUniZ_natDegree_le _).trans (by omega)) (by simp))
          · exact (linePolyUniZ_natDegree_le _).trans (by omega)
        rw [clearedLinePolyGen_eval_field _ 244 hdeg_f (qNatToQM31 witT0Nat) witT0_den_ne_zero_qm31]
        rw [← witU0_eq_qm31, show (2 * 244 : ℕ) = 488 by rfl]
        apply congrArg (D0 * ·)
        split_ifs
        · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one,
            linePolyUniZ_eval_qm31]
        · exact linePolyUniZ_eval_qm31 _ _
      · by_cases hi24 : i.val < 24
        · rw [dite_eq_left hi24]
          have hi_eq : i = ⟨20 + (i.val - 20), by omega⟩ := Fin.ext (by dsimp; omega)
          conv_rhs => rw [hi_eq]
          rw [QRing.blockDiagClear46_mul_20_23 _ _ _ ⟨i.val - 20, by omega⟩ j]
          have hvec : (fun t : Fin 4 => A ⟨20 + t.val, by omega⟩ j) =
              limb (if g4bS0Inactive.getD j.val false then
                PTOP.ProtocolRecords.lineBasis (4 * g4bS0M.getD j.val 0) (qNatToQM31 witU1Nat) - 1
              else PTOP.ProtocolRecords.lineBasis (4 * g4bS0M.getD j.val 0) (qNatToQM31 witU1Nat)) := by
            funext t
            simp only [A, Matrix.of_apply, g4bB0A_nat_match]
            unfold witB0EntryNat
            have hlt : 20 + t.val < 24 := by omega
            have hk5 : (20 + t.val) / 4 = 5 := by omega
            have hl : (20 + t.val) % 4 = t.val := by omega
            simp only [hlt, ↓reduceIte, hk5, hl]
            rw [hqLimb_cast _ t]
            congr 1
            split_ifs
            · rw [qSubNat_cast, qLineBasisNat_cast _ _ (by omega)]; rfl
            · exact qLineBasisNat_cast _ _ (by omega)
          rw [hvec, mulMat4_qm31_mulVec]
          change evalTwo witV22 witY48 (MvPolynomial.C _) = _
          rw [evalTwo_C_m31, ← limb_qEvalM]
          have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 20, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hl_eq]; congr 1
          have hk_eq : i.val / 4 = 5 := by omega
          unfold g4bWeightQPoly
          simp only [hk_eq]
          rw [clearedLinePolyGen_map, qEvalM_wit_qT1]
          have hdeg_f : (if g4bS0Inactive.getD j.val false then
              linePolyUniZ (4 * g4bS0M.getD j.val 0) - 1 else linePolyUniZ (4 * g4bS0M.getD j.val 0)).natDegree ≤ 244 := by
            split_ifs
            · exact (Polynomial.natDegree_sub_le _ _).trans
                (max_le ((linePolyUniZ_natDegree_le _).trans (by omega)) (by simp))
            · exact (linePolyUniZ_natDegree_le _).trans (by omega)
          rw [clearedLinePolyGen_eval_field _ 244 hdeg_f (qNatToQM31 witT1Nat) witT1_den_ne_zero_qm31]
          rw [← witU1_eq_qm31, show (2 * 244 : ℕ) = 488 by rfl]
          apply congrArg (D1 * ·)
          split_ifs
          · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one,
              linePolyUniZ_eval_qm31]
          · exact linePolyUniZ_eval_qm31 _ _
        · rw [dite_eq_right hi24, QRing.blockDiagClear46_mul_ge24 _ _ _ _ _ (by omega)]
          simp only [A, Matrix.of_apply, g4bB0A_nat_match]
          unfold witB0EntryNat
          simp only [hi24, ↓reduceIte]
          have hsub : ∀ a b : ℕ, (AspisG35.G4bCert.subP a b : M31) = (a : M31) - (b : M31) := subP_cast
          split_ifs
          · rw [map_sub, map_one, hsub, evalTwoHom_apply, evalTwo_linePolyMv_m31, lineBasisNat_g4b_cast _ _ (by omega)]
            rfl
          · rw [evalTwoHom_apply, evalTwo_linePolyMv_m31, lineBasisNat_g4b_cast _ _ (by omega)]
            rfl
  have hdet_eq : evalTwo witV22 witY48 g4bB0Poly.det = L.det * A.det := by
    rw [← evalTwoHom_apply, RingHom.map_det (evalTwoHom witV22 witY48) g4bB0Poly]
    change (g4bB0Poly.map (evalTwoHom witV22 witY48)).det = L.det * A.det
    rw [hmat_eq, Matrix.det_mul]
  rw [hdet_eq] at hev0
  have hLne : L.det ≠ 0 := blockDiagClear46_qm31_det_ne_zero D0 D1
    (pow_ne_zero 488 witT0_den_ne_zero_qm31) (pow_ne_zero 488 witT1_den_ne_zero_qm31)
  have hAne : A.det ≠ 0 := by
    have hd := g4bB0_dims
    have hA : ∀ i : Fin 46, (g4bB0ARow i.val).length = 46 := by
      intro i
      have hi := (List.all_eq_true.mp hd) i.val (List.mem_range.mpr i.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hi; exact hi.1
    have hBT : ∀ j : Fin 46, (g4bB0BTRow j.val).length = 46 := by
      intro j
      have hj := (List.all_eq_true.mp hd) j.val (List.mem_range.mpr j.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hj; exact hj.2
    exact det_ne_zero_of_rowfn_inv (P := 2147483647) g4bB0ARow g4bB0BTRow hA hBT g4bB0_ok_all
  exact mul_ne_zero hLne hAne hev0

theorem failFrac_coset4_chal48_sz_le
    (P : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) (d1 d2 : ℕ)
    (hd1 : P.totalDegree ≤ d1) (hd2 : coeffDeg P ≤ d2) (hne : P ≠ 0) :
    failFrac (fun x : AttemptChallenge =>
      evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d1 : NNRat) / 65536 + (d2 : NNRat) / (FieldInstance54.P : NNRat)) := by
  have h48 := @failFrac_of_queries_chal48
    (fun q y => evalTwo (fun i => cosetNode (coset4Tuple q i)) y P = 0)
    (Classical.decPred _) (Classical.decPred _)
  rw [failFrac_dec_irrel _ _ (Classical.decPred _), h48]
  let S1 : Finset M31 := Finset.univ.image cosetNode
  let S2 : Finset M31 := Finset.univ
  have hS1 : S1.card = 65536 := by
    rw [Finset.card_image_of_injective _ cosetNode_injective, Finset.card_univ, Fintype.card_fin]
  have hS2 : S2.card = FieldInstance54.P := by
    simp [S2, FieldInstance54.M31, ZMod.card, FieldInstance54.P]
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by rw [hS2]; decide)
  have hSZ2 := schwartz_zippel_two_block (K := M31) (n₁ := 22) (n₂ := 48)
    P d1 d2 hd1 hd2 hne S1 S2 hS1_ne hS2_ne
  rw [hS1, hS2] at hSZ2
  let Pbox := Fintype.piFinset (fun _ : Fin 22 => S1) ×ˢ Fintype.piFinset (fun _ : Fin 48 => S2)
  have hcard_emb : (Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
      evalTwo (fun i => cosetNode (coset4Tuple p.1 i)) p.2 P = 0)).card ≤
      4 ^ 22 * (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card := by
    have hL : (Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
        evalTwo (fun i => cosetNode (coset4Tuple p.1 i)) p.2 P = 0)).card =
        ∑ y : Fin 48 → M31, (Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
          evalTwo (fun i => cosetNode (coset4Tuple q i)) y P = 0)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    have hR : (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card =
        ∑ y : Fin 48 → M31,
          ((Fintype.piFinset (fun _ : Fin 22 => S1)).filter (fun v => evalTwo v y P = 0)).card := by
      have hTuniv : Fintype.piFinset (fun _ : Fin 48 => S2) = Finset.univ := by ext y; simp [S2]
      rw [show Pbox = Fintype.piFinset (fun _ : Fin 22 => S1) ×ˢ Finset.univ by simp [Pbox, hTuniv]]
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := coset4_emb_card_le (fun c : Fin 22 → Fin 65536 =>
      evalTwo (fun i => cosetNode (c i)) y P = 0)
    rw [card_filter_dec_irrel Finset.univ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
          evalTwo (fun i => cosetNode (coset4Tuple q i)) y P = 0) _ _]
    refine h1.trans (Nat.mul_le_mul_left (4 ^ 22) ?_)
    rw [card_filter_dec_irrel Finset.univ (fun c : Fin 22 → Fin 65536 =>
          evalTwo (fun i => cosetNode (c i)) y P = 0) _ _]
    exact card_filter_comp_le_piFinset_image cosetNode cosetNode_injective (fun v => evalTwo v y P = 0)
  have hPpos : (0 : NNRat) < (FieldInstance54.P : NNRat) := by unfold FieldInstance54.P; positivity
  set P48 : NNRat := (FieldInstance54.P : NNRat) ^ 48
  set N22 : NNRat := (262144 : NNRat) ^ 22
  set D22 : NNRat := ((Nat.descFactorial 262144 22 : ℕ) : NNRat)
  have h65536pos : (0 : NNRat) < (65536 : NNRat) ^ 22 := pow_pos (by norm_num) 22
  have hP48pos : (0 : NNRat) < P48 := pow_pos hPpos 48
  set rate : NNRat := (d1 : NNRat) / 65536 + (d2 : NNRat) / (FieldInstance54.P : NNRat)
  have hbox_le : ((Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card : NNRat) ≤
      rate * ((65536 : NNRat) ^ 22 * P48) := by
    rw [card_filter_dec_irrel Pbox (fun xy => evalTwo xy.1 xy.2 P = 0) _ _]
    exact (div_le_iff₀ (mul_pos h65536pos hP48pos)).mp hSZ2
  unfold failFrac
  have hcard_tot : ((Fintype.card ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31)) : ℕ) : NNRat) =
      D22 * P48 := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin]
    have hM31 : Fintype.card M31 = FieldInstance54.P := by
      simp [FieldInstance54.M31, ZMod.card, FieldInstance54.P]
    rw [hM31]; push_cast; rfl
  have hdesc_pos : (0 : NNRat) < D22 :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide))
  rw [hcard_tot]
  have h4 : (4 : NNRat) ^ 22 * (65536 : NNRat) ^ 22 = N22 := by
    dsimp only [N22]; rw [← mul_pow]; norm_num
  have hnum_le : ((Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
      evalTwo (fun i => cosetNode (coset4Tuple p.1 i)) p.2 P = 0)).card : NNRat) ≤
      rate * (N22 * P48) := by
    calc ((Finset.univ.filter _).card : NNRat)
        ≤ (4 : NNRat) ^ 22 * ((Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card : NNRat) := by
          exact_mod_cast hcard_emb
      _ ≤ (4 : NNRat) ^ 22 * (rate * ((65536 : NNRat) ^ 22 * P48)) :=
          mul_le_mul_of_nonneg_left hbox_le (by positivity)
      _ = rate * (N22 * P48) := by
          rw [mul_left_comm, ← mul_assoc ((4 : NNRat) ^ 22), h4]
  have hstep : ((Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
      evalTwo (fun i => cosetNode (coset4Tuple p.1 i)) p.2 P = 0)).card : NNRat) /
      (D22 * P48) ≤ (rate * (N22 * P48)) / (D22 * P48) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hdesc_pos hP48pos))
  have hcancel : (rate * (N22 * P48)) / (D22 * P48) = (N22 / D22) * rate := by
    rw [← mul_assoc, mul_div_mul_right _ _ (ne_of_gt hP48pos), mul_div_assoc, mul_comm rate]
  rw [card_filter_dec_irrel Finset.univ (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
        evalTwo (fun i => cosetNode (coset4Tuple p.1 i)) p.2 P = 0) _ _]
  exact hstep.trans (hcancel ▸ mul_le_mul_of_nonneg_right emb_prod_ratio_262144_22 (by positivity))

theorem g4b_b0_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => (g4bB0Mat fallback x).det = 0) ≤
      (4 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((1001 : NNRat) / 1000) * ((1008 : NNRat) / 65536 + (8216 : NNRat) / (FieldInstance54.P : NNRat)) := by
  let Ebad : AttemptChallenge → Prop := fun x => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0
  let Epoly : AttemptChallenge → Prop := fun x =>
    evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) g4bB0Poly.det = 0
  have hmono : ∀ x : AttemptChallenge, (g4bB0Mat fallback x).det = 0 → Ebad x ∨ Epoly x := by
    intro x hdet
    by_cases hb : Ebad x
    · exact Or.inl hb
    · right
      have ht0 : 1 + x.t0 ^ 2 ≠ 0 := fun h => hb (Or.inl (by linear_combination h))
      have ht1 : 1 + x.t1 ^ 2 ≠ 0 := fun h => hb (Or.inr (by linear_combination h))
      change evalTwo (fun q => cosetNode (coset4Tuple x.queries q)) (limbVec48Of x) g4bB0Poly.det = 0
      rw [g4bB0Poly_eval_det fallback x ht0 ht1, hdet, mul_zero]
  have hEpoly : failFrac Epoly ≤
      ((1001 : NNRat) / 1000) * ((1008 : NNRat) / 65536 + (8216 : NNRat) / (FieldInstance54.P : NNRat)) :=
    failFrac_coset4_chal48_sz_le g4bB0Poly.det 1008 8216
      g4bB0Poly_totalDegree g4bB0Poly_coeffDeg g4bB0Poly_det_ne_zero
  exact (failFrac_mono _ _ hmono).trans
    ((failFrac_or_le Ebad Epoly).trans (add_le_add g4a_t01_bad_failFrac_le hEpoly))

/-! ## 6. Unconditional closure of `G4b` (`≤ 24 / 1000`) and updated 4-open-guard union bound -/

theorem g4b_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x))) ≤
      (24 : NNRat) / 1000 := by
  let E1 : AttemptChallenge → Prop := fun x =>
    (g4bV1Mat (fun q => cosetNode (coset4Tuple x.queries q))).det = 0
  let E2 : AttemptChallenge → Prop := fun x => (g4bB0Mat fallback x).det = 0
  have hmono : ∀ x : AttemptChallenge,
      ¬ PTOP.EndLink.G4b (matricesFixed (issuedOf fallback x)) → E1 x ∨ E2 x := by
    intro x hng
    by_contra h
    push Not at h
    exact hng (g4b_of_v1_b0_det_ne_zero fallback x h.1 h.2)
  refine (failFrac_mono _ _ hmono).trans ((failFrac_or_le E1 E2).trans ?_)
  refine (add_le_add g4b_v1_real_failFrac_le (g4b_b0_real_failFrac_le fallback)).trans ?_
  rw [← NNRat.coe_le_coe]
  push_cast [FieldInstance54.P]
  norm_num

/-- **G35 milestone 1 real-event per-attempt union bound (11 guards CLOSED, 4 open)**:
Closes `G4b` unconditionally at `≤ 24 / 1000`, bringing closed guards to `≤ 48 / 1000`.
Only FOUR individual real-event open guard hypotheses remain: `earlySearch`, `traceGuard`,
`G4d`, `G4eTailPass`. -/
theorem real_perAttempt_refusal_bound_of_four_open_guards
    (fallback : QM31 × QM31) (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pGuard3 pTrace pG4d pG4eTail : NNRat)
    (hGuard3  : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hTrace   : failFrac (fun x : AttemptChallenge => ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)) ≤ pTrace)
    (hG4d     : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hG4eTail : failFrac (fun x : AttemptChallenge => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤ pG4eTail) :
    failFrac (Refused fallback badPole) ≤
      (48 : NNRat) / 1000 + pGuard3 + pTrace + pG4d + pG4eTail := by
  have h5 := real_perAttempt_refusal_bound_of_five_open_guards fallback badPole hpole
    pGuard3 pTrace ((24 : NNRat) / 1000) pG4d pG4eTail
    hGuard3 hTrace (g4b_real_failFrac_le fallback) hG4d hG4eTail
  refine h5.trans_eq ?_
  ring

#print axioms g4b_v1_real_failFrac_le
#print axioms g4b_b0_real_failFrac_le
#print axioms g4b_real_failFrac_le
#print axioms real_perAttempt_refusal_bound_of_four_open_guards

end AspisG35.G4b
