import R2LS8OpeningCoeffs
import PlatformWord

/-!
# Stage 8 `eval_message` and `opening_claim_bytes` Exact Value Specs (`R2LS8EvalMessage`)

Proves:
1. `eval_message_wide_spec`: `aspis_core.r0.encoder.eval_message` computes `PTOP.ProtocolRecords.circleEval`.
2. `opening_claim_bytes_spec`: `prover.opening_claim_bytes coeffs z1` returns bytes equal to
   `PTOP.ComposeArithmetic23P.encodeE23` of the 29 `circleEval` claims (`p27`).
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideRow :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem eval_pair_loop_spec (platform : I1.PlatformWord64)
    (q : WideRow) (basis : BasisArr)
    (qVals : Fin (4 * 256) → FieldInstance54.WideE)
    (x0 : FieldInstance54.WideE)
    (hq_c : ∀ j : Fin 1024, CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin 1024, absWide q.val[j.val]! = qVals j)
    (hb_c : ∀ i : Fin 512, CanonWide basis.val[i.val]!)
    (hb_e : ∀ i : Fin 512, absWide basis.val[i.val]! = PTOP.ProtocolRecords.lineBasis i.val x0) :
    ∀ (k : Nat) (p0 p1 : aspis_core.field.wide_exact.WideExact) (idx : Usize),
      idx.val + k = 512 →
      CanonWide p0 → CanonWide p1 →
      absWide p0 = (∑ i : Fin (2 * 256), if i.val < idx.val then
        qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) →
      absWide p1 = (∑ i : Fin (2 * 256), if i.val < idx.val then
        qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) →
      ∃ r0 r1, aspis_core.r0.encoder.eval_pair_loop
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (r0, r1) ∧
        CanonWide r0 ∧ CanonWide r1 ∧
        absWide r0 = (∑ i : Fin (2 * 256), qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0) ∧
        absWide r1 = (∑ i : Fin (2 * 256), qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0) := by
  intro k
  induction k with
  | zero =>
    intro p0 p1 idx hik cp0 cp1 ep0 ep1
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.encoder.eval_pair_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (idx < 512#usize) := by intro h; change idx.val < (512#usize).val at h; omega
    have hbody : aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (.done (p0, p1)) := by
      unfold aspis_core.r0.encoder.eval_pair_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    refine ⟨p0, p1, rfl, cp0, cp1, ?_, ?_⟩
    · rw [ep0]; apply Finset.sum_congr rfl; intro i _; simp [show i.val < idx.val by omega]
    · rw [ep1]; apply Finset.sum_congr rfl; intro i _; simp [show i.val < idx.val by omega]
  | succ k ih =>
    intro p0 p1 idx hik cp0 cp1 ep0 ep1
    have h512 : (512#usize).val = 512 := rfl
    have h1024 : (1024#usize).val = 1024 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hi_lt : idx.val < 512 := by omega
    have hlt : idx < 512#usize := by change idx.val < (512#usize).val; omega
    let iFin : Fin 512 := ⟨idx.val, hi_lt⟩
    let j0 : Fin 1024 := ⟨2 * idx.val, by omega⟩
    let j1 : Fin 1024 := ⟨2 * idx.val + 1, by omega⟩
    have hi_val : (Usize.wrapping_mul 2#usize idx).val = 2 * idx.val := by
      rw [PlatformWord.usize_wrapping_mul_val 2#usize idx (by rw [h2v]; omega), h2v]
    have hi2_val : (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize).val = 2 * idx.val + 1 := by
      rw [usize_wrapping_add_one_x8 platform _ (by omega), hi_val]
    have ht : Array.index_usize q (Usize.wrapping_mul 2#usize idx) = ok q.val[j0.val]! := by
      have hl : (Usize.wrapping_mul 2#usize idx).val < q.val.length := by rw [q.property, h1024, hi_val]; omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec q (Usize.wrapping_mul 2#usize idx) (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos q.val _ hl, hi_val]
    have ht1 : Array.index_usize basis idx = ok basis.val[iFin.val]! := by
      have hl : idx.val < basis.val.length := by rw [basis.property, h512]; exact hi_lt
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec basis idx (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos basis.val idx.val hl]
    have ht3 : Array.index_usize q (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize) = ok q.val[j1.val]! := by
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize).val < q.val.length := by
        rw [q.property, h1024, hi2_val]; omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec q (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize) (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos q.val _ hl, hi2_val]
    obtain ⟨t2, ht2, ct2, et2⟩ := wide_mul_spec q.val[j0.val]! basis.val[iFin.val]! (hq_c j0) (hb_c iFin)
    obtain ⟨p01, hp01, cp01, ep01⟩ := wide_add_spec p0 t2 cp0 ct2
    obtain ⟨t4, ht4, ct4, et4⟩ := wide_mul_spec q.val[j1.val]! basis.val[iFin.val]! (hq_c j1) (hb_c iFin)
    obtain ⟨p11, hp11, cp11, ep11⟩ := wide_add_spec p1 t4 cp1 ct4
    have hk1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_one_x8 platform idx (by omega)
    have hbody : aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (.cont (p01, p11, Usize.wrapping_add idx 1#usize)) := by
      unfold aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add
      simp only [hlt, ↓reduceIte, ht, ht1, ht2, hp01, ht3, ht4, hp11, lift, bind_ok]
    unfold aspis_core.r0.encoder.eval_pair_loop
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih p01 p11 (Usize.wrapping_add idx 1#usize) (by omega) cp01 cp11
    · rw [ep01, ep0, et2, hq_e j0, hb_e iFin, hk1]
      have hsplit : ∀ i : Fin (2 * 256),
          (if i.val < idx.val + 1 then qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) =
          (if i.val < idx.val then qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) +
          (if i = iFin then qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) := by
        intro i
        by_cases h1 : i.val < idx.val
        · have hne : i ≠ iFin := fun h => by have hv := congrArg Fin.val h; dsimp [iFin] at hv; omega
          simp [h1, show i.val < idx.val + 1 by omega, hne]
        · by_cases h2 : i = iFin
          · subst h2; simp [iFin]
          · have h3 : ¬ (i.val < idx.val + 1) := by intro hlt'; exact h2 (Fin.ext (show i.val = idx.val by omega))
            simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, iFin, j0]
    · rw [ep11, ep1, et4, hq_e j1, hb_e iFin, hk1]
      have hsplit : ∀ i : Fin (2 * 256),
          (if i.val < idx.val + 1 then qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) =
          (if i.val < idx.val then qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) +
          (if i = iFin then qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x0 else 0) := by
        intro i
        by_cases h1 : i.val < idx.val
        · have hne : i ≠ iFin := fun h => by have hv := congrArg Fin.val h; dsimp [iFin] at hv; omega
          simp [h1, show i.val < idx.val + 1 by omega, hne]
        · by_cases h2 : i = iFin
          · subst h2; simp [iFin]
          · have h3 : ¬ (i.val < idx.val + 1) := by intro hlt'; exact h2 (Fin.ext (show i.val = idx.val by omega))
            simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, iFin, j1]

private theorem sum_fin512_even_odd {E : Type*} [CommRing E] (f : Fin (2 * 256) → E) :
    (∑ i : Fin (2 * 256), f i) =
      (∑ j : Fin 256, f ⟨2 * j.val, by omega⟩) +
      (∑ j : Fin 256, f ⟨2 * j.val + 1, by omega⟩) := by
  let e : _root_.Equiv (Fin 256 ⊕ Fin 256) (Fin (2 * 256)) := {
    toFun := fun x => match x with
      | .inl j => ⟨2 * j.val, by omega⟩
      | .inr j => ⟨2 * j.val + 1, by omega⟩
    invFun := fun i =>
      if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
      else .inr ⟨i.val / 2, by omega⟩
    left_inv := by
      rintro (j | j)
      · simp [Nat.mul_div_right _ (by omega : 0 < 2)]
      · have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * j.val + 1) / 2 = j.val := by omega
        simp [h1, h2]
    right_inv := by
      intro i
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

private theorem lineBasis_two_mul {E : Type*} [Field E] (j : Nat) (x : E) :
    PTOP.ProtocolRecords.lineBasis (2 * j) x =
      PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  by_cases hj : j = 0
  · subst hj; unfold PTOP.ProtocolRecords.lineBasis; simp
  · have h2j : 2 * j ≠ 0 := by omega
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp [h2j, Nat.mul_div_right _ (by omega : 0 < 2)]

private theorem lineBasis_two_mul_add_one {E : Type*} [Field E] (j : Nat) (x : E) :
    PTOP.ProtocolRecords.lineBasis (2 * j + 1) x =
      x * PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  have h2j : 2 * j + 1 ≠ 0 := by omega
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
  simp [h2j, hmod, hdiv]

private theorem circleEval_eq_pair_sum
    (qVals : Fin (4 * 256) → FieldInstance54.WideE) (x y : FieldInstance54.WideE) :
    (∑ i : Fin (2 * 256), qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) +
    y * (∑ i : Fin (2 * 256), qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) =
      PTOP.ProtocolRecords.circleEval (n := 256) qVals x y := by
  have hs0 : (∑ i : Fin (2 * 256), qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) =
      (∑ j : Fin 256, qVals ⟨4 * j.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) +
      x * (∑ j : Fin 256, qVals ⟨4 * j.val + 2, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) := by
    rw [sum_fin512_even_odd (fun i : Fin (2 * 256) => qVals ⟨2 * i.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x)]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul]
      have hidx : (⟨2 * (2 * j.val), by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul_add_one]
      have hidx : (⟨2 * (2 * j.val + 1), by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val + 2, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx]; ring
  have hs1 : (∑ i : Fin (2 * 256), qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x) =
      (∑ j : Fin 256, qVals ⟨4 * j.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) +
      x * (∑ j : Fin 256, qVals ⟨4 * j.val + 3, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) := by
    rw [sum_fin512_even_odd (fun i : Fin (2 * 256) => qVals ⟨2 * i.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis i.val x)]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul]
      have hidx : (⟨2 * (2 * j.val) + 1, by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [lineBasis_two_mul_add_one]
      have hidx : (⟨2 * (2 * j.val + 1) + 1, by omega⟩ : Fin (4 * 256)) = ⟨4 * j.val + 3, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx]; ring
  have hsum_eq : ∀ c : Fin 4,
      (∑ j : Fin 256, qVals ⟨4 * j.val + c.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j c)) (2 * x * x - 1) := by
    intro c
    unfold PTOP.ProtocolRecords.lineEval PTOP.ProtocolRecords.wire
    apply Finset.sum_congr rfl; intro j _
    rfl
  rw [hs0, hs1]
  have h0 := hsum_eq 0
  have h1 := hsum_eq 1
  have h2 := hsum_eq 2
  have h3 := hsum_eq 3
  have h0' : (∑ j : Fin 256, qVals ⟨4 * j.val, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 0)) (2 * x * x - 1) := by
    simpa only [Fin.val_zero, Nat.add_zero] using h0
  have h1' : (∑ j : Fin 256, qVals ⟨4 * j.val + 1, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 1)) (2 * x * x - 1) := h1
  have h2' : (∑ j : Fin 256, qVals ⟨4 * j.val + 2, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 2)) (2 * x * x - 1) := h2
  have h3' : (∑ j : Fin 256, qVals ⟨4 * j.val + 3, by omega⟩ * PTOP.ProtocolRecords.lineBasis j.val (2 * x * x - 1)) =
      PTOP.ProtocolRecords.lineEval (n := 256) (fun j => qVals (PTOP.ProtocolRecords.wire (n := 256) j 3)) (2 * x * x - 1) := h3
  rw [h0', h1', h2', h3']
  unfold PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.circleChannels
  ring

theorem eval_message_wide_spec (platform : I1.PlatformWord64)
    (q : WideRow) (qVals : Fin (4 * 256) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin 1024, CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin 1024, absWide q.val[j.val]! = qVals j)
    (pt : aspis_core.r0.domain.Point aspis_core.field.wide_exact.WideExact)
    (hx_c : CanonWide pt.x) (hy_c : CanonWide pt.y) :
    ∃ v, aspis_core.r0.encoder.eval_message
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField q pt = ok v ∧
      CanonWide v ∧
      absWide v = PTOP.ProtocolRecords.circleEval (n := 256) qVals (absWide pt.x) (absWide pt.y) := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨basis, hbasis, hb_spec⟩ := basis_values_wide_spec platform pt.x hx_c
  obtain ⟨r0, r1, hpair, cr0, cr1, er0, er1⟩ :=
    eval_pair_loop_spec platform q basis qVals (absWide pt.x) hq_c hq_e
      (fun i => (hb_spec i).1) (fun i => (hb_spec i).2)
      512 aspis_core.field.wide_exact.WideExact.ZERO aspis_core.field.wide_exact.WideExact.ZERO 0#usize
      (by omega) canonWide_zero canonWide_zero
      (by rw [absWide_zero, h0v]; simp) (by rw [absWide_zero, h0v]; simp)
  obtain ⟨yr1, hyr1, cyr1, eyr1⟩ := wide_mul_spec pt.y r1 hy_c cr1
  obtain ⟨res, hres, cres, eres⟩ := wide_add_spec r0 yr1 cr0 cyr1
  have hpair_fn : aspis_core.r0.encoder.eval_pair
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField q pt.x = ok (r0, r1) := by
    unfold aspis_core.r0.encoder.eval_pair
    rw [hbasis, bind_ok]
    simp only [aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO,
      bind_ok, hpair]
  refine ⟨res, ?_, cres, ?_⟩
  · unfold aspis_core.r0.encoder.eval_message
    rw [hpair_fn, bind_ok]
    change (do let t ← pt.y.mul r1; r0.add t) = ok res
    rw [hyr1, bind_ok, hres]
  · rw [eres, eyr1, er0, er1]
    exact circleEval_eq_pair_sum qVals (absWide pt.x) (absWide pt.y)

#print axioms eval_message_wide_spec

end PTOP.R2L.S8
end
