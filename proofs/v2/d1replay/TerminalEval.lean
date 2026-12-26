import d1replay.Terminal

/-!
# Witnessed step-by-step `F5` evaluator for `Payment.Pin3.terminalAt`

Avoids call-by-name kernel re-evaluation of `blockTableF5`, `localTableF5`, and
nested Poseidon rounds by accepting precomputed concrete `F5` witnesses for
`bs`, `ls`, `act`, each of the 11 single Poseidon rounds, the 24 payment
constraints, and the 2 copy helpers.
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Concrete V2.Cost
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

theorem external_congr_24 {f g : ℕ → F} (h : ∀ k < 24, f k = g k) (i : ℕ) (hi : i < 24) :
    Payment.external f i = Payment.external g i := by
  unfold Payment.external
  have hblk (m : ℕ) (hm : m < 24) :
      (let j := 4 * (m / 4)
       match m % 4 with
       | 0 => 2 * f j + 3 * f (j + 1) + f (j + 2) + f (j + 3)
       | 1 => f j + 2 * f (j + 1) + 3 * f (j + 2) + f (j + 3)
       | 2 => f j + f (j + 1) + 2 * f (j + 2) + 3 * f (j + 3)
       | _ => 3 * f j + f (j + 1) + f (j + 2) + 2 * f (j + 3)) =
      (let j := 4 * (m / 4)
       match m % 4 with
       | 0 => 2 * g j + 3 * g (j + 1) + g (j + 2) + g (j + 3)
       | 1 => g j + 2 * g (j + 1) + 3 * g (j + 2) + g (j + 3)
       | 2 => g j + g (j + 1) + 2 * g (j + 2) + 3 * g (j + 3)
       | _ => 3 * g j + g (j + 1) + g (j + 2) + 2 * g (j + 3)) := by
    dsimp only
    rw [h (4 * (m / 4)) (by omega), h (4 * (m / 4) + 1) (by omega),
        h (4 * (m / 4) + 2) (by omega), h (4 * (m / 4) + 3) (by omega)]
  dsimp only
  apply congrArg₂ (· + ·) (hblk i hi)
  refine Finset.sum_congr rfl fun gg _ => ?_
  have hm : 4 * gg.val + i % 4 < 24 := by have := gg.isLt; omega
  exact hblk (4 * gg.val + i % 4) hm

theorem externalRound_congr_rc {c₁ c₂ z : ℕ → F} (hc : ∀ k < 24, c₁ k = c₂ k)
    (i : ℕ) (hi : i < 24) :
    Payment.externalRound c₁ z i = Payment.externalRound c₂ z i := by
  unfold Payment.externalRound
  exact external_congr_24 (fun k hk => by rw [hc k hk]) i hi

theorem externalRound_step {c z v out : ℕ → F5} {zF : ℕ → F}
    (hz : ∀ k < 24, zF k = (z k).toF)
    (hv : ∀ i : Fin 24, fPow5 (fAdd (z i.val) (c i.val)) = v i.val)
    (hout : ∀ i : Fin 24, externalF5 v i.val = out i.val)
    (i : ℕ) (hi : i < 24) :
    Payment.externalRound (fun k => (c k).toF) zF i = (out i).toF := by
  unfold Payment.externalRound
  have harg : ∀ k < 24, (zF k + (c k).toF) ^ 5 = (v k).toF := by
    intro k hk
    rw [hz k hk, ← fAdd_toF, ← fPow5_toF, hv ⟨k, hk⟩]
  rw [external_congr_24 harg i hi, ← externalF5_toF, hout ⟨i, hi⟩]

theorem internalRound_step {c u y0 s : F5} {z out : ℕ → F5} {zF : ℕ → F} {uF : F}
    (hz : ∀ k < 24, zF k = (z k).toF)
    (hu : uF = u.toF)
    (hy0 : fPow5 (fAdd u c) = y0)
    (hs : fAdd y0 (sumF5 fun j : Fin 23 => z (j.val + 1)) = s)
    (hout : ∀ i : Fin 24,
      (if i.val = 0 then fSub s (fMulM 2 y0)
       else fAdd s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (z i.val))) = out i.val)
    (i : ℕ) (hi : i < 24) :
    Payment.internalRound c.toF zF uF i = (out i).toF := by
  unfold Payment.internalRound
  have hsum : (∑ j : Fin 24, if j.val = 0 then (uF + c.toF) ^ 5 else zF j.val) = s.toF := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ,
      show ∀ j : Fin 23, ¬(j.val + 1 = 0) by intro j; omega]
    rw [hu, ← fAdd_toF, ← fPow5_toF, hy0]
    have hrest : (∑ j : Fin 23, zF (j.val + 1)) = (sumF5 fun j : Fin 23 => z (j.val + 1)).toF := by
      rw [sumF5_toF]
      exact Finset.sum_congr rfl fun j _ => hz (j.val + 1) (by have := j.isLt; omega)
    rw [hrest, ← fAdd_toF, hs]
  rw [← hout ⟨i, hi⟩]
  dsimp only
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, fSub_toF, fMulM_toF, map_ofNat]
    rw [hsum, hu, ← fAdd_toF, ← fPow5_toF, hy0]
  · simp only [h0, ↓reduceIte, fAdd_toF, fMulM_toF, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [hsum, hz i hi]

theorem pack_congr_24 {f g : ℕ → F} (h : ∀ k < 24, f k = g k) (grp : ℕ) (hg : grp < 6) :
    Payment.pack f grp = Payment.pack g grp := by
  unfold Payment.pack
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h (4 * grp + j.val) (by have := j.isLt; omega)]

/-- Direct witnessed evaluation of `Payment.Pin3.terminalAt` in `F5`. -/
theorem terminalAt_of_witness (s : Statement) (z00 z01 z10 z11 theta : F5)
    (y : Fin 10 → F5) (mu eta : F5) (x : Fin 10 → F5) (a : Fin 4 → Col → F5)
    (bs ls : Array F5) (act : F5) (bSum : F5)
    (lFn : ℕ → F5)
    (s0_init s0_v0 s0_r0 s0_v1 s0_r1 : ℕ → F5)
    (rcExt0 rcExt1 : ℕ → F5)
    (ext_v0 ext_r0 ext_v1 ext_r1 : ℕ → F5)
    (rcQuad : Fin 4 → F5)
    (qu_y0 qu_s qv_y0 qv_s qw_y0 qw_s qo_y0 qo_s : F5)
    (q_u q_v q_w q_out : ℕ → F5)
    (rcDbl : Fin 2 → F5)
    (tu_y0 tu_s to_y0 to_s : F5)
    (two_u two_out : ℕ → F5)
    (payVals : Fin 24 → F5) (h31 h32 res : F5)
    (hbs : blockTableF5 x = bs)
    (hls : localTableF5 x = ls)
    (hact : activeAtF5 bs ls = act)
    (hlFn : ∀ i : Fin 16, ls[i.val]?.getD F5.zero = lFn i.val)
    (hbSum : sumF5 (fun r : Fin 57 => bs[r.val]?.getD F5.zero) = bSum)
    -- Poseidon step0: init -> full 0 -> full 1
    (hs0_init : ∀ i : Fin 24,
      externalF5 (fun k =>
        let z0 := a 0 (baseCol ⟨k % 27, by omega⟩)
        let fl := a 2 (baseCol ⟨k % 27, by omega⟩)
        if k < 14 then fAdd z0 fl else z0) i.val = s0_init i.val)
    (hs0_v0 : ∀ i : Fin 24, fPow5 (fAdd (s0_init i.val) (extRCF5 0 i.val)) = s0_v0 i.val)
    (hs0_r0 : ∀ i : Fin 24, externalF5 s0_v0 i.val = s0_r0 i.val)
    (hs0_v1 : ∀ i : Fin 24, fPow5 (fAdd (s0_r0 i.val) (extRCF5 1 i.val)) = s0_v1 i.val)
    (hs0_r1 : ∀ i : Fin 24, externalF5 s0_v1 i.val = s0_r1 i.val)
    -- Poseidon ext2: fullRC 0 -> fullRC 1
    (hrcExt0 : ∀ i : Fin 24, fullRCF5 lFn 0 i.val = rcExt0 i.val)
    (hrcExt1 : ∀ i : Fin 24, fullRCF5 lFn 1 i.val = rcExt1 i.val)
    (hext_v0 : ∀ i : Fin 24,
      fPow5 (fAdd (a 0 (baseCol ⟨i.val % 27, by omega⟩)) (rcExt0 i.val)) = ext_v0 i.val)
    (hext_r0 : ∀ i : Fin 24, externalF5 ext_v0 i.val = ext_r0 i.val)
    (hext_v1 : ∀ i : Fin 24, fPow5 (fAdd (ext_r0 i.val) (rcExt1 i.val)) = ext_v1 i.val)
    (hext_r1 : ∀ i : Fin 24, externalF5 ext_v1 i.val = ext_r1 i.val)
    -- Poseidon fourRounds: u -> v -> w -> out
    (hrcQuad : ∀ d : Fin 4, quadRCF5 lFn d.val = rcQuad d)
    (hqu_y0 : fPow5 (fAdd (a 0 (baseCol ⟨0, by decide⟩)) (rcQuad 0)) = qu_y0)
    (hqu_s : fAdd qu_y0 (sumF5 fun j : Fin 23 => a 0 (baseCol ⟨(j.val + 1) % 27, by omega⟩)) = qu_s)
    (hqu : ∀ i : Fin 24,
      (if i.val = 0 then fSub qu_s (fMulM 2 qu_y0)
       else fAdd qu_s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (a 0 (baseCol ⟨i.val % 27, by omega⟩)))) = q_u i.val)
    (hqv_y0 : fPow5 (fAdd (a 0 (baseCol ⟨24, by decide⟩)) (rcQuad 1)) = qv_y0)
    (hqv_s : fAdd qv_y0 (sumF5 fun j : Fin 23 => q_u (j.val + 1)) = qv_s)
    (hqv : ∀ i : Fin 24,
      (if i.val = 0 then fSub qv_s (fMulM 2 qv_y0)
       else fAdd qv_s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (q_u i.val))) = q_v i.val)
    (hqw_y0 : fPow5 (fAdd (a 0 (baseCol ⟨25, by decide⟩)) (rcQuad 2)) = qw_y0)
    (hqw_s : fAdd qw_y0 (sumF5 fun j : Fin 23 => q_v (j.val + 1)) = qw_s)
    (hqw : ∀ i : Fin 24,
      (if i.val = 0 then fSub qw_s (fMulM 2 qw_y0)
       else fAdd qw_s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (q_v i.val))) = q_w i.val)
    (hqo_y0 : fPow5 (fAdd (a 0 (baseCol ⟨26, by decide⟩)) (rcQuad 3)) = qo_y0)
    (hqo_s : fAdd qo_y0 (sumF5 fun j : Fin 23 => q_w (j.val + 1)) = qo_s)
    (hqo : ∀ i : Fin 24,
      (if i.val = 0 then fSub qo_s (fMulM 2 qo_y0)
       else fAdd qo_s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (q_w i.val))) = q_out i.val)
    -- Poseidon twoRounds: u -> out
    (hrcDbl : ∀ d : Fin 2, doubleRCF5 lFn d.val = rcDbl d)
    (htu_y0 : fPow5 (fAdd (a 0 (baseCol ⟨0, by decide⟩)) (rcDbl 0)) = tu_y0)
    (htu_s : fAdd tu_y0 (sumF5 fun j : Fin 23 => a 0 (baseCol ⟨(j.val + 1) % 27, by omega⟩)) = tu_s)
    (htu : ∀ i : Fin 24,
      (if i.val = 0 then fSub tu_s (fMulM 2 tu_y0)
       else fAdd tu_s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (a 0 (baseCol ⟨i.val % 27, by omega⟩)))) = two_u i.val)
    (hto_y0 : fPow5 (fAdd (two_u 0) (rcDbl 1)) = to_y0)
    (hto_s : fAdd to_y0 (sumF5 fun j : Fin 23 => two_u (j.val + 1)) = to_s)
    (hto : ∀ i : Fin 24,
      (if i.val = 0 then fSub to_s (fMulM 2 to_y0)
       else fAdd to_s (fMulM ((2 ^ (i.val - 1) : ℕ) : M) (two_u i.val))) = two_out i.val)
    -- Payment & helpers & final combine
    (hpay : ∀ j : Fin 24,
      paymentSumF5 s bs ls
        (fun k => a 0 (baseCol ⟨k % 27, by omega⟩))
        (fun k => a 1 (baseCol ⟨k % 27, by omega⟩))
        (fun k => a 2 (baseCol ⟨k % 27, by omega⟩)) j.val = payVals j)
    (hh31 : helperAtF5 s bs ls act (a 0) z00 z01 (a 0 27) = h31)
    (hh32 : helperAtF5 s bs ls act (a 0) z10 z11 (a 0 28) = h32)
    (hres :
      let st1 (k : ℕ) := a 1 (baseCol ⟨k % 27, by omega⟩)
      let qErr (k : ℕ) := match k with
        | 0 => fSub (a 0 (baseCol ⟨24, by decide⟩)) (q_u 0)
        | 1 => fSub (a 0 (baseCol ⟨25, by decide⟩)) (q_v 0)
        | 2 => fSub (a 0 (baseCol ⟨26, by decide⟩)) (q_w 0)
        | _ => F5.zero
      let ps : PosStatesF5 := ⟨lFn, bSum, s0_r1, ext_r1, (q_out, qErr), two_out⟩
      let pts : Fin 33 → F5 := fun j =>
        if j.val < 7 then evalPosF5 ps st1 j.val
        else if h : j.val < 31 then payVals ⟨j.val - 7, by omega⟩
        else if j.val = 31 then h31
        else h32
      let comp := fEval (List.ofFn pts) theta
      let eqF := (List.ofFn fun i : Fin 10 =>
        fAdd (fMul (fSub F5.one (y i)) (fSub F5.one (x i))) (fMul (y i) (x i))).foldl fMul F5.one
      let mu2 := fMul mu mu
      fAdd (a 3 29) (fMul eta (fAdd (fMul eqF comp)
        (fMul (fAdd mu (fMul mu2 (fSub F5.one act))) (fAdd (a 0 27) (fMul mu2 (a 0 28)))))) = res) :
    Pin3.terminalAt s ((z00.toF, z01.toF), (z10.toF, z11.toF)) theta.toF
      (fun i => (y i).toF) mu.toF eta.toF (fun i => (x i).toF) (fun b c => (a b c).toF) = res.toF := by
  let st (b : Fin 4) (k : ℕ) : F5 := a b (baseCol ⟨k % 27, by omega⟩)
  let qErr (k : ℕ) : F5 := match k with
    | 0 => fSub (a 0 (baseCol ⟨24, by decide⟩)) (q_u 0)
    | 1 => fSub (a 0 (baseCol ⟨25, by decide⟩)) (q_v 0)
    | 2 => fSub (a 0 (baseCol ⟨26, by decide⟩)) (q_w 0)
    | _ => F5.zero
  let ps : PosStatesF5 := ⟨lFn, bSum, s0_r1, ext_r1, (q_out, qErr), two_out⟩
  have hl (k : ℕ) (hk : k < 16) : (lFn k).toF = localSelector (fun i => (x i).toF) k := by
    rw [← hlFn ⟨k, hk⟩, ← hls]; simp [localTableF5, hk, localSelectorF5_toF]
  have hb : bSum.toF = block (fun i => (x i).toF) := by
    rw [← hbSum, ← hbs, sumF5_toF]; unfold block
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : r.val < 64 := by have := r.isLt; omega
    simp [blockTableF5, hr, blockSelectorF5_toF]
  have hs0 : ∀ i < 24, (Payment.step 0 (fun k => (st 0 k).toF) (fun k => (st 2 k).toF)).1 i = (s0_r1 i).toF := by
    have hi0 : ∀ i < 24, Payment.external (fun k => if k < 14 then (st 0 k).toF + (st 2 k).toF else (st 0 k).toF) i = (s0_init i).toF := by
      intro i hi
      have harg : ∀ k < 24, (if k < 14 then (st 0 k).toF + (st 2 k).toF else (st 0 k).toF) =
          (if k < 14 then fAdd (st 0 k) (st 2 k) else st 0 k).toF := by
        intro k _; split <;> simp [fAdd_toF]
      rw [external_congr_24 harg i hi, ← externalF5_toF, hs0_init ⟨i, hi⟩]
    have hr0 : ∀ i < 24, Payment.full 0 (Payment.external fun k => if k < 14 then (st 0 k).toF + (st 2 k).toF else (st 0 k).toF) i = (s0_r0 i).toF := by
      intro i hi
      have hrc : ∀ k < 24, Payment.extRC 0 k = (extRCF5 0 k).toF := fun k _ => (extRCF5_toF 0 k).symm
      exact (externalRound_congr_rc hrc i hi).trans (externalRound_step hi0 hs0_v0 hs0_r0 i hi)
    intro i hi
    unfold Payment.step; rw [ite_eq_left rfl]; dsimp only
    have hrc : ∀ k < 24, Payment.extRC 1 k = (extRCF5 1 k).toF := fun k _ => (extRCF5_toF 1 k).symm
    exact (externalRound_congr_rc hrc i hi).trans (externalRound_step hr0 hs0_v1 hs0_r1 i hi)
  have hext2 : ∀ i < 24,
      Payment.externalRound (Payment.fullRC (localSelector fun i => (x i).toF) 1)
        (Payment.externalRound (Payment.fullRC (localSelector fun i => (x i).toF) 0) (fun k => (st 0 k).toF)) i =
      (ext_r1 i).toF := by
    have hrc0' : ∀ k < 24, Payment.fullRC (localSelector fun i => (x i).toF) 0 k = (rcExt0 k).toF := by
      intro k hk
      rw [← hrcExt0 ⟨k, hk⟩, fullRCF5_toF]
      simp only [Payment.fullRC, hl 1 (by decide), hl 9 (by decide), hl 10 (by decide)]
    have hrc1' : ∀ k < 24, Payment.fullRC (localSelector fun i => (x i).toF) 1 k = (rcExt1 k).toF := by
      intro k hk
      rw [← hrcExt1 ⟨k, hk⟩, fullRCF5_toF]
      simp only [Payment.fullRC, hl 1 (by decide), hl 9 (by decide), hl 10 (by decide)]
    have hstep0 : ∀ i < 24,
        Payment.externalRound (Payment.fullRC (localSelector fun i => (x i).toF) 0) (fun k => (st 0 k).toF) i = (ext_r0 i).toF := by
      intro i hi
      exact (externalRound_congr_rc hrc0' i hi).trans
        (externalRound_step (z := st 0) (fun _ _ => rfl) hext_v0 hext_r0 i hi)
    intro i hi
    exact (externalRound_congr_rc hrc1' i hi).trans
      (externalRound_step hstep0 hext_v1 hext_r1 i hi)
  have hquadRC (d : Fin 4) : Payment.quadRC (localSelector fun i => (x i).toF) d.val = (rcQuad d).toF := by
    rw [← hrcQuad d, quadRCF5_toF]
    simp only [Payment.quadRC, hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide)]
  have hq_u_F : ∀ i < 24, Payment.internalRound (Payment.quadRC (localSelector fun i => (x i).toF) 0)
      (fun k => (st 0 k).toF) (st 0 0).toF i = (q_u i).toF := by
    intro i hi; rw [show Payment.quadRC (localSelector fun i => (x i).toF) 0 = (rcQuad 0).toF from hquadRC 0]
    exact internalRound_step (z := st 0) (u := st 0 0) (fun _ _ => rfl) rfl hqu_y0 hqu_s hqu i hi
  have hq_v_F : ∀ i < 24, Payment.internalRound (Payment.quadRC (localSelector fun i => (x i).toF) 1)
      (Payment.internalRound (Payment.quadRC (localSelector fun i => (x i).toF) 0)
        (fun k => (st 0 k).toF) (st 0 0).toF) (st 0 24).toF i = (q_v i).toF := by
    intro i hi; rw [show Payment.quadRC (localSelector fun i => (x i).toF) 1 = (rcQuad 1).toF from hquadRC 1]
    exact internalRound_step (u := st 0 24) hq_u_F rfl hqv_y0 hqv_s hqv i hi
  have hq_w_F : ∀ i < 24, Payment.internalRound (Payment.quadRC (localSelector fun i => (x i).toF) 2)
      (Payment.internalRound (Payment.quadRC (localSelector fun i => (x i).toF) 1)
        (Payment.internalRound (Payment.quadRC (localSelector fun i => (x i).toF) 0)
          (fun k => (st 0 k).toF) (st 0 0).toF) (st 0 24).toF) (st 0 25).toF i = (q_w i).toF := by
    intro i hi; rw [show Payment.quadRC (localSelector fun i => (x i).toF) 2 = (rcQuad 2).toF from hquadRC 2]
    exact internalRound_step (u := st 0 25) hq_v_F rfl hqw_y0 hqw_s hqw i hi
  have hq_out_F : ∀ i < 24, (Payment.fourRounds (Payment.quadRC (localSelector fun i => (x i).toF))
      (fun k => (st 0 k).toF)).1 i = (q_out i).toF := by
    intro i hi; unfold Payment.fourRounds; dsimp only
    rw [show Payment.quadRC (localSelector fun i => (x i).toF) 3 = (rcQuad 3).toF from hquadRC 3]
    exact internalRound_step (u := st 0 26) hq_w_F rfl hqo_y0 hqo_s hqo i hi
  have hq_err_F : ∀ i < 4, (Payment.fourRounds (Payment.quadRC (localSelector fun i => (x i).toF))
      (fun k => (st 0 k).toF)).2 i = (qErr i).toF := by
    intro i hi; unfold Payment.fourRounds; dsimp only
    interval_cases i
    · change (st 0 24).toF - _ = (fSub (a 0 (baseCol ⟨24, by decide⟩)) (q_u 0)).toF
      rw [fSub_toF, hq_u_F 0 (by decide)]
    · change (st 0 25).toF - _ = (fSub (a 0 (baseCol ⟨25, by decide⟩)) (q_v 0)).toF
      rw [fSub_toF, hq_v_F 0 (by decide)]
    · change (st 0 26).toF - _ = (fSub (a 0 (baseCol ⟨26, by decide⟩)) (q_w 0)).toF
      rw [fSub_toF, hq_w_F 0 (by decide)]
    · change (0 : F) = F5.zero.toF; exact F5.toF_zero.symm
  have hdblRC (d : Fin 2) : Payment.doubleRC (localSelector fun i => (x i).toF) d.val = (rcDbl d).toF := by
    rw [← hrcDbl d, doubleRCF5_toF]
    simp only [Payment.doubleRC, hl 6 (by decide), hl 7 (by decide), hl 8 (by decide)]
  have htwo_u_F : ∀ i < 24, Payment.internalRound (Payment.doubleRC (localSelector fun i => (x i).toF) 0)
      (fun k => (st 0 k).toF) (st 0 0).toF i = (two_u i).toF := by
    intro i hi; rw [show Payment.doubleRC (localSelector fun i => (x i).toF) 0 = (rcDbl 0).toF from hdblRC 0]
    exact internalRound_step (z := st 0) (u := st 0 0) (fun _ _ => rfl) rfl htu_y0 htu_s htu i hi
  have htwo_out_F : ∀ i < 24, Payment.twoRounds (Payment.doubleRC (localSelector fun i => (x i).toF))
      (fun k => (st 0 k).toF) i = (two_out i).toF := by
    intro i hi; unfold Payment.twoRounds; dsimp only
    rw [show Payment.doubleRC (localSelector fun i => (x i).toF) 1 = (rcDbl 1).toF from hdblRC 1]
    exact internalRound_step (u := two_u 0) htwo_u_F (htwo_u_F 0 (by decide)) hto_y0 hto_s hto i hi
  have hpos (g : ℕ) (hg : g < 7) :
      (evalPosF5 ps (st 1) g).toF =
        evaluatePoseidon24Quad (localSelector fun i => (x i).toF) (block fun i => (x i).toF)
          (fun k => (st 0 k).toF) (fun k => (st 1 k).toF) (fun k => (st 2 k).toF) g := by
    unfold evalPosF5 evaluatePoseidon24Quad; dsimp only [ps]
    by_cases h6 : g < 6
    · rw [ite_eq_left h6, ite_eq_left h6]
      have hp0 : (packF5 s0_r1 g).toF = Payment.pack (Payment.step 0 (fun k => (st 0 k).toF) (fun k => (st 2 k).toF)).1 g :=
        (packF5_toF s0_r1 g).trans (pack_congr_24 (fun k hk => (hs0 k hk).symm) g h6)
      have hp1 : (packF5 ext_r1 g).toF = Payment.pack (Payment.externalRound
          (Payment.fullRC (localSelector fun i => (x i).toF) 1)
          (Payment.externalRound (Payment.fullRC (localSelector fun i => (x i).toF) 0) (fun k => (st 0 k).toF))) g :=
        (packF5_toF ext_r1 g).trans (pack_congr_24 (fun k hk => (hext2 k hk).symm) g h6)
      have hp2 : (packF5 q_out g).toF = Payment.pack (Payment.fourRounds
          (Payment.quadRC (localSelector fun i => (x i).toF)) (fun k => (st 0 k).toF)).1 g :=
        (packF5_toF q_out g).trans (pack_congr_24 (fun k hk => (hq_out_F k hk).symm) g h6)
      have hp3 : (packF5 two_out g).toF = Payment.pack (Payment.twoRounds
          (Payment.doubleRC (localSelector fun i => (x i).toF)) (fun k => (st 0 k).toF)) g :=
        (packF5_toF two_out g).trans (pack_congr_24 (fun k hk => (htwo_out_F k hk).symm) g h6)
      simp only [fMul_toF, fAdd_toF, fSub_toF, packF5_toF, hb,
        hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
        hl 4 (by decide), hl 5 (by decide), hl 6 (by decide), hl 7 (by decide),
        hl 8 (by decide), hl 9 (by decide), hl 10 (by decide),
        hp0, hp1, hp2, hp3]
      ring
    · rw [ite_eq_right h6, ite_eq_right h6]
      have hpq : (packF5 qErr 0).toF = Payment.pack (Payment.fourRounds
          (Payment.quadRC (localSelector fun i => (x i).toF)) (fun k => (st 0 k).toF)).2 0 := by
        rw [packF5_toF]; unfold Payment.pack
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.mul_zero, Nat.zero_add, hq_err_F j.val j.isLt]
      simp only [fMul_toF, fAdd_toF, hb,
        hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide), hpq]
      ring
  have hpts : (fun j : Fin 33 =>
      (if j.val < 7 then evalPosF5 ps (st 1) j.val
       else if h : j.val < 31 then payVals ⟨j.val - 7, by omega⟩
       else if j.val = 31 then h31
       else h32).toF) =
      Pin3.atPoint s ((z00.toF, z01.toF), (z10.toF, z11.toF))
        (fun i => (x i).toF) (fun b c => (a b c).toF) := by
    funext j; unfold Pin3.atPoint
    by_cases h7 : j.val < 7
    · rw [ite_eq_left h7, ite_eq_left h7]; exact hpos j.val h7
    · rw [ite_eq_right h7, ite_eq_right h7]
      by_cases h31' : j.val < 31
      · rw [dite_eq_left h31', ite_eq_left h31']
        rw [← hpay ⟨j.val - 7, by omega⟩, ← hbs, ← hls]
        exact paymentSumF5_toF s x (st 0) (st 1) (st 2) (j.val - 7) (by omega)
      · rw [dite_eq_right h31', ite_eq_right h31']
        by_cases heq : j.val = 31
        · rw [ite_eq_left heq, ite_eq_left heq, ← hh31, ← hact, ← hbs, ← hls]
          exact helperAtF5_toF s x a z00 z01 (a 0 27)
        · rw [ite_eq_right heq, ite_eq_right heq, ← hh32, ← hact, ← hbs, ← hls]
          exact helperAtF5_toF s x a z10 z11 (a 0 28)
  have hact_toF : act.toF = Pin3.activeAt (fun i => (x i).toF) := by
    rw [← hact, ← hbs, ← hls]; exact activeAtF5_toF x
  have heqF :
      ((List.ofFn fun i : Fin 10 =>
        fAdd (fMul (fSub F5.one (y i)) (fSub F5.one (x i))) (fMul (y i) (x i))).foldl fMul F5.one).toF =
      ∏ i : Fin 10, ((1 - (y i).toF) * (1 - (x i).toF) + (y i).toF * (x i).toF) := by
    have hfold : ∀ (l : List F5) (init : F5), (l.foldl fMul init).toF = init.toF * (l.map F5.toF).prod := by
      intro l; induction l with
      | nil => intro init; simp
      | cons hd tl ih => intro init; rw [List.foldl_cons, ih, fMul_toF, List.map_cons, List.prod_cons]; ring
    rw [hfold, F5.toF_one, one_mul, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [fAdd_toF, fMul_toF, fSub_toF, F5.toF_one]
  rw [← hres]
  unfold Pin3.terminalAt
  dsimp only
  dsimp only [ps, qErr, st] at hpts
  simp only [fAdd_toF, fMul_toF, fSub_toF, F5.toF_one, fEval_ofFn, hpts, heqF, hact_toF]
  ring

#print axioms terminalAt_of_witness
end V2Model.D1Replay
