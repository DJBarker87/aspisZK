import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldGatherClaims
import Pin3FoldCarriedClaims

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem usize_wrapping_sub_val (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  have hb : b.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact b.hBounds
  have h1 : a.val + (UScalar.size .Usize - b.val) = UScalar.size .Usize + (a.val - b.val) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem statement_points_loop_spec
    (z : Array aspis_core.field.QM31 10#usize)
    (cz : ∀ c < 10, CanonQM31 z.val[c]!)
    (n : Nat) (successor : Array aspis_core.field.QM31 10#usize)
    (carry : aspis_core.field.QM31) (coordinate : Usize)
    (hn : coordinate.val = n) (hle : n ≤ 10)
    (ccarry : CanonQM31 carry)
    (hcarry : absQM31 carry = succCarry 10 (fun c => absQM31 z.val[c]!) (10 - n))
    (csucc : ∀ c, n ≤ c → c < 10 → CanonQM31 successor.val[c]!)
    (hsucc : ∀ c, n ≤ c → c < 10 →
      absQM31 successor.val[c]! = succPoint 10 (fun k => absQM31 z.val[k]!) c) :
    ∃ out, aspis_core.state_only_prefix.state_only_statement_points_loop z successor carry coordinate = ok out ∧
      (∀ c < 10, CanonQM31 out.val[c]!) ∧
      ∀ c < 10, absQM31 out.val[c]! = succPoint 10 (fun k => absQM31 z.val[k]!) c := by
  induction n generalizing successor carry coordinate with
  | zero =>
    have hng : ¬ (coordinate > 0#usize) := by
      intro h; have : coordinate.val > 0 := h; omega
    have hbody : aspis_core.state_only_prefix.state_only_statement_points_loop.body z successor carry coordinate =
        ok (.done successor) := by
      unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body
      simp only [hng, ↓reduceIte]
    refine ⟨successor, ?_, fun c hc => csucc c (Nat.zero_le _) hc, fun c hc => hsucc c (Nat.zero_le _) hc⟩
    unfold aspis_core.state_only_prefix.state_only_statement_points_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hgt : coordinate > 0#usize := by change coordinate.val > 0; omega
    have h1val : (1#usize).val = 1 := rfl
    have hc1_val : (Usize.wrapping_sub coordinate 1#usize).val = n := by
      rw [usize_wrapping_sub_val coordinate 1#usize (by omega)]; omega
    have hzlen : z.val.length = 10 := by simpa using z.property
    have hzlt : n < z.val.length := by omega
    have hzidx : Array.index_usize z (Usize.wrapping_sub coordinate 1#usize) = ok (z.val[n]!) := by
      simp [Array.index_usize, Slice.index_usize, hc1_val, List.getElem?_eq_getElem hzlt]
    obtain ⟨bc, hbc, cbc, abc⟩ := qm31_mul_spec z.val[n]! carry (cz n (by omega)) ccarry
    obtain ⟨q0, hq0, cq0, aq0⟩ := qm31_add_spec z.val[n]! carry (cz n (by omega)) ccarry
    obtain ⟨q1, hq1, cq1, aq1⟩ := qm31_add_spec bc bc cbc cbc
    obtain ⟨q2, hq2, cq2, aq2⟩ := qm31_sub_spec q0 q1 cq0 cq1
    have hslen : successor.val.length = 10 := by simpa using successor.property
    have hslt : (Usize.wrapping_sub coordinate 1#usize).val < 10 := by omega
    have hupd : ∃ s1, Array.update successor (Usize.wrapping_sub coordinate 1#usize) q2 = ok s1 ∧
        s1.val = successor.val.set n q2 := by
      have hslt_len : (Usize.wrapping_sub coordinate 1#usize).val < successor.val.length := by omega
      have hslt_len' : (coordinate.val + (Usize.size - 1)) % Usize.size < successor.val.length := by
        have h := Usize.wrapping_sub_val_eq coordinate 1#usize
        rw [h1val] at h
        have hsz : Usize.size = UScalar.size .Usize := by simp [Usize.size, UScalar.size_def, Usize.numBits]
        rw [hsz]
        omega
      have h1 : Array.update successor (Usize.wrapping_sub coordinate 1#usize) q2 =
          ok (Array.from (successor.val.set (Usize.wrapping_sub coordinate 1#usize).val q2) (by simp [List.length_set, hslen])) := by
        simp [Array.update, List.getElem?_eq_getElem hslt_len']
      refine ⟨_, h1, ?_⟩
      simp [hc1_val]
    obtain ⟨s1, hupd_eq, hupd_val⟩ := hupd
    have hbody : aspis_core.state_only_prefix.state_only_statement_points_loop.body z successor carry coordinate =
        ok (.cont (s1, bc, Usize.wrapping_sub coordinate 1#usize)) := by
      unfold aspis_core.state_only_prefix.state_only_statement_points_loop.body
      simp only [hgt, ↓reduceIte, hzidx, hbc, hq0, hq1, hq2, hupd_eq, lift, bind_ok]
    have hcarry1 : absQM31 bc = succCarry 10 (fun c => absQM31 z.val[c]!) (10 - n) := by
      have hsub : 10 - n = (10 - (n + 1)) + 1 := by omega
      rw [hsub, succCarry, show 10 - 1 - (10 - (n + 1)) = n by omega, abc, hcarry]
    have hslt' : n < successor.val.length := by omega
    have csucc1 : ∀ c, n ≤ c → c < 10 → CanonQM31 s1.val[c]! := by
      intro c hc1 hc2
      rw [hupd_val]
      by_cases heq : c = n
      · subst heq; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hslt']; exact cq2
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact csucc c (by omega) hc2
    have hsucc1 : ∀ c, n ≤ c → c < 10 →
        absQM31 s1.val[c]! = succPoint 10 (fun k => absQM31 z.val[k]!) c := by
      intro c hc1 hc2
      rw [hupd_val]
      by_cases heq : c = n
      · rw [heq]
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hslt']
        simp only [Option.getD_some, aq2, aq0, aq1, abc, hcarry, succPoint, show n < 10 by omega, ↓reduceIte]
        have : 10 - 1 - n = 10 - (n + 1) := by omega
        rw [this]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hsucc c (by omega) hc2
    obtain ⟨out, hout, cout, aout⟩ := ih s1 bc (Usize.wrapping_sub coordinate 1#usize) hc1_val (by omega) cbc hcarry1 csucc1 hsucc1
    refine ⟨out, ?_, cout, aout⟩
    unfold aspis_core.state_only_prefix.state_only_statement_points_loop
    exact loop_cont_step _ _ _ _ hbody hout

theorem statement_points_spec
    (z : Array aspis_core.field.QM31 10#usize)
    (cz : ∀ c < 10, CanonQM31 z.val[c]!) :
    ∃ pts, r1_wire.statement_points z = ok pts ∧
      pts.val[0]! = z ∧
      (∀ c < 10, CanonQM31 (pts.val[1]!).val[c]!) ∧
      (∀ c < 10, absQM31 (pts.val[1]!).val[c]! = succPoint 10 (fun k => absQM31 z.val[k]!) c) ∧
      (∀ c < 10, CanonQM31 (pts.val[2]!).val[c]!) ∧
      (∀ c < 10, absQM31 (pts.val[2]!).val[c]! = absorbedPoint (fun k => absQM31 z.val[k]!) c) := by
  unfold r1_wire.statement_points aspis_core.state_only_prefix.r0.statement_points
    aspis_core.state_only_prefix.state_only_statement_points
  simp only [lift, bind_ok]
  have hcoord : (Slice.len (Array.to_slice z)).val = 10 := by
    simp [Slice.len, Array.to_slice, z.property]
  obtain ⟨succ_arr, hsucc_eq, csucc, asucc⟩ :=
    statement_points_loop_spec z cz 10 z aspis_core.field.QM31.ONE (Slice.len (Array.to_slice z))
      hcoord (le_refl _) qm31_one_canon (by simp [qm31_one_abs, succCarry])
      (fun c hc1 hc2 => by omega) (fun c hc1 hc2 => by omega)
  have hzlen : z.val.length = 10 := by simpa using z.property
  have hz7 : Array.index_usize z 7#usize = ok (z.val[7]!) := by
    simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem (show 7 < z.val.length by omega)]
  obtain ⟨q1, hq1, cq1, aq1⟩ := qm31_sub_spec aspis_core.field.QM31.ONE z.val[7]! qm31_one_canon (cz 7 (by omega))
  have hupd7 : ∃ abs0, Array.update z 7#usize q1 = ok abs0 ∧ abs0.val = z.val.set 7 q1 := by
    simp [Array.update]
  obtain ⟨abs0, habs0_eq, habs0_val⟩ := hupd7
  have ha0len : abs0.val.length = 10 := by simpa using abs0.property
  have ha0_6 : abs0.val[6]! = z.val[6]! := by
    rw [habs0_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
  have ha6 : Array.index_usize abs0 6#usize = ok (z.val[6]!) := by
    rw [← ha0_6]
    simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem (show 6 < abs0.val.length by omega)]
  obtain ⟨q3, hq3, cq3, aq3⟩ := qm31_sub_spec aspis_core.field.QM31.ONE z.val[6]! qm31_one_canon (cz 6 (by omega))
  have hupd6 : ∃ abs1, Array.update abs0 6#usize q3 = ok abs1 ∧ abs1.val = abs0.val.set 6 q3 := by
    simp [Array.update]
  obtain ⟨abs1, habs1_eq, habs1_val⟩ := hupd6
  refine ⟨Array.make 3#usize [z, succ_arr, abs1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hsucc_eq, hz7, hq1, habs0_eq, ha6, hq3, habs1_eq, bind_ok]
  · simp [Array.make]
  · intro c hc; simpa [Array.make] using csucc c hc
  · intro c hc; simpa [Array.make] using asucc c hc
  · intro c hc
    have h2 : (Array.make 3#usize [z, succ_arr, abs1]).val[2]! = abs1 := by simp [Array.make]
    rw [h2, habs1_val]
    by_cases h6 : c = 6
    · subst h6; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact cq3
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD, habs0_val]
      by_cases h7 : c = 7
      · subst h7; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact cq1
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact cz c hc
  · intro c hc
    have h2 : (Array.make 3#usize [z, succ_arr, abs1]).val[2]! = abs1 := by simp [Array.make]
    rw [h2, habs1_val]
    by_cases h6 : c = 6
    · subst h6
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      simp [Option.getD_some, aq3, qm31_one_abs, absorbedPoint]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD, habs0_val]
      by_cases h7 : c = 7
      · subst h7
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        simp [Option.getD_some, aq1, qm31_one_abs, absorbedPoint]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        simp [absorbedPoint, h6, h7]

theorem folded_claims_spec
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (point : Array aspis_core.field.QM31 10#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (round : Nat) (hr : round < 10)
    (cs : Nat → QM31Exact) (s : QM31Exact)
    (half flips assignment : Usize)
    (hhalf : half.val = 2 ^ (9 - round))
    (hflips : flips.val = absorbedFlips round)
    (hass : assignment.val < half.val)
    (hpt : ∀ c < 10, absQM31 point.val[c]! = samplePoint 10 cs round s assignment.val c)
    (hplen : plain.val.length = 29 * half.val)
    (cplain : ∀ i < 29 * half.val, CanonQM31 plain.val[i]!)
    (hplain : ∀ l < 29, ∀ idx < half.val,
      absQM31 plain.val[l * half.val + idx]! =
        lineStep s false half.val (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) cs round) idx)
    (halen : absorbed.val.length = 29 * half.val)
    (cabs : ∀ i < 29 * half.val, CanonQM31 absorbed.val[i]!)
    (habs : ∀ l < 29, ∀ idx < half.val,
      absQM31 absorbed.val[l * half.val + idx]! =
        lineStep s (decide (round = 6 ∨ round = 7)) half.val
          (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint cs) round) idx) :
    ∃ claims, host_sumcheck.folded_claims plain absorbed columns point half flips assignment = ok claims ∧
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) ∧
      (∀ l < 29, absQM31 (claims.val[0]!).val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (samplePoint 10 cs round s assignment.val)) ∧
      (∀ l < 29, absQM31 (claims.val[1]!).val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (succPoint 10 (samplePoint 10 cs round s assignment.val))) ∧
      (∀ l < 29, absQM31 (claims.val[2]!).val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint (samplePoint 10 cs round s assignment.val))) := by
  unfold host_sumcheck.folded_claims
  simp only [lift, bind_ok]
  have hpow_le : half.val ≤ 512 := by
    rw [hhalf]
    have h1 : 2 ^ (9 - round) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbound : 29 * half.val < 4294967296 := by omega
  have h1val : (1#usize).val = 1 := rfl
  have ha1_val : (Usize.wrapping_add assignment 1#usize).val = assignment.val + 1 :=
    usize_wrapping_add_val assignment 1#usize (by omega)
  obtain ⟨c0, hc0, hc0_acc⟩ := gather_lane_claims_spec plain half assignment hbound (by omega) hass
  have hxor_val : (assignment ^^^ flips).val = assignment.val ^^^ flips.val :=
    BitVec.toNat_xor assignment.bv flips.bv
  have hxor_lt : (assignment ^^^ flips).val < half.val := by
    rw [hxor_val, hflips, hhalf]
    exact xor_lt_pow2 (by rwa [← hhalf]) (absorbedFlips_lt round hr)
  obtain ⟨c2, hc2, hc2_acc⟩ := gather_lane_claims_spec absorbed half (assignment ^^^ flips) hbound (by omega) hxor_lt
  have hnext : ∃ next,
      (if Usize.wrapping_add assignment 1#usize < half
       then host_sumcheck.gather_lane_claims plain half (Usize.wrapping_add assignment 1#usize)
       else do
         let a ← r1_wire.statement_points point
         let a1 ← Array.index_usize a 1#usize
         host_sumcheck.carried_claims columns a1) = ok next ∧
      (∀ l < 29, CanonQM31 next.val[l]!) ∧
      (∀ l < 29, absQM31 next.val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (succPoint 10 (samplePoint 10 cs round s assignment.val))) := by
    by_cases hlt : Usize.wrapping_add assignment 1#usize < half
    · have hlt_nat : assignment.val + 1 < half.val := by
        have : (Usize.wrapping_add assignment 1#usize).val < half.val := hlt; omega
      obtain ⟨c1, hc1, hc1_acc⟩ := gather_lane_claims_spec plain half (Usize.wrapping_add assignment 1#usize)
        hbound (by omega) (by omega)
      refine ⟨c1, by simp only [hlt, ↓reduceIte, lift, bind_ok, hc1], ?_, ?_⟩
      · intro l hl
        rw [hc1_acc l hl, ha1_val]
        exact cplain _ (by nlinarith)
      · intro l hl
        rw [hc1_acc l hl, ha1_val, hplain l hl (assignment.val + 1) hlt_nat, hhalf]
        exact lineStep_succ_eq_mle 10 round hr (fun row => absQM31 (columns.val[l]!).val[row]!)
          cs s assignment.val (by rwa [← hhalf])
    · obtain ⟨pts, hpts_eq, _, cpts1, apts1, _, _⟩ := statement_points_spec point cpoint
      have hpts_len : pts.val.length = 3 := by simpa using pts.property
      have hidx1 : Array.index_usize pts 1#usize = ok (pts.val[1]!) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem (show 1 < pts.val.length by omega)]
      obtain ⟨c1, hc1, cc1, ac1⟩ := carried_claims_spec columns hcols ccols pts.val[1]! cpts1
      refine ⟨c1, by simp only [hlt, ↓reduceIte, hpts_eq, hidx1, hc1, bind_ok], cc1, ?_⟩
      intro l hl
      rw [ac1 l hl]
      apply mle_congr
      intro c hc
      rw [apts1 c hc]
      simp only [succPoint, hc, ↓reduceIte]
      have hsc : ∀ d ≤ 10, succCarry 10 (fun k => absQM31 point.val[k]!) d =
          succCarry 10 (samplePoint 10 cs round s assignment.val) d := by
        intro d hd
        induction d with
        | zero => rfl
        | succ d ih =>
          simp only [succCarry, ih (by omega), hpt (10 - 1 - d) (by omega)]
      rw [hpt c hc, hsc (10 - 1 - c) (by omega)]
  obtain ⟨next, hnext_eq, cnext, anext⟩ := hnext
  have hm0 : (Array.make 3#usize [c0, next, c2]).val[0]! = c0 := by simp [Array.make]
  have hm1 : (Array.make 3#usize [c0, next, c2]).val[1]! = next := by simp [Array.make]
  have hm2 : (Array.make 3#usize [c0, next, c2]).val[2]! = c2 := by simp [Array.make]
  refine ⟨Array.make 3#usize [c0, next, c2], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hnext_eq, hc0, hc2, lift, bind_ok]
  · intro k hk l hl
    match k with
    | 0 => rw [hm0, hc0_acc l hl]; exact cplain _ (by nlinarith)
    | 1 => rw [hm1]; exact cnext l hl
    | 2 => rw [hm2, hc2_acc l hl]; exact cabs _ (by nlinarith)
    | k + 3 => omega
  · intro l hl
    rw [hm0, hc0_acc l hl, hplain l hl assignment.val hass, hhalf]
    exact lineStep_false_eq_mle 10 round hr (fun row => absQM31 (columns.val[l]!).val[row]!)
      cs s assignment.val (by rwa [← hhalf])
  · intro l hl
    rw [hm1]
    exact anext l hl
  · intro l hl
    rw [hm2, hc2_acc l hl, habs l hl (assignment ^^^ flips).val hxor_lt, hhalf, hxor_val, hflips]
    exact lineStep_absorbed_eq_mle round hr (fun row => absQM31 (columns.val[l]!).val[row]!)
      cs s assignment.val (by rwa [← hhalf])

#print axioms statement_points_spec
#print axioms folded_claims_spec

end Pin3Fold
