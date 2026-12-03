import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldLineValues
import Pin3FoldSampleSum
import Pin3FoldStep

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem u32_cast_usize_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, ← UScalar.size_def]
  have hs := usize_size_ge
  have hx : x.val < 4294967296 := x.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private theorem qm31_from_m31_spec (s : U32) (hs : CanonM31 s) :
    ∃ c q, aspis_core.field.CM31.from_m31 s = ok c ∧
      aspis_core.field.QM31.from_cm31 c = ok q ∧
      CanonQM31 q ∧
      absQM31 q = (s.val : QM31Exact) := by
  refine ⟨{ a := s, b := aspis_core.field.M31.ZERO },
    { c0 := { a := s, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO },
    by unfold aspis_core.field.CM31.from_m31; rfl,
    by unfold aspis_core.field.QM31.from_cm31; rfl, ?_, ?_⟩
  · have hz : CanonM31 aspis_core.field.M31.ZERO := by
      unfold CanonM31 M31P aspis_core.field.M31.ZERO; decide
    have hzc : CanonCM31 aspis_core.field.CM31.ZERO := by
      unfold aspis_core.field.CM31.ZERO CanonCM31 CanonM31 M31P; decide
    exact ⟨⟨hs, hz⟩, hzc⟩
  · have hcm : (s.val : CM31Exact) = ⟨absM31 s, 0⟩ := by ext <;> simp [absM31]
    have h0m : absM31 aspis_core.field.M31.ZERO = 0 := by
      unfold absM31 aspis_core.field.M31.ZERO; rfl
    have h0c : absCM31 aspis_core.field.CM31.ZERO = 0 := by
      unfold aspis_core.field.CM31.ZERO; ext <;> rfl
    have hq_nat : (s.val : QM31Exact) = ⟨(s.val : CM31Exact), 0⟩ := by
      ext <;> simp
    rw [hq_nat, hcm]
    ext
    · rfl
    · exact h0m
    · exact congrArg QuadraticAlgebra.re h0c
    · exact congrArg QuadraticAlgebra.im h0c

private theorem folded_round_values_loop_spec
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (cs : Nat → QM31Exact)
    (round remaining : U32) (half flips : Usize) (flip_sample : Bool)
    (hr : round.val < 10)
    (hrr : round.val + 1 + remaining.val = 10)
    (hhalf : half.val = 2 ^ (9 - round.val))
    (hflips : flips.val = absorbedFlips round.val)
    (hfs : flip_sample = decide (round.val = 6 ∨ round.val = 7))
    (htab : FoldedInv columns cs round.val tables)
    (n : Nat) (point : Array aspis_core.field.QM31 10#usize) (compose : F)
    (values : Array aspis_core.field.QM31 28#usize) (sample : U32)
    (hn : sample.val + n = 28)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (cvals : ∀ j < sample.val, CanonQM31 values.val[j]!)
    (hvals : ∀ j < sample.val, absQM31 values.val[j]! =
      ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val (j : QM31Exact) a) k))
          (fun c => samplePoint 10 cs round.val (j : QM31Exact) a c.val)) :
    ∃ valsOut pointOut composeOut,
      host_sumcheck.folded_round_values_loop inst tables columns point round compose remaining half flips flip_sample values sample =
        ok (.Ok valsOut, pointOut, composeOut) ∧
      (∀ c < 10, CanonQM31 pointOut.val[c]!) ∧
      (∀ c < round.val, pointOut.val[c]! = point.val[c]!) ∧
      (∀ j < 28, CanonQM31 valsOut.val[j]!) ∧
      ∀ j : Nat, j < 28 → absQM31 valsOut.val[j]! =
        ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
          evalCompose
            (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (samplePoint 10 cs round.val (j : QM31Exact) a) k))
            (fun c => samplePoint 10 cs round.val (j : QM31Exact) a c.val) := by
  induction n generalizing point compose values sample with
  | zero =>
    have hge : ¬ (sample < 28#u32) := by
      intro h; have : sample.val < 28 := h; omega
    have hbody : host_sumcheck.folded_round_values_loop.body inst tables columns round remaining half flips flip_sample point compose values sample =
        ok (.done (.Ok values, point, compose)) := by
      unfold host_sumcheck.folded_round_values_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨values, point, compose, ?_, cpoint, fun c _ => rfl,
      fun j hj => cvals j (by omega), fun j hj => hvals j (by omega)⟩
    unfold host_sumcheck.folded_round_values_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : sample.val < 28 := by omega
    have hlt : sample < 28#u32 := hlt_nat
    have hsamp_c : CanonM31 sample := by unfold CanonM31 M31P; omega
    obtain ⟨cm, qm, hcm, hqm, cqm, aqm⟩ := qm31_from_m31_spec sample hsamp_c
    set ridx := UScalar.cast .Usize round
    have hrcast : ridx.val = round.val := u32_cast_usize_val round
    have hplen : point.val.length = 10 := by simpa using point.property
    have hrlt : ridx.val < 10 := by omega
    have hupd_pt : ∃ point1, Array.update point ridx qm = ok point1 ∧
        point1.val = point.val.set round.val qm := by
      simp [Array.update, hrlt]
      rw [hrcast]
    obtain ⟨point1, hpt1_eq, hpt1_val⟩ := hupd_pt
    rcases htab with ⟨hsize, hplen_t, cplain_t, hplain_t, halen_t, cabs_t, habs_t⟩
    have hdp : (alloc.vec.Vec.deref tables.plain).val = tables.plain.val := by simp [alloc.vec.Vec.deref]
    have hda : (alloc.vec.Vec.deref tables.absorbed).val = tables.absorbed.val := by simp [alloc.vec.Vec.deref]
    have hpow2 : 2 ^ (10 - round.val) = 2 * 2 ^ (9 - round.val) := by
      have : 10 - round.val = (9 - round.val) + 1 := by omega
      rw [this, pow_succ']
    have hhalf_le : half.val ≤ 512 := by
      rw [hhalf]
      have h1 : 2 ^ (9 - round.val) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have cplain_idx : ∀ i < 29 * tables.size.val, CanonQM31 (alloc.vec.Vec.deref tables.plain).val[i]! := by
      intro i hi; rw [hdp]
      have hlti : i < tables.plain.val.length := by omega
      apply cplain_t; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlti]; exact List.getElem_mem hlti
    have cabs_idx : ∀ i < 29 * tables.size.val, CanonQM31 (alloc.vec.Vec.deref tables.absorbed).val[i]! := by
      intro i hi; rw [hda]
      have hlti : i < tables.absorbed.val.length := by omega
      apply cabs_t; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlti]; exact List.getElem_mem hlti
    obtain ⟨plain_v, hlp, hlp_len, clp, alp⟩ :=
      line_values_spec (alloc.vec.Vec.deref tables.plain) tables.size sample false hsamp_c
        half.val (by omega) hhalf_le (by rw [hdp]; omega) cplain_idx
    obtain ⟨abs_v, hla, hla_len, cla, ala⟩ :=
      line_values_spec (alloc.vec.Vec.deref tables.absorbed) tables.size sample flip_sample hsamp_c
        half.val (by omega) hhalf_le (by rw [hda]; omega) cabs_idx
    have hdp2 : (alloc.vec.Vec.deref plain_v).val = plain_v.val := by simp [alloc.vec.Vec.deref]
    have hda2 : (alloc.vec.Vec.deref abs_v).val = abs_v.val := by simp [alloc.vec.Vec.deref]
    have cpoint1 : ∀ c < 10, CanonQM31 point1.val[c]! := by
      intro c hc; rw [hpt1_val]
      by_cases heq : c = round.val
      · subst heq; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact cqm
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact cpoint c hc
    have hpref1 : ∀ c < round.val, absQM31 point1.val[c]! = cs c := by
      intro c hc; rw [hpt1_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
      exact hpref c hc
    have hcur1 : absQM31 point1.val[round.val]! = (sample.val : QM31Exact) := by
      rw [hpt1_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact aqm
    have clp_idx : ∀ i < 29 * half.val, CanonQM31 (alloc.vec.Vec.deref plain_v).val[i]! := by
      intro i hi; rw [hdp2]
      have hlti : i < plain_v.val.length := by omega
      apply clp; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlti]; exact List.getElem_mem hlti
    have cla_idx : ∀ i < 29 * half.val, CanonQM31 (alloc.vec.Vec.deref abs_v).val[i]! := by
      intro i hi; rw [hda2]
      have hlti : i < abs_v.val.length := by omega
      apply cla; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlti]; exact List.getElem_mem hlti
    have alp' : ∀ l < 29, ∀ idx < half.val,
        absQM31 (alloc.vec.Vec.deref plain_v).val[l * half.val + idx]! =
          lineStep (sample.val : QM31Exact) false half.val
            (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) cs round.val) idx := by
      intro l hl idx hidx
      rw [hdp2, alp l hl idx hidx]
      simp only [lineStep, Bool.false_eq_true, ↓reduceIte, hdp, hsize]
      rw [hplain_t l hl idx (by omega), hplain_t l hl (half.val + idx) (by omega)]
    have ala' : ∀ l < 29, ∀ idx < half.val,
        absQM31 (alloc.vec.Vec.deref abs_v).val[l * half.val + idx]! =
          lineStep (sample.val : QM31Exact) (decide (round.val = 6 ∨ round.val = 7)) half.val
            (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint cs) round.val) idx := by
      intro l hl idx hidx
      rw [hda2, ala l hl idx hidx, hfs]
      simp only [lineStep, hda, hsize]
      rw [habs_t l hl idx (by omega), habs_t l hl (half.val + idx) (by omega)]
    obtain ⟨val, point2, compose1, hfss, cval, cpoint2, hpref2, aval⟩ :=
      folded_sample_sum_spec inst evalCompose hcompose
        (alloc.vec.Vec.deref plain_v) (alloc.vec.Vec.deref abs_v) columns hcols ccols
        point1 cpoint1 round remaining half flips compose hrr hhalf hflips cs (sample.val : QM31Exact)
        hpref1 hcur1 (by rw [hdp2]; exact hlp_len) clp_idx alp' (by rw [hda2]; exact hla_len) cla_idx ala'
    set sidx := UScalar.cast .Usize sample
    have hscast : sidx.val = sample.val := u32_cast_usize_val sample
    have hvlen : values.val.length = 28 := by simpa using values.property
    have hslt : sidx.val < 28 := by omega
    have hupd_v : ∃ vals1, Array.update values sidx val = ok vals1 ∧
        vals1.val = values.val.set sample.val val := by
      simp [Array.update, hslt]
      rw [hscast]
    obtain ⟨vals1, hv1_eq, hv1_val⟩ := hupd_v
    have h1u32 : (1#u32).val = 1 := rfl
    have hs1_val : (U32.wrapping_add sample 1#u32).val = sample.val + 1 :=
      u32_wrapping_add_val sample 1#u32 (by omega)
    have hbody : host_sumcheck.folded_round_values_loop.body inst tables columns round remaining half flips flip_sample point compose values sample =
        ok (.cont (point2, compose1, vals1, U32.wrapping_add sample 1#u32)) := by
      unfold host_sumcheck.folded_round_values_loop.body
      simp only [hlt, ↓reduceIte, hcm, hqm, lift, bind_ok]
      rw [show Array.update point (UScalar.cast .Usize round) qm = ok point1 from hpt1_eq]
      simp only [hlp, hla, hfss, lift, bind_ok]
      have hcf : (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok val : core.result.Result _ r1_wire.Error)
          match cf with
          | core.ops.control_flow.ControlFlow.Continue v =>
            let a ← Array.update values sidx v
            ok (ControlFlow.cont (point2, compose1, a, U32.wrapping_add sample 1#u32))
          | core.ops.control_flow.ControlFlow.Break res =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Array aspis_core.field.QM31 28#usize) (core.convert.FromSame r1_wire.Error) res
            ok (ControlFlow.done (r1, point2, compose1))) =
          ok (ControlFlow.cont (point2, compose1, vals1, U32.wrapping_add sample 1#u32)) := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hv1_eq]
      exact hcf
    have hpref2' : ∀ c < round.val, absQM31 point2.val[c]! = cs c := by
      intro c hc; rw [hpref2 c (by omega)]; exact hpref1 c hc
    have cvals1 : ∀ j < (U32.wrapping_add sample 1#u32).val, CanonQM31 vals1.val[j]! := by
      intro j hj; rw [hv1_val]
      by_cases heq : j = sample.val
      · subst heq; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact cval
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact cvals j (by omega)
    have hvals1 : ∀ j < (U32.wrapping_add sample 1#u32).val, absQM31 vals1.val[j]! =
        ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
          evalCompose
            (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (samplePoint 10 cs round.val (j : QM31Exact) a) k))
            (fun c => samplePoint 10 cs round.val (j : QM31Exact) a c.val) := by
      intro j hj; rw [hv1_val]
      by_cases heq : j = sample.val
      · subst heq; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact aval
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hvals j (by omega)
    obtain ⟨valsOut, pointOut, composeOut, hrec, cpOut, hpOut, cvOut, avOut⟩ :=
      ih point2 compose1 vals1 (U32.wrapping_add sample 1#u32) (by omega) cpoint2 hpref2' cvals1 hvals1
    refine ⟨valsOut, pointOut, composeOut, ?_, cpOut, ?_, cvOut, avOut⟩
    · unfold host_sumcheck.folded_round_values_loop
      exact loop_cont_step _ _ _ _ hbody hrec
    · intro c hc
      rw [hpOut c hc, hpref2 c (by omega), hpt1_val, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]

theorem folded_round_values_spec
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (cs : Nat → QM31Exact)
    (point : Array aspis_core.field.QM31 10#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (round : U32) (hr : round.val < 10)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (htab : FoldedInv columns cs round.val tables)
    (compose : F) :
    ∃ valsOut pointOut composeOut,
      host_sumcheck.folded_round_values inst tables columns point round compose =
        ok (.Ok valsOut, pointOut, composeOut) ∧
      (∀ c < 10, CanonQM31 pointOut.val[c]!) ∧
      (∀ c < round.val, pointOut.val[c]! = point.val[c]!) ∧
      (∀ j < 28, CanonQM31 valsOut.val[j]!) ∧
      ∀ j : Nat, j < 28 → absQM31 valsOut.val[j]! =
        ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
          evalCompose
            (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (samplePoint 10 cs round.val (j : QM31Exact) a) k))
            (fun c => samplePoint 10 cs round.val (j : QM31Exact) a c.val) := by
  unfold host_sumcheck.folded_round_values
  simp only [lift, bind_ok]
  set remaining := U32.wrapping_sub 9#u32 round
  have h9u32 : (9#u32).val = 9 := rfl
  have hrem_val : remaining.val = 9 - round.val := u32_wrapping_sub_val 9#u32 round (by omega)
  set half := Usize.wrapping_shl 1#usize remaining
  have h1u : (1#usize).val = 1 := rfl
  have hpow_le : 2 ^ remaining.val ≤ 512 := by
    have h1 : 2 ^ remaining.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhalf_val : half.val = 2 ^ (9 - round.val) := by
    have h := usize_wrapping_shl_val 1#usize remaining (by omega) (by rw [h1u]; omega)
    rw [h1u, Nat.one_mul, hrem_val] at h; exact h
  set flips : Usize := if round < 6#u32 then (0#usize ||| 8#usize) else 0#usize
  set flips1 : Usize := if round < 7#u32 then (flips ||| 4#usize) else flips
  have hflips_step : (if round < 6#u32 then ok (0#usize ||| 8#usize) else ok 0#usize) = ok flips := by
    dsimp only [flips]; split_ifs <;> rfl
  have hflips1_step : (if round < 7#u32 then ok (flips ||| 4#usize) else ok flips) = ok flips1 := by
    dsimp only [flips1]; split_ifs <;> rfl
  set flip_sample : Bool := if round = 6#u32 then true else if round = 7#u32 then true else false
  have hfs_step : (if round = 6#u32 then ok true else if round = 7#u32 then ok true else ok false) = ok flip_sample := by
    dsimp only [flip_sample]; split_ifs <;> rfl
  have hflips_eq : flips1.val = absorbedFlips round.val := by
    unfold absorbedFlips
    dsimp only [flips1, flips]
    by_cases h6 : round < 6#u32
    · have h6n : round.val < 6 := h6
      have h7 : round < 7#u32 := by change round.val < 7; omega
      have h7n : round.val < 7 := by omega
      simp only [h6, h7, h6n, h7n, ↓reduceIte]
      change ((0#usize : Usize).bv ||| (8#usize : Usize).bv ||| (4#usize : Usize).bv).toNat = 12
      rw [BitVec.toNat_or, BitVec.toNat_or]
      have h0v : (0#usize : Usize).val = 0 := rfl
      have h8v : (8#usize : Usize).val = 8 := rfl
      have h4v : (4#usize : Usize).val = 4 := rfl
      change ((0#usize : Usize).val ||| (8#usize : Usize).val ||| (4#usize : Usize).val) = 12
      rw [h0v, h8v, h4v]; decide
    · have h6n : ¬ (round.val < 6) := h6
      by_cases h7 : round < 7#u32
      · have h7n : round.val < 7 := h7
        simp only [h6, h7, h6n, h7n, ↓reduceIte]
        change ((0#usize : Usize).bv ||| (4#usize : Usize).bv).toNat = 4
        rw [BitVec.toNat_or]
        have h0v : (0#usize : Usize).val = 0 := rfl
        have h4v : (4#usize : Usize).val = 4 := rfl
        change ((0#usize : Usize).val ||| (4#usize : Usize).val) = 4
        rw [h0v, h4v]; decide
      · have h7n : ¬ (round.val < 7) := h7
        simp only [h6, h7, h6n, h7n, ↓reduceIte]
        rfl
  have hfs_eq : flip_sample = decide (round.val = 6 ∨ round.val = 7) := by
    dsimp only [flip_sample]
    by_cases h6 : round = 6#u32
    · have h6n : round.val = 6 := by rw [h6]; rfl
      simp [h6, h6n]
    · have h6n : round.val ≠ 6 := fun h => h6 (UScalar.eq_of_val_eq h)
      by_cases h7 : round = 7#u32
      · have h7n : round.val = 7 := by rw [h7]; rfl
        simp [h6, h7, h6n, h7n]
      · have h7n : round.val ≠ 7 := fun h => h7 (UScalar.eq_of_val_eq h)
        simp [h6, h7, h6n, h7n]
  simp only [hflips_step, hflips1_step, hfs_step, bind_ok]
  exact folded_round_values_loop_spec inst evalCompose hcompose tables columns hcols ccols cs
    round remaining half flips1 flip_sample hr (by omega) hhalf_val hflips_eq hfs_eq htab
    28 point compose (Array.repeat 28#usize aspis_core.field.QM31.ZERO) 0#u32 (by simp)
    cpoint hpref (fun j hj => by have : (0#u32).val = 0 := rfl; omega)
    (fun j hj => by have : (0#u32).val = 0 := rfl; omega)

#print axioms folded_round_values_spec

end Pin3Fold
