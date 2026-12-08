import PlatformWord
import R2LS8BatchFold

/-!
# Stage 8 `prover.round` Exact Value Specification (`R2LS8Round`)

Proves `prover_round_spec`: for any `m ≤ 256` and canonical `WideExact` slices `q, w`
of length `4 * m`, `prover.round q w = ok c` where every `c[idx]` is canonical and
`absWide c[idx] = PTOP.ProtocolRecords.round (absWide ∘ w) (absWide ∘ q) idx`.
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Causal
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.X8 PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem perm_entry_eq_model (_platform : I1.PlatformWord64) (t : Fin 4) (tu : Usize)
    (ht : tu.val = t.val) :
    ∃ p : Usize, Array.index_usize weights.PERM tu = ok p ∧
      p.val = PTOP.ProtocolRecords.perm t := by
  have h4v : (4#usize).val = 4 := rfl
  have hlen : tu.val < weights.PERM.val.length := by rw [weights.PERM.property, h4v]; omega
  refine ⟨weights.PERM.val[tu.val]'hlen, ?_, ?_⟩
  · simp [Array.index_usize, List.getElem?_eq_getElem hlen]
  · have h0 : (0#usize).val = 0 := rfl
    have h1 : (1#usize).val = 1 := rfl
    have h2 : (2#usize).val = 2 := rfl
    have h3 : (3#usize).val = 3 := rfl
    have htv : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by omega
    rcases htv with h | h | h | h <;>
      simp [ht, h, weights.PERM, PTOP.ProtocolRecords.perm, h0, h1, h2, h3]

private theorem round_inner2_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (hqlen : q.val.length = 4 * m) (hwlen : w.val.length = 4 * m)
    (qVals wVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (hw_c : ∀ j : Fin (4 * m), CanonWide w.val[j.val]!)
    (hw_e : ∀ j : Fin (4 * m), absWide w.val[j.val]! = wVals j)
    (d : Fin m) (du : Usize) (hd : du.val = d.val)
    (s : Fin 4) (su : Usize) (hs : su.val = s.val)
    (base : Fin 7 → FieldInstance54.WideE) :
    ∀ (k : Nat) (tu : Usize) (c : Array aspis_core.field.wide_exact.WideExact 7#usize),
      tu.val + k = 4 →
      (∀ idx : Fin 7, CanonWide c.val[idx.val]!) →
      (∀ idx : Fin 7, absWide c.val[idx.val]! =
        base idx + (∑ t : Fin 4,
          if t.val < tu.val ∧ s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0)) →
      ∃ out, prover.round_loop0_loop0_loop0 { start := tu, «end» := 4#usize } q w c du su = ok out ∧
        (∀ idx : Fin 7, CanonWide out.val[idx.val]!) ∧
        (∀ idx : Fin 7, absWide out.val[idx.val]! =
          base idx + (∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0)) := by
  intro k
  induction k with
  | zero =>
    intro tu c htk hc_c hc_e
    have h4v : (4#usize).val = 4 := rfl
    unfold prover.round_loop0_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 tu 4#usize (by rw [h4v]; omega)
    have hbody : prover.round_loop0_loop0_loop0.body q w du su { start := tu, «end» := 4#usize } c =
        ok (.done c) := by
      unfold prover.round_loop0_loop0_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody, bind_ok]
    refine ⟨c, rfl, hc_c, fun idx => ?_⟩
    rw [hc_e idx]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have hlt : t.val < tu.val := by omega
    simp [hlt]
  | succ k ih =>
    intro tu c htk hc_c hc_e
    have h4v : (4#usize).val = 4 := rfl
    have h7v : (7#usize).val = 7 := rfl
    have ht_lt : tu.val < 4 := by omega
    let tFin : Fin 4 := ⟨tu.val, ht_lt⟩
    have hnext := range_next_usize_stage8 platform tu 4#usize (by rw [h4v]; omega)
    obtain ⟨p, hp, hpeq⟩ := perm_entry_eq_model platform tFin tu rfl
    have hp4 : p.val < 4 := by
      rw [hpeq]; unfold PTOP.ProtocolRecords.perm; split <;> omega
    have hi1v : (Usize.wrapping_add su p).val = s.val + p.val := by
      rw [PlatformWord.usize_wrapping_add_val su p (by omega), hs]
    let targetIdx : Fin 7 := ⟨s.val + p.val, by omega⟩
    have hi2v : (Usize.wrapping_mul 4#usize du).val = 4 * d.val := by
      rw [PlatformWord.usize_wrapping_mul_val 4#usize du (by rw [h4v, hd]; omega), h4v, hd]
    have hi3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) su).val = 4 * d.val + s.val := by
      rw [PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize du) su (by rw [hi2v, hs]; omega), hi2v, hs]
    have hi5v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) tu).val = 4 * d.val + tu.val := by
      rw [PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize du) tu (by rw [hi2v]; omega), hi2v]
    have hwe : Array.index_usize c (Usize.wrapping_add su p) = ok c.val[targetIdx.val]! := by
      have hl : (Usize.wrapping_add su p).val < c.val.length := by rw [c.property, h7v, hi1v]; omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec c (Usize.wrapping_add su p) (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos c.val (Usize.wrapping_add su p).val hl, hi1v]
    let ws := PTOP.ProtocolRecords.wire d s
    let wt := PTOP.ProtocolRecords.wire d tFin
    have hwe1 : Slice.index_usize q (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) su) = ok q.val[ws.val]! := by
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) su).val < q.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec q (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) su) hl)
      rw [hx, hval, ← getElem!_pos q.val _ hl, hi3v]; rfl
    have hwe2 : Slice.index_usize w (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) tu) = ok w.val[wt.val]! := by
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) tu).val < w.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec w (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) tu) hl)
      rw [hx, hval, ← getElem!_pos w.val _ hl, hi5v]; rfl
    obtain ⟨we3, hwe3, cwe3, ewe3⟩ := wide_mul_spec q.val[ws.val]! w.val[wt.val]! (hq_c ws) (hw_c wt)
    obtain ⟨we4, hwe4, cwe4, ewe4⟩ := wide_add_spec c.val[targetIdx.val]! we3 (hc_c targetIdx) cwe3
    have ha_upd : Array.update c (Usize.wrapping_add su p) we4 = ok (c.set (Usize.wrapping_add su p) we4) := by
      have hl : (Usize.wrapping_add su p).val < c.val.length := by rw [c.property, h7v, hi1v]; omega
      obtain ⟨a, ha, ha_eq⟩ := I2.spec_to_ok29
        (Array.update_spec c (Usize.wrapping_add su p) we4 (by simpa [Array.length] using hl))
      rw [ha, ha_eq]
    let c1 := c.set (Usize.wrapping_add su p) we4
    have ht1v : (Usize.wrapping_add tu 1#usize).val = tu.val + 1 :=
      usize_wrapping_add_one_x8 platform tu (by omega)
    have hbody : prover.round_loop0_loop0_loop0.body q w du su { start := tu, «end» := 4#usize } c =
        ok (.cont ({ start := Usize.wrapping_add tu 1#usize, «end» := 4#usize }, c1)) := by
      unfold prover.round_loop0_loop0_loop0.body
      simp only [hnext, lift, bind_ok]
      show (do
        let i ← Array.index_usize weights.PERM tu
        let we ← Array.index_usize c (Usize.wrapping_add su i)
        let we1 ← Slice.index_usize q (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) su)
        let we2 ← Slice.index_usize w (Usize.wrapping_add (Usize.wrapping_mul 4#usize du) tu)
        let we3' ← aspis_core.field.wide_exact.WideExact.mul we1 we2
        let we4' ← aspis_core.field.wide_exact.WideExact.add we we3'
        let a ← Array.update c (Usize.wrapping_add su i) we4'
        ok (ControlFlow.cont (({ start := Usize.wrapping_add tu 1#usize, «end» := 4#usize } : core.ops.range.Range Usize), a))) = _
      simp only [hp, hwe, hwe1, hwe2, hwe3, hwe4, ha_upd, bind_tc_eq, bind_ok]
      rfl
    unfold prover.round_loop0_loop0_loop0
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    have hc1_val : c1.val = c.val.set targetIdx.val we4 := by
      simpa [c1, targetIdx, hi1v] using Array.set_val_eq c (Usize.wrapping_add su p) we4
    have hclen : c.val.length = 7 := by rw [c.property, h7v]
    have hc1len : (c.val.set targetIdx.val we4).length = 7 := by rw [List.length_set, hclen]
    apply ih (Usize.wrapping_add tu 1#usize) c1 (by omega)
    · intro idx
      by_cases hidx : idx.val = targetIdx.val
      · have hget : c1.val[idx.val]! = we4 := by
          rw [hc1_val, hidx, getElem!_pos _ _ (by omega), List.getElem_set_self (by omega)]
        rw [hget]; exact cwe4
      · have hne : targetIdx.val ≠ idx.val := fun h => hidx h.symm
        have hget : c1.val[idx.val]! = c.val[idx.val]! := by
          rw [hc1_val, getElem!_pos _ _ (by omega), List.getElem_set_ne hne (by omega),
              ← getElem!_pos c.val idx.val (by omega)]
        rw [hget]; exact hc_c idx
    · intro idx
      rw [ht1v]
      have hsplit : ∀ t : Fin 4,
          (if t.val < tu.val + 1 ∧ s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0) =
          (if t.val < tu.val ∧ s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0) +
          (if t = tFin ∧ targetIdx = idx then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0) := by
        intro t
        by_cases h1 : t.val < tu.val
        · have hne : t ≠ tFin := fun h => by have hv := congrArg Fin.val h; dsimp [tFin] at hv; omega
          have h2 : t.val < tu.val + 1 := by omega
          simp [h1, h2, hne]
        · by_cases h2 : t = tFin
          · subst h2
            have hti : (s.val + PTOP.ProtocolRecords.perm tFin = idx.val) ↔ (targetIdx = idx) := by
              constructor
              · intro h; apply Fin.ext; dsimp [targetIdx]; rw [hpeq]; exact h
              · intro h; rw [← h]; dsimp [targetIdx]; rw [hpeq]
            by_cases h3 : targetIdx = idx
            · simp [tFin, h3, hti.mpr h3]
            · simp [tFin, h3, show s.val + PTOP.ProtocolRecords.perm tFin ≠ idx.val from fun hh => h3 (hti.mp hh)]
          · have h3 : ¬ (t.val < tu.val + 1) := by
              intro hlt'; exact h2 (Fin.ext (show t.val = tu.val by omega))
            simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_add_distrib]
      by_cases hidx : idx = targetIdx
      · subst hidx
        have hget : c1.val[targetIdx.val]! = we4 := by
          rw [hc1_val, getElem!_pos _ _ (by omega), List.getElem_set_self (by omega)]
        rw [hget, ewe4, hc_e targetIdx, ewe3, hq_e ws, hw_e wt]
        simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ws, wt, add_assoc]
      · have hne : targetIdx.val ≠ idx.val := fun h => hidx (Fin.ext h.symm)
        have hne' : targetIdx ≠ idx := fun h => hidx h.symm
        have hget : c1.val[idx.val]! = c.val[idx.val]! := by
          rw [hc1_val, getElem!_pos _ _ (by omega), List.getElem_set_ne hne (by omega),
              ← getElem!_pos c.val idx.val (by omega)]
        rw [hget, hc_e idx]
        simp [hne']

private theorem round_inner1_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (hqlen : q.val.length = 4 * m) (hwlen : w.val.length = 4 * m)
    (qVals wVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (hw_c : ∀ j : Fin (4 * m), CanonWide w.val[j.val]!)
    (hw_e : ∀ j : Fin (4 * m), absWide w.val[j.val]! = wVals j)
    (d : Fin m) (du : Usize) (hd : du.val = d.val)
    (base : Fin 7 → FieldInstance54.WideE) :
    ∀ (k : Nat) (su : Usize) (c : Array aspis_core.field.wide_exact.WideExact 7#usize),
      su.val + k = 4 →
      (∀ idx : Fin 7, CanonWide c.val[idx.val]!) →
      (∀ idx : Fin 7, absWide c.val[idx.val]! =
        base idx + (∑ s : Fin 4, if s.val < su.val then
          ∑ t : Fin 4, if s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0)) →
      ∃ out, prover.round_loop0_loop0 { start := su, «end» := 4#usize } q w c du = ok out ∧
        (∀ idx : Fin 7, CanonWide out.val[idx.val]!) ∧
        (∀ idx : Fin 7, absWide out.val[idx.val]! =
          base idx + (∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0)) := by
  intro k
  induction k with
  | zero =>
    intro su c hsk hc_c hc_e
    have h4v : (4#usize).val = 4 := rfl
    unfold prover.round_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 su 4#usize (by rw [h4v]; omega)
    have hbody : prover.round_loop0_loop0.body q w du { start := su, «end» := 4#usize } c =
        ok (.done c) := by
      unfold prover.round_loop0_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody, bind_ok]
    refine ⟨c, rfl, hc_c, fun idx => ?_⟩
    rw [hc_e idx]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    have hlt : s.val < su.val := by omega
    simp [hlt]
  | succ k ih =>
    intro su c hsk hc_c hc_e
    have h4v : (4#usize).val = 4 := rfl
    have h0v : (0#usize).val = 0 := rfl
    have hs_lt : su.val < 4 := by omega
    let sFin : Fin 4 := ⟨su.val, hs_lt⟩
    have hnext := range_next_usize_stage8 platform su 4#usize (by rw [h4v]; omega)
    let base' : Fin 7 → FieldInstance54.WideE := fun idx =>
      base idx + ∑ s : Fin 4, if s.val < su.val then
        ∑ t : Fin 4, if s.val + PTOP.ProtocolRecords.perm t = idx.val then
          qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0
    obtain ⟨c1, hc1, cc1, ec1⟩ :=
      round_inner2_spec platform hm q w hqlen hwlen qVals wVals hq_c hq_e hw_c hw_e
        d du hd sFin su rfl base' 4 0#usize c (by omega) hc_c
        (fun idx => by rw [hc_e idx, h0v]; simp [base'])
    have hs1v : (Usize.wrapping_add su 1#usize).val = su.val + 1 :=
      usize_wrapping_add_one_x8 platform su (by omega)
    have hbody : prover.round_loop0_loop0.body q w du { start := su, «end» := 4#usize } c =
        ok (.cont ({ start := Usize.wrapping_add su 1#usize, «end» := 4#usize }, c1)) := by
      unfold prover.round_loop0_loop0.body
      simp only [hnext, bind_ok]
      show (do let c1' ← prover.round_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize } q w c du su
               ok (ControlFlow.cont (({ start := Usize.wrapping_add su 1#usize, «end» := 4#usize } : core.ops.range.Range Usize), c1'))) = _
      simp only [hc1, bind_tc_eq, bind_ok]
    unfold prover.round_loop0_loop0
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih (Usize.wrapping_add su 1#usize) c1 (by omega) cc1
    intro idx
    rw [ec1 idx, hs1v]
    dsimp [base']
    have hsplit : ∀ s : Fin 4,
        (if s.val < su.val + 1 then
          ∑ t : Fin 4, if s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0) =
        (if s.val < su.val then
          ∑ t : Fin 4, if s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0) +
        (if s = sFin then
          ∑ t : Fin 4, if s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0) := by
      intro s
      by_cases h1 : s.val < su.val
      · have hne : s ≠ sFin := fun h => by have hv := congrArg Fin.val h; dsimp [sFin] at hv; omega
        have h2 : s.val < su.val + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : s = sFin
        · subst h2; simp [sFin]
        · have h3 : ¬ (s.val < su.val + 1) := by
            intro hlt'; exact h2 (Fin.ext (show s.val = su.val by omega))
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun s _ => hsplit s), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_assoc]

private theorem round_loop0_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (hqlen : q.val.length = 4 * m) (hwlen : w.val.length = 4 * m)
    (qVals wVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (hw_c : ∀ j : Fin (4 * m), CanonWide w.val[j.val]!)
    (hw_e : ∀ j : Fin (4 * m), absWide w.val[j.val]! = wVals j)
    (eu : Usize) (he : eu.val = m) :
    ∀ (k : Nat) (du : Usize) (c : Array aspis_core.field.wide_exact.WideExact 7#usize),
      du.val + k = m →
      (∀ idx : Fin 7, CanonWide c.val[idx.val]!) →
      (∀ idx : Fin 7, absWide c.val[idx.val]! =
        (∑ d : Fin m, if d.val < du.val then
          ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0)) →
      ∃ out, prover.round_loop0 { start := du, «end» := eu } q w c = ok out ∧
        (∀ idx : Fin 7, CanonWide out.val[idx.val]!) ∧
        (∀ idx : Fin 7, absWide out.val[idx.val]! =
          ∑ d : Fin m, ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0) := by
  intro k
  induction k with
  | zero =>
    intro du c hdk hc_c hc_e
    unfold prover.round_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 du eu (by omega)
    have hbody : prover.round_loop0.body q w { start := du, «end» := eu } c = ok (.done c) := by
      unfold prover.round_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody, bind_ok]
    refine ⟨c, rfl, hc_c, fun idx => ?_⟩
    rw [hc_e idx]
    apply Finset.sum_congr rfl
    intro d _
    have hlt : d.val < du.val := by omega
    simp [hlt]
  | succ k ih =>
    intro du c hdk hc_c hc_e
    have h0v : (0#usize).val = 0 := rfl
    have hd_lt : du.val < m := by omega
    let dFin : Fin m := ⟨du.val, hd_lt⟩
    have hnext := range_next_usize_stage8 platform du eu (by omega)
    let base' : Fin 7 → FieldInstance54.WideE := fun idx =>
      ∑ d : Fin m, if d.val < du.val then
        ∑ s : Fin 4, ∑ t : Fin 4,
          if s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0
    obtain ⟨c1, hc1, cc1, ec1⟩ :=
      round_inner1_spec platform hm q w hqlen hwlen qVals wVals hq_c hq_e hw_c hw_e
        dFin du rfl base' 4 0#usize c (by omega) hc_c
        (fun idx => by rw [hc_e idx, h0v]; simp [base'])
    have hd1v : (Usize.wrapping_add du 1#usize).val = du.val + 1 :=
      usize_wrapping_add_one_x8 platform du (by omega)
    have hbody : prover.round_loop0.body q w { start := du, «end» := eu } c =
        ok (.cont ({ start := Usize.wrapping_add du 1#usize, «end» := eu }, c1)) := by
      unfold prover.round_loop0.body
      simp only [hnext, bind_ok]
      show (do let c1' ← prover.round_loop0_loop0 { start := 0#usize, «end» := 4#usize } q w c du
               ok (ControlFlow.cont (({ start := Usize.wrapping_add du 1#usize, «end» := eu } : core.ops.range.Range Usize), c1'))) = _
      simp only [hc1, bind_tc_eq, bind_ok]
    unfold prover.round_loop0
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    apply ih (Usize.wrapping_add du 1#usize) c1 (by omega) cc1
    intro idx
    rw [ec1 idx, hd1v]
    dsimp [base']
    have hsplit : ∀ d : Fin m,
        (if d.val < du.val + 1 then
          ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0) =
        (if d.val < du.val then
          ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0) +
        (if d = dFin then
          ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + PTOP.ProtocolRecords.perm t = idx.val then
              qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0 else 0) := by
      intro d
      by_cases h1 : d.val < du.val
      · have hne : d ≠ dFin := fun h => by have hv := congrArg Fin.val h; dsimp [dFin] at hv; omega
        have h2 : d.val < du.val + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : d = dFin
        · subst h2; simp [dFin]
        · have h3 : ¬ (d.val < du.val + 1) := by
            intro hlt'; exact h2 (Fin.ext (show d.val = du.val by omega))
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun d _ => hsplit d), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem round_loop1_spec (platform : I1.PlatformWord64)
    (rawVals : Fin 7 → FieldInstance54.WideE) :
    ∀ (k : Nat) (c : Array aspis_core.field.wide_exact.WideExact 7#usize) (i : Usize),
      i.val + k = 7 →
      (∀ idx : Fin 7, CanonWide c.val[idx.val]!) →
      (∀ idx : Fin 7, absWide c.val[idx.val]! =
        if idx.val < i.val then (4 : FieldInstance54.WideE)⁻¹ * rawVals idx else rawVals idx) →
      ∃ out, prover.round_loop1 c i = ok out ∧
        (∀ idx : Fin 7, CanonWide out.val[idx.val]!) ∧
        (∀ idx : Fin 7, absWide out.val[idx.val]! = (4 : FieldInstance54.WideE)⁻¹ * rawVals idx) := by
  intro k
  induction k with
  | zero =>
    intro c i hik hc_c hc_e
    have h7v : (7#usize).val = 7 := rfl
    unfold prover.round_loop1
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < 7#usize) := by intro h; change i.val < (7#usize).val at h; omega
    have hbody : prover.round_loop1.body c i = ok (.done c) := by
      unfold prover.round_loop1.body; simp only [hnot, ↓reduceIte]
    rw [hbody, bind_ok]
    refine ⟨c, rfl, hc_c, fun idx => ?_⟩
    rw [hc_e idx]
    have hlt : idx.val < i.val := by omega
    simp [hlt]
  | succ k ih =>
    intro c i hik hc_c hc_e
    have h7v : (7#usize).val = 7 := rfl
    have hi_lt : i.val < 7 := by omega
    have hlt : i < 7#usize := by change i.val < (7#usize).val; omega
    let iFin : Fin 7 := ⟨i.val, hi_lt⟩
    have hwe : Array.index_usize c i = ok c.val[i.val]! := by
      have hl : i.val < c.val.length := by rw [c.property, h7v]; exact hi_lt
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec c i (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos c.val i.val hl]
    obtain ⟨we1, hwe1, cwe1, ewe1⟩ := wide_mul_quarter_spec c.val[i.val]! (hc_c iFin)
    have ha_upd : Array.update c i we1 = ok (c.set i we1) := by
      have hl : i.val < c.val.length := by rw [c.property, h7v]; exact hi_lt
      obtain ⟨a, ha, ha_eq⟩ := I2.spec_to_ok29
        (Array.update_spec c i we1 (by simpa [Array.length] using hl))
      rw [ha, ha_eq]
    let c1 := c.set i we1
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : prover.round_loop1.body c i = ok (.cont (c1, Usize.wrapping_add i 1#usize)) := by
      unfold prover.round_loop1.body
      simp only [hlt, ↓reduceIte, hwe, hwe1, ha_upd, lift, bind_ok]
      rfl
    unfold prover.round_loop1
    rw [loop.eq_def]; dsimp only
    rw [hbody, bind_ok]
    have hc1_val : c1.val = c.val.set i.val we1 := Array.set_val_eq c i we1
    have hclen : c.val.length = 7 := by rw [c.property, h7v]
    have hc1len : (c.val.set i.val we1).length = 7 := by rw [List.length_set, hclen]
    apply ih c1 (Usize.wrapping_add i 1#usize) (by omega)
    · intro idx
      by_cases hidx : idx.val = i.val
      · have hget : c1.val[idx.val]! = we1 := by
          rw [hc1_val, hidx, getElem!_pos _ _ (by omega), List.getElem_set_self (by omega)]
        rw [hget]; exact cwe1
      · have hne : i.val ≠ idx.val := fun h => hidx h.symm
        have hget : c1.val[idx.val]! = c.val[idx.val]! := by
          rw [hc1_val, getElem!_pos _ _ (by omega), List.getElem_set_ne hne (by omega),
              ← getElem!_pos c.val idx.val (by omega)]
        rw [hget]; exact hc_c idx
    · intro idx
      rw [hi1v]
      by_cases hidx : idx.val = i.val
      · have hifin : idx = iFin := Fin.ext hidx
        subst hifin
        have hget : c1.val[i.val]! = we1 := by
          rw [hc1_val, getElem!_pos _ _ (by omega), List.getElem_set_self (by omega)]
        have hni : ¬ (iFin.val < i.val) := by show ¬ (i.val < i.val); omega
        have hlti : iFin.val < i.val + 1 := by show i.val < i.val + 1; omega
        rw [hget, ewe1, hc_e iFin, if_neg hni, if_pos hlti]
      · have hne : i.val ≠ idx.val := fun h => hidx h.symm
        have hget : c1.val[idx.val]! = c.val[idx.val]! := by
          rw [hc1_val, getElem!_pos _ _ (by omega), List.getElem_set_ne hne (by omega),
              ← getElem!_pos c.val idx.val (by omega)]
        rw [hget, hc_e idx]
        by_cases hlt' : idx.val < i.val
        · rw [if_pos hlt', if_pos (by omega)]
        · rw [if_neg hlt', if_neg (by omega)]

private theorem array_repeat_get_eq {α : Type} [Inhabited α] (n : Usize) (a : α)
    (i : Nat) (hi : i < n.val) :
    (Array.repeat n a).val[i]! = a := by
  have hval : (Array.repeat n a).val = List.replicate n.val a := by simp [Array.repeat]
  rw [hval, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]

theorem prover_round_spec (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (hqlen : q.val.length = 4 * m) (hwlen : w.val.length = 4 * m)
    (qVals wVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (hw_c : ∀ j : Fin (4 * m), CanonWide w.val[j.val]!)
    (hw_e : ∀ j : Fin (4 * m), absWide w.val[j.val]! = wVals j) :
    ∃ c, prover.round q w = ok c ∧
      (∀ idx : Fin 7, CanonWide c.val[idx.val]!) ∧
      (∀ idx : Fin 7, absWide c.val[idx.val]! =
        (4 : FieldInstance54.WideE)⁻¹ * ∑ d : Fin m, ∑ s : Fin 4, ∑ t : Fin 4,
          if s.val + PTOP.ProtocolRecords.perm t = idx.val then
            qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0) := by
  have h4v : (4#usize).val = 4 := rfl
  have h7v : (7#usize).val = 7 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hlen_eq : Slice.len q = Slice.len w := by
    apply UScalar.eq_of_val_eq; show q.val.length = w.val.length; omega
  obtain ⟨eu, he_div, hev⟩ := UScalar.div_spec (x := Slice.len q) (y := 4#usize) (by omega)
  have he : eu.val = m := by
    have : eu.val = q.val.length / 4 := by simpa [Slice.len, h4v] using hev
    omega
  have hrep_get : ∀ idx : Fin 7,
      (Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO).val[idx.val]! =
        aspis_core.field.wide_exact.WideExact.ZERO :=
    fun idx => array_repeat_get_eq 7#usize aspis_core.field.wide_exact.WideExact.ZERO idx.val
      (by rw [h7v]; exact idx.isLt)
  obtain ⟨c1, hc1, cc1, ec1⟩ :=
    round_loop0_spec platform hm q w hqlen hwlen qVals wVals hq_c hq_e hw_c hw_e eu he m 0#usize
      (Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO) (by omega)
      (fun idx => by rw [hrep_get idx]; exact canonWide_zero)
      (fun idx => by rw [hrep_get idx, absWide_zero, h0v]; simp)
  obtain ⟨c2, hc2, cc2, ec2⟩ :=
    round_loop1_spec platform
      (fun idx => ∑ d : Fin m, ∑ s : Fin 4, ∑ t : Fin 4,
        if s.val + PTOP.ProtocolRecords.perm t = idx.val then
          qVals (PTOP.ProtocolRecords.wire d s) * wVals (PTOP.ProtocolRecords.wire d t) else 0)
      7 c1 0#usize (by omega) cc1 (fun idx => by rw [ec1 idx, h0v, if_neg (by omega)])
  have hm_ok : massert (Slice.len q = Slice.len w) = ok () := by simp [massert, hlen_eq]
  unfold prover.round
  simp only [hm_ok, he_div, hc1, hc2, bind_ok]
  exact ⟨c2, rfl, cc2, ec2⟩

theorem prover_round_eq_protocol_round (platform : I1.PlatformWord64)
    {m : Nat} (hm : m ≤ 256)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (hqlen : q.val.length = 4 * m) (hwlen : w.val.length = 4 * m)
    (qVals wVals : Fin (4 * m) → FieldInstance54.WideE)
    (hq_c : ∀ j : Fin (4 * m), CanonWide q.val[j.val]!)
    (hq_e : ∀ j : Fin (4 * m), absWide q.val[j.val]! = qVals j)
    (hw_c : ∀ j : Fin (4 * m), CanonWide w.val[j.val]!)
    (hw_e : ∀ j : Fin (4 * m), absWide w.val[j.val]! = wVals j) :
    ∃ c, prover.round q w = ok c ∧
      (∀ idx : Fin 7, CanonWide c.val[idx.val]!) ∧
      (∀ idx : Fin 7, absWide c.val[idx.val]! = PTOP.ProtocolRecords.round wVals qVals idx) := by
  obtain ⟨c, hc, cc, ec⟩ := prover_round_spec platform hm q w hqlen hwlen qVals wVals hq_c hq_e hw_c hw_e
  refine ⟨c, hc, cc, fun idx => ?_⟩
  rw [ec idx]
  unfold PTOP.ProtocolRecords.round
  congr 1

#print axioms prover_round_eq_protocol_round

#print axioms prover_round_spec

end PTOP.R2L.S8
end
