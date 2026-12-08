import R2LS7SumcheckRounds
import PlatformWord

/-!
# Stage 7 Step 3a: Pure Circle-Row Totality, Canonicality & `s57Arith4` Payloads (`R2LS7CircleHelpers`)

Proves the pure execution, `CanonQM31` invariants, wire encoding/framing (`r1_wire.encode_value_slice`,
`r1_wire.record`, `r1_wire.parse_record`), and `s57Arith4` record-payload agreement for rows 25 and 26
of `buildHelperTail` on THIS run's concrete `pointF` and `scp25`:
- `canon_of_qm31EqQ4` / `scp_eq_iff_circle4_s7`: canonicality and `SecureCirclePoint.eq` ↔ `c1 = c2`;
- `eval_message_qm31_total_canon`: totality + `CanonQM31` preservation for `eval_message` on `QM31`;
- `column_extras_total_canon`, `before_z0_values_total_canon`, `endpoint_values_total_canon`:
  totality + canonical `WideExact` output entries (`{ c0 := q, c1 := QM31.ZERO }`);
- `encode_and_record_total_25` / `encode_and_record_total_26`: totality, `parse_record` roundtrip,
  exact lengths (`3712`/`3717` and `928`/`933`), and `framed4 4` / `framed4 5` wire bytes;
- `s57Arith4_claims_payload_eq` / `s57Arith4_endpoint_payload_eq`: exact equality of THIS run's
  `v25.val.map sourceByte` and `v26.val.map sourceByte` with `a4.encodeClaims` and `a4.encodeEndpoint`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S57

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-! ## 1. Canonicality from `qm31EqQ4` & `SecureCirclePoint.eq` ↔ `c1 = c2` -/

theorem canon_of_qm31EqQ4 {q : aspis_core.field.QM31} {m : Q4} (h : qm31EqQ4 q m) :
    PVQM31.CanonQM31 q :=
  ⟨⟨by rw [PVQM31.CanonM31, h.1]; exact (m 0).isLt,
    by rw [PVQM31.CanonM31, h.2.1]; exact (m 1).isLt⟩,
   ⟨by rw [PVQM31.CanonM31, h.2.2.1]; exact (m 2).isLt,
    by rw [PVQM31.CanonM31, h.2.2.2]; exact (m 3).isLt⟩⟩

private theorem qm31_eq_iff_q4_s7 {q1 q2 : aspis_core.field.QM31} {m1 m2 : Q4}
    (h1 : qm31EqQ4 q1 m1) (h2 : qm31EqQ4 q2 m2) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q1 q2 = ok (decide (m1 = m2)) := by
  have c1 := canon_of_qm31EqQ4 h1
  have c2 := canon_of_qm31EqQ4 h2
  rw [Pin3Fold.qm31_eq_canon_spec q1 q2 c1 c2]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro habs
    have hq : q1 = q2 := canon_qm31_eq_of_abs_eq c1 c2 habs
    subst hq
    funext i
    fin_cases i
    · exact Fin.ext (by change (m1 0).val = (m2 0).val; rw [← h1.1, ← h2.1])
    · exact Fin.ext (by change (m1 1).val = (m2 1).val; rw [← h1.2.1, ← h2.2.1])
    · exact Fin.ext (by change (m1 2).val = (m2 2).val; rw [← h1.2.2.1, ← h2.2.2.1])
    · exact Fin.ext (by change (m1 3).val = (m2 3).val; rw [← h1.2.2.2, ← h2.2.2.2])
  · intro hm
    subst hm
    have hq : q1 = q2 := by
      have e1 := q4ToQM31_of_qm31EqQ4 c1 h1
      have e2 := q4ToQM31_of_qm31EqQ4 c2 h2
      exact e1.symm.trans e2
    rw [hq]

theorem scp_eq_iff_circle4_s7 {p1 p2 : aspis_core.circle.SecureCirclePoint} {c1 c2 : Circle4}
    (h1 : scpEqCircle4 p1 c1) (h2 : scpEqCircle4 p2 c2) :
    aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq p1 p2 =
      ok (decide (c1 = c2)) := by
  unfold aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
  rw [qm31_eq_iff_q4_s7 h1.1 h2.1, bind_ok]
  by_cases hx : c1.1 = c2.1
  · simp only [hx, decide_true, ↓reduceIte]
    rw [qm31_eq_iff_q4_s7 h1.2 h2.2]
    rcases c1 with ⟨x1, y1⟩
    rcases c2 with ⟨x2, y2⟩
    dsimp only at hx
    subst hx
    by_cases hy : y1 = y2 <;> simp [hy]
  · have hne : c1 ≠ c2 := fun h => hx (congrArg Prod.fst h)
    simp [hx, hne]

/-! ## 2. Small Array/Range Helpers & `eval_message` Totality + `CanonQM31` on `QM31` -/

private theorem range_next_usize_done_s7 (s e : Usize) (hle : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  have hcmp : (decide (s.val < e.val)) = false := decide_eq_false (by omega)
  simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]

private theorem array_index_ok_s7 {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x ∧ x = a.val[i.val]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val]!, by
    simp [Array.index_usize, List.getElem?_eq_getElem hlen, getElem!_pos a.val i.val hlen], rfl⟩

private theorem array_update_ok_s7 {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (v : α) (hi : i.val < n.val) :
    ∃ a', Array.update a i v = ok a' ∧
      ∀ j < n.val, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hupd : ∃ a', Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
    simp [Array.update, List.getElem?_eq_getElem hlen]
  obtain ⟨a', ha', hval⟩ := hupd
  refine ⟨a', ha', fun j hj => ?_⟩
  rw [hval]
  have hj' : j < a.val.length := by rw [a.property]; exact hj
  by_cases hji : j = i.val
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
      List.getElem?_eq_getElem hj', hji]

private theorem qm31_codefield_one_canon :
    PVQM31.CanonQM31 aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE := by
  unfold aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE
  exact PVQM31.qm31_one_canon

private theorem qm31_codefield_zero_canon :
    PVQM31.CanonQM31 aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO := by
  unfold aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO
  exact PVQM31.qm31_zero_canon

private theorem basis_double_qm31_total_canon (x : aspis_core.field.QM31)
    (cx : PVQM31.CanonQM31 x) :
    ∃ y, aspis_core.r0.basis.double
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField x = ok y ∧
      PVQM31.CanonQM31 y := by
  unfold aspis_core.r0.basis.double
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.add
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.sub
  obtain ⟨sq, hsq, csq, _⟩ := PVQM31.qm31_mul_refines x x cx cx
  obtain ⟨t, ht, ct, _⟩ := PVQM31.qm31_add_refines sq sq csq csq
  obtain ⟨r, hr, cr, _⟩ := PVQM31.qm31_sub_refines t
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE ct qm31_codefield_one_canon
  simp only [hsq, ht, hr, bind_ok]
  exact ⟨r, rfl, cr⟩

private lemma prod_casesOn_mk_s7 {α β : Type} {motive : α × β → Sort _} (a : α) (b : β)
    (f : (x : α) → (y : β) → motive (x, y)) :
    Prod.casesOn (motive := motive) (a, b) f = f a b := rfl

private lemma dite_choose_eq {α β : Type} {P : α → Prop} {d : Decidable (∃ x, P x)}
    {f : α → β} {g : β} {w : α} (hw : P w) (huniq : ∀ x, P x → x = w) :
    @dite β (∃ x, P x) d (fun h => f (Classical.choose h)) (fun _ => g) = f w := by
  cases d with
  | isFalse hn => exact absurd ⟨w, hw⟩ hn
  | isTrue hp =>
    change f (Classical.choose hp) = f w
    rw [huniq (Classical.choose hp) (Classical.choose_spec hp)]

private lemma dite_subtype_choose_val_eq {α β : Type} {Q : β → Prop}
    {P : α → Prop} {d : Decidable (∃ x, P x)}
    {f : α → β} {pf1 : (h : ∃ x, P x) → Q (f (Classical.choose h))}
    {g : { b : β // Q b }} {w : α} (hw : P w) (huniq : ∀ x, P x → x = w) :
    (@dite { b : β // Q b } (∃ x, P x) d
      (fun h => ⟨f (Classical.choose h), pf1 h⟩) (fun _ => g)).1 = f w := by
  cases d with
  | isFalse hn => exact absurd ⟨w, hw⟩ hn
  | isTrue hp =>
    change f (Classical.choose hp) = f w
    rw [huniq (Classical.choose hp) (Classical.choose_spec hp)]

private theorem basis_values_inner_qm31_total_canon (platform : I1.PlatformWord64)
    (width : Usize) (factor : aspis_core.field.QM31) (cfac : PVQM31.CanonQM31 factor)
    (e : Usize) (he : width.val + e.val ≤ 512) :
    ∀ (k : Nat) (s : Usize) (out : Array aspis_core.field.QM31 512#usize),
      s.val + k = e.val →
      (∀ j < 512, PVQM31.CanonQM31 out.val[j]!) →
      ∃ out', aspis_core.r0.basis.values_loop0_loop0
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        { start := s, «end» := e } out width factor = ok out' ∧
        (∀ j < 512, PVQM31.CanonQM31 out'.val[j]!) := by
  intro k
  induction k with
  | zero =>
    intro s out hs cout
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_s7 s e (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := e } out = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
      simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]
    exact ⟨out, rfl, cout⟩
  | succ k ih =>
    intro s out hs cout
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_x8 platform s e (by omega)
    obtain ⟨t, ht, hteq⟩ := array_index_ok_s7 out s (by rw [h512]; omega)
    have ct : PVQM31.CanonQM31 t := by rw [hteq]; exact cout s.val (by omega)
    obtain ⟨t1, ht1, ct1, _⟩ := PVQM31.qm31_mul_refines t factor ct cfac
    have hi_val : (Usize.wrapping_add width s).val = width.val + s.val :=
      PlatformWord.usize_wrapping_add_val width s (by omega)
    obtain ⟨a, ha, haspec⟩ := array_update_ok_s7 out (Usize.wrapping_add width s) t1
      (by rw [h512, hi_val]; omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      I2.usize_succ30 platform s (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := e } out =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := e }, a)) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul
      rw [pair_bind_ok_s57 hnext]
      simp only [ht, ht1, ha, lift, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    refine ih (Usize.wrapping_add s 1#usize) a (by omega) (fun j hj => ?_)
    rw [haspec j (by rw [h512]; exact hj)]
    split_ifs
    · exact ct1
    · exact cout j hj

private theorem basis_values_outer_qm31_total_canon (platform : I1.PlatformWord64) :
    ∀ (fuel : Nat) (out : Array aspis_core.field.QM31 512#usize)
      (width : Usize) (factor : aspis_core.field.QM31),
      1 ≤ width.val → 512 - width.val ≤ fuel →
      PVQM31.CanonQM31 factor →
      (∀ j < 512, PVQM31.CanonQM31 out.val[j]!) →
      ∃ out', aspis_core.r0.basis.values_loop0
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok out' ∧
        (∀ j < 512, PVQM31.CanonQM31 out'.val[j]!) := by
  intro fuel
  induction fuel with
  | zero =>
    intro out width factor _ hfuel _ cout
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.basis.values_loop0
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (width < 512#usize) := by
      intro hc; change width.val < (512#usize).val at hc; omega
    have hbody : aspis_core.r0.basis.values_loop0.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl, cout⟩
  | succ fuel ih =>
    intro out width factor hw1 hfuel cfac cout
    have h512 : (512#usize).val = 512 := rfl
    have h2v : (2#usize).val = 2 := rfl
    unfold aspis_core.r0.basis.values_loop0
    rw [loop.eq_def]; dsimp only
    by_cases hlt : width < 512#usize
    · have hwlt : width.val < 512 := by change width.val < (512#usize).val at hlt; omega
      let rem := Usize.wrapping_sub 512#usize width
      have hrem : rem.val = 512 - width.val := by
        change (Usize.wrapping_sub 512#usize width).val = 512 - width.val
        rw [PlatformWord.usize_wrapping_sub_val 512#usize width (by rw [h512]; omega), h512]
      let i1 := core.cmp.impls.OrdUsize.min width rem
      have hi1_le : i1.val ≤ 512 - width.val := by
        show (core.cmp.impls.OrdUsize.min width rem).val ≤ 512 - width.val
        unfold core.cmp.impls.OrdUsize.min
        split_ifs with h
        · omega
        · have : width.val ≤ rem.val := by
            have hnot : ¬ (rem.val < width.val) := h
            omega
          omega
      have h0v : (0#usize).val = 0 := rfl
      obtain ⟨out1, hout1, cout1⟩ := basis_values_inner_qm31_total_canon platform width factor cfac
        i1 (by omega) i1.val 0#usize out (by omega) cout
      obtain ⟨factor1, hfactor1, cfac1⟩ := basis_double_qm31_total_canon factor cfac
      have hw2 : (Usize.wrapping_mul width 2#usize).val = width.val * 2 := by
        rw [PlatformWord.usize_wrapping_mul_val width 2#usize (by rw [h2v]; omega), h2v]
      have hbody : aspis_core.r0.basis.values_loop0.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
          out width factor = ok (.cont (out1, Usize.wrapping_mul width 2#usize, factor1)) := by
        unfold aspis_core.r0.basis.values_loop0.body
        dsimp only [i1, rem] at hout1
        simp only [hlt, ↓reduceIte, hout1, hfactor1, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih out1 (Usize.wrapping_mul width 2#usize) factor1 (by omega) (by omega) cfac1 cout1
    · have hbody : aspis_core.r0.basis.values_loop0.body
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
          out width factor = ok (.done out) := by
        unfold aspis_core.r0.basis.values_loop0.body; simp only [hlt, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl, cout⟩

private theorem eval_pair_loop_qm31_total_canon (platform : I1.PlatformWord64)
    (q : Array aspis_core.field.QM31 1024#usize)
    (cq : ∀ i < 1024, PVQM31.CanonQM31 q.val[i]!)
    (basis : Array aspis_core.field.QM31 512#usize)
    (cbasis : ∀ j < 512, PVQM31.CanonQM31 basis.val[j]!) :
    ∀ (k : Nat) (p0 p1 : aspis_core.field.QM31) (idx : Usize),
      idx.val + k = 512 →
      PVQM31.CanonQM31 p0 → PVQM31.CanonQM31 p1 →
      ∃ p0' p1', aspis_core.r0.encoder.eval_pair_loop
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (p0', p1') ∧
        PVQM31.CanonQM31 p0' ∧ PVQM31.CanonQM31 p1' := by
  intro k
  induction k with
  | zero =>
    intro p0 p1 idx hidx cp0 cp1
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.encoder.eval_pair_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (idx < 512#usize) := by intro hc; change idx.val < (512#usize).val at hc; omega
    have hbody : aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (.done (p0, p1)) := by
      unfold aspis_core.r0.encoder.eval_pair_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨p0, p1, rfl, cp0, cp1⟩
  | succ k ih =>
    intro p0 p1 idx hidx cp0 cp1
    have h512 : (512#usize).val = 512 := rfl
    have h1024 : (1024#usize).val = 1024 := rfl
    have h2v : (2#usize).val = 2 := rfl
    unfold aspis_core.r0.encoder.eval_pair_loop
    rw [loop.eq_def]; dsimp only
    have hlt : idx < 512#usize := by change idx.val < (512#usize).val; omega
    have hi_val : (Usize.wrapping_mul 2#usize idx).val = 2 * idx.val := by
      rw [PlatformWord.usize_wrapping_mul_val 2#usize idx (by rw [h2v]; omega), h2v]
    have hi2_val : (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize).val =
        2 * idx.val + 1 := by
      rw [PlatformWord.usize_wrapping_add_one _ (by rw [hi_val]; omega), hi_val]
    obtain ⟨t, ht, hteq⟩ := array_index_ok_s7 q (Usize.wrapping_mul 2#usize idx)
      (by rw [h1024, hi_val]; omega)
    have ct : PVQM31.CanonQM31 t := by rw [hteq]; exact cq _ (by omega)
    obtain ⟨t1, ht1, ht1eq⟩ := array_index_ok_s7 basis idx (by rw [h512]; omega)
    have ct1 : PVQM31.CanonQM31 t1 := by rw [ht1eq]; exact cbasis _ (by omega)
    obtain ⟨t2, ht2, ct2, _⟩ := PVQM31.qm31_mul_refines t t1 ct ct1
    obtain ⟨p01, hp01, cp01, _⟩ := PVQM31.qm31_add_refines p0 t2 cp0 ct2
    obtain ⟨t3, ht3, ht3eq⟩ := array_index_ok_s7 q
      (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize)
      (by rw [h1024, hi2_val]; omega)
    have ct3 : PVQM31.CanonQM31 t3 := by rw [ht3eq]; exact cq _ (by omega)
    obtain ⟨t4, ht4, ct4, _⟩ := PVQM31.qm31_mul_refines t3 t1 ct3 ct1
    obtain ⟨p11, hp11, cp11, _⟩ := PVQM31.qm31_add_refines p1 t4 cp1 ct4
    have hk1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      I2.usize_succ30 platform idx (by omega)
    have hbody : aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (.cont (p01, p11, Usize.wrapping_add idx 1#usize)) := by
      unfold aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.add
      simp only [hlt, ↓reduceIte, ht, ht1, ht2, hp01, ht3, ht4, hp11, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih p01 p11 (Usize.wrapping_add idx 1#usize) (by omega) cp01 cp11

theorem eval_message_qm31_total_canon (platform : I1.PlatformWord64)
    (q : Array aspis_core.field.QM31 1024#usize)
    (cq : ∀ i < 1024, PVQM31.CanonQM31 q.val[i]!)
    (z : aspis_core.r0.domain.Point aspis_core.field.QM31)
    (czx : PVQM31.CanonQM31 z.x) (czy : PVQM31.CanonQM31 z.y) :
    ∃ v, aspis_core.r0.encoder.eval_message
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField q z = ok v ∧
      PVQM31.CanonQM31 v := by
  have h512 : (512#usize).val = 512 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h0v : (0#usize).val = 0 := rfl
  unfold aspis_core.r0.encoder.eval_message aspis_core.r0.encoder.eval_pair
    aspis_core.r0.basis.values
  have crep : ∀ j < 512, PVQM31.CanonQM31
      (Array.repeat 512#usize
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE).val[j]! := by
    intro j hj
    have hj' : j < (Array.repeat 512#usize
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE).val.length := by
      simp [h512, hj]
    rw [getElem!_pos _ j hj']
    simp only [Array.repeat_val, List.getElem_replicate]
    exact qm31_codefield_one_canon
  obtain ⟨basis, hbasis, cbasis⟩ := basis_values_outer_qm31_total_canon platform 512
    (Array.repeat 512#usize aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ONE)
    1#usize z.x (by omega) (by omega) czx crep
  obtain ⟨p0, p1, hpair, cp0, cp1⟩ := eval_pair_loop_qm31_total_canon platform q cq basis cbasis
    512 aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.ZERO 0#usize (by omega)
    qm31_codefield_zero_canon qm31_codefield_zero_canon
  obtain ⟨t, ht, ct, _⟩ := PVQM31.qm31_mul_refines z.y p1 czy cp1
  obtain ⟨r, hr, cr, _⟩ := PVQM31.qm31_add_refines p0 t cp0 ct
  simp only [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField, lift, hbasis,
    bind_tc_eq, bind_ok]
  rw [pair_bind_ok_s57 hpair]
  simp only [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.mul,
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.add,
    ht, hr, bind_tc_eq, bind_ok]
  exact ⟨r, rfl, cr⟩

/-! ## 3. Totality & Canonicality of `column_extras`, `before_z0_values`, `endpoint_values` -/

private theorem column_vec_to_s2_coeffs_canon (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv_len : v.val.length = 1024)
    (hv_canon : ∀ x ∈ v.val, PVQM31.CanonQM31 x) :
    ∃ (r : core.result.Result (Array aspis_core.field.QM31 1024#usize)
        core.array.TryFromSliceError)
      (rows coeffs : Array aspis_core.field.QM31 1024#usize),
      core.array.TryFromSharedArraySlice.try_from 1024#usize (alloc.vec.Vec.deref v) = ok r ∧
      core.result.Result.unwrap core.fmt.DebugTryFromSliceError r = ok rows ∧
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 rows =
        ok coeffs ∧
      (∀ i < 1024, PVQM31.CanonQM31 coeffs.val[i]!) ∧
      (∀ y ∈ coeffs.val, PVQM31.CanonQM31 y) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  let s := alloc.vec.Vec.deref v
  have hs_val : s.val = v.val := by simp [s, alloc.vec.Vec.deref]
  have hslen : s.len = 1024#usize := by
    apply UScalar.eq_of_val_eq
    change s.val.length = (1024#usize).val
    rw [hs_val, hv_len, h1024]
  let rows : Array aspis_core.field.QM31 1024#usize :=
    Array.from s.val (by rw [hs_val, hv_len, h1024])
  have htry : core.array.TryFromSharedArraySlice.try_from 1024#usize s = ok (.Ok rows) := by
    unfold core.array.TryFromSharedArraySlice.try_from
    simp only [hslen, ↓reduceDIte]
    rfl
  have hunw : core.result.Result.unwrap core.fmt.DebugTryFromSliceError (.Ok rows) = ok rows := rfl
  have hrows_canon : ∀ i < 1024, PVQM31.CanonQM31 rows.val[i]! := by
    intro i hi
    have hilen : i < rows.val.length := by rw [rows.property, h1024]; exact hi
    rw [getElem!_pos rows.val i hilen]
    have hmem : rows.val[i]'hilen ∈ v.val := by
      have hrval : rows.val = v.val := by simp [rows, Array.from_val, hs_val]
      simpa [hrval] using List.getElem_mem hilen
    exact hv_canon _ hmem
  obtain ⟨coeffs, hcoeffs, hcoeffs_mem⟩ := variant_s2_coefficients_canon platform rows hrows_canon
  have hcoeffs_idx : ∀ i < 1024, PVQM31.CanonQM31 coeffs.val[i]! := by
    intro i hi
    have hilen : i < coeffs.val.length := by rw [coeffs.property, h1024]; exact hi
    rw [getElem!_pos coeffs.val i hilen]
    exact hcoeffs_mem _ (List.getElem_mem hilen)
  exact ⟨.Ok rows, rows, coeffs, htry, hunw, hcoeffs, hcoeffs_idx, hcoeffs_mem⟩

theorem column_extras_total_canon (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ∀ l < 29, (columns.val[l]!).val.length = 1024)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, PVQM31.CanonQM31 x)
    (q4 q5 : aspis_core.field.QM31) (cq4 : PVQM31.CanonQM31 q4) (cq5 : PVQM31.CanonQM31 q5) :
    ∃ extras, host_semantic.column_extras columns .S2 q4 q5 = ok extras ∧
      ∀ l < 29, PVQM31.CanonQM31 extras.val[l]! := by
  have h29 : (29#usize).val = 29 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hloop : ∀ (k : Nat) (out : Array aspis_core.field.QM31 29#usize) (l : Usize),
      l.val + k = 29 →
      (∀ j < 29, PVQM31.CanonQM31 out.val[j]!) →
      ∃ out', host_semantic.column_extras_loop columns .S2 q4 q5 out l = ok out' ∧
        ∀ j < 29, PVQM31.CanonQM31 out'.val[j]! := by
    intro k
    induction k with
    | zero =>
      intro out l hl cout
      unfold host_semantic.column_extras_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (l < 29#usize) := by intro hc; change l.val < (29#usize).val at hc; omega
      have hbody : host_semantic.column_extras_loop.body columns .S2 q4 q5 out l =
          ok (.done out) := by
        unfold host_semantic.column_extras_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]; exact ⟨out, rfl, cout⟩
    | succ k ih =>
      intro out l hl cout
      unfold host_semantic.column_extras_loop
      rw [loop.eq_def]; dsimp only
      have hlt : l < 29#usize := by change l.val < (29#usize).val; omega
      obtain ⟨v, hv, hveq⟩ := array_index_ok_s7 columns l (by rw [h29]; omega)
      have hv_len : v.val.length = 1024 := by rw [hveq]; exact hcols l.val (by omega)
      have hv_canon : ∀ x ∈ v.val, PVQM31.CanonQM31 x := by
        rw [hveq]; exact ccols l.val (by omega)
      obtain ⟨r, rows, coeffs, htry, hunw, hcoeffs, _, hcoeffs_mem⟩ :=
        column_vec_to_s2_coeffs_canon platform v hv_len hv_canon
      obtain ⟨q, hq, cq, _⟩ := I3.extra_refines platform coeffs hcoeffs_mem q4 q5 cq4 cq5
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_s7 out l q (by rw [h29]; omega)
      have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 :=
        I2.usize_succ30 platform l (by omega)
      have hbody : host_semantic.column_extras_loop.body columns .S2 q4 q5 out l =
          ok (.cont (out1, Usize.wrapping_add l 1#usize)) := by
        unfold host_semantic.column_extras_loop.body
        simp only [hlt, ↓reduceIte, hv, htry, hunw, hcoeffs, hq, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add l 1#usize) (by omega) (fun j hj => ?_)
      rw [hout1_spec j (by rw [h29]; exact hj)]
      split_ifs
      · exact cq
      · exact cout j hj
  unfold host_semantic.column_extras
  refine hloop 29 (Array.repeat 29#usize aspis_core.field.QM31.ZERO) 0#usize (by omega)
    (fun j hj => ?_)
  have hj' : j < (Array.repeat 29#usize aspis_core.field.QM31.ZERO).val.length := by
    simp [h29, hj]
  rw [getElem!_pos _ j hj']
  simp only [Array.repeat_val, List.getElem_replicate]
  exact PVQM31.qm31_zero_canon

theorem before_z0_values_total_canon (platform : I1.PlatformWord64)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (cclaims : ∀ p < 3, ∀ l < 29, PVQM31.CanonQM31 (claims.val[p]!).val[l]!)
    (extras : Array aspis_core.field.QM31 29#usize)
    (cextras : ∀ l < 29, PVQM31.CanonQM31 extras.val[l]!) :
    ∃ a1, host_semantic.before_z0_values claims extras = ok a1 ∧
      ∀ i < 116, ∃ q, PVQM31.CanonQM31 q ∧
        a1.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO } := by
  have h3 : (3#usize).val = 3 := rfl
  have h29 : (29#usize).val = 29 := rfl
  have h87 : (87#usize).val = 87 := rfl
  have h116 : (116#usize).val = 116 := rfl
  have h0v : (0#usize).val = 0 := rfl
  let CellOk (w : aspis_core.field.wide_exact.WideExact) : Prop :=
    ∃ q, PVQM31.CanonQM31 q ∧ w = { c0 := q, c1 := aspis_core.field.QM31.ZERO }
  have hinner : ∀ (p : Usize), p.val < 3 →
      ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 116#usize) (lane : Usize),
        lane.val + k = 29 →
        (∀ j < 116, CellOk out.val[j]!) →
        ∃ out', host_semantic.before_z0_values_loop0_loop0 claims out p lane = ok out' ∧
          (∀ j < 116, CellOk out'.val[j]!) := by
    intro p hp k
    induction k with
    | zero =>
      intro out lane hlane cout
      unfold host_semantic.before_z0_values_loop0_loop0
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (lane < 29#usize) := by
        intro hc; change lane.val < (29#usize).val at hc; omega
      have hbody : host_semantic.before_z0_values_loop0_loop0.body claims p out lane =
          ok (.done out) := by
        unfold host_semantic.before_z0_values_loop0_loop0.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]; exact ⟨out, rfl, cout⟩
    | succ k ih =>
      intro out lane hlane cout
      unfold host_semantic.before_z0_values_loop0_loop0
      rw [loop.eq_def]; dsimp only
      have hlt : lane < 29#usize := by change lane.val < (29#usize).val; omega
      obtain ⟨row, hrow, hroweq⟩ := array_index_ok_s7 claims p (by rw [h3]; exact hp)
      obtain ⟨q, hq, hqeq⟩ := array_index_ok_s7 row lane (by rw [h29]; omega)
      have cq : PVQM31.CanonQM31 q := by
        rw [hqeq, hroweq]; exact cclaims p.val hp lane.val (by omega)
      have hwe := Pin3Con.wide_exact_from_qm31_canon q cq
      have hmul : (Usize.wrapping_mul 29#usize p).val = 29 * p.val := by
        rw [PlatformWord.usize_wrapping_mul_val 29#usize p (by rw [h29]; omega), h29]
      have hadd : (Usize.wrapping_add (Usize.wrapping_mul 29#usize p) lane).val =
          29 * p.val + lane.val := by
        rw [PlatformWord.usize_wrapping_add_val _ lane (by rw [hmul]; omega), hmul]
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_s7 out
        (Usize.wrapping_add (Usize.wrapping_mul 29#usize p) lane)
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by rw [h116, hadd]; omega)
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
        I2.usize_succ30 platform lane (by omega)
      have hbody : host_semantic.before_z0_values_loop0_loop0.body claims p out lane =
          ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
        unfold host_semantic.before_z0_values_loop0_loop0.body
        simp only [hlt, ↓reduceIte, hrow, hq, hwe, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add lane 1#usize) (by omega) (fun j hj => ?_)
      rw [hout1_spec j (by rw [h116]; exact hj)]
      split_ifs
      · exact ⟨q, cq, rfl⟩
      · exact cout j hj
  have houter : ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 116#usize)
      (p : Usize), p.val + k = 3 →
      (∀ j < 116, CellOk out.val[j]!) →
      ∃ out', host_semantic.before_z0_values_loop0 claims out p = ok out' ∧
        (∀ j < 116, CellOk out'.val[j]!) := by
    intro k
    induction k with
    | zero =>
      intro out p hp cout
      unfold host_semantic.before_z0_values_loop0
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (p < 3#usize) := by intro hc; change p.val < (3#usize).val at hc; omega
      have hbody : host_semantic.before_z0_values_loop0.body claims out p = ok (.done out) := by
        unfold host_semantic.before_z0_values_loop0.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]; exact ⟨out, rfl, cout⟩
    | succ k ih =>
      intro out p hp cout
      unfold host_semantic.before_z0_values_loop0
      rw [loop.eq_def]; dsimp only
      have hlt : p < 3#usize := by change p.val < (3#usize).val; omega
      obtain ⟨out1, hout1, cout1⟩ := hinner p (by omega) 29 out 0#usize (by omega) cout
      have hp1 : (Usize.wrapping_add p 1#usize).val = p.val + 1 :=
        I2.usize_succ30 platform p (by omega)
      have hbody : host_semantic.before_z0_values_loop0.body claims out p =
          ok (.cont (out1, Usize.wrapping_add p 1#usize)) := by
        unfold host_semantic.before_z0_values_loop0.body
        simp only [hlt, ↓reduceIte, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      exact ih out1 (Usize.wrapping_add p 1#usize) (by omega) cout1
  have hloop1 : ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 116#usize)
      (lane : Usize), lane.val + k = 29 →
      (∀ j < 116, CellOk out.val[j]!) →
      ∃ out', host_semantic.before_z0_values_loop1 extras out lane = ok out' ∧
        (∀ j < 116, CellOk out'.val[j]!) := by
    intro k
    induction k with
    | zero =>
      intro out lane hlane cout
      unfold host_semantic.before_z0_values_loop1
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (lane < 29#usize) := by
        intro hc; change lane.val < (29#usize).val at hc; omega
      have hbody : host_semantic.before_z0_values_loop1.body extras out lane = ok (.done out) := by
        unfold host_semantic.before_z0_values_loop1.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]; exact ⟨out, rfl, cout⟩
    | succ k ih =>
      intro out lane hlane cout
      unfold host_semantic.before_z0_values_loop1
      rw [loop.eq_def]; dsimp only
      have hlt : lane < 29#usize := by change lane.val < (29#usize).val; omega
      obtain ⟨q, hq, hqeq⟩ := array_index_ok_s7 extras lane (by rw [h29]; omega)
      have cq : PVQM31.CanonQM31 q := by rw [hqeq]; exact cextras lane.val (by omega)
      have hwe := Pin3Con.wide_exact_from_qm31_canon q cq
      have hadd : (Usize.wrapping_add 87#usize lane).val = 87 + lane.val := by
        rw [PlatformWord.usize_wrapping_add_val 87#usize lane (by rw [h87]; omega), h87]
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_s7 out
        (Usize.wrapping_add 87#usize lane)
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by rw [h116, hadd]; omega)
      have hl1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
        I2.usize_succ30 platform lane (by omega)
      have hbody : host_semantic.before_z0_values_loop1.body extras out lane =
          ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
        unfold host_semantic.before_z0_values_loop1.body
        simp only [hlt, ↓reduceIte, hq, hwe, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add lane 1#usize) (by omega) (fun j hj => ?_)
      rw [hout1_spec j (by rw [h116]; exact hj)]
      split_ifs
      · exact ⟨q, cq, rfl⟩
      · exact cout j hj
  unfold host_semantic.before_z0_values
  let we0 : aspis_core.field.wide_exact.WideExact :=
    { c0 := aspis_core.field.QM31.ZERO, c1 := aspis_core.field.QM31.ZERO }
  have hdef : aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default = ok we0 := by
    unfold aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default
      aspis_core.field.QM31.Insts.CoreDefaultDefault.default
      aspis_core.field.CM31.Insts.CoreDefaultDefault.default
      aspis_core.field.M31.Insts.CoreDefaultDefault.default
    simp only [we0, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
      aspis_core.field.M31.ZERO, core.default.DefaultU32, bind_ok]
    rfl
  rw [hdef, bind_ok]
  dsimp only
  have cinit : ∀ j < 116, CellOk (Array.repeat 116#usize we0).val[j]! := by
    intro j hj
    have hj' : j < (Array.repeat 116#usize we0).val.length := by simp [h116, hj]
    rw [getElem!_pos _ j hj']
    simp only [Array.repeat_val, List.getElem_replicate]
    exact ⟨aspis_core.field.QM31.ZERO, PVQM31.qm31_zero_canon, rfl⟩
  obtain ⟨out1, hout1, cout1⟩ := houter 3 (Array.repeat 116#usize we0) 0#usize (by omega) cinit
  rw [hout1, bind_ok]
  exact hloop1 29 out1 0#usize (by omega) cout1

theorem endpoint_values_total_canon (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ∀ l < 29, (columns.val[l]!).val.length = 1024)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, PVQM31.CanonQM31 x)
    (z : aspis_core.r0.domain.Point aspis_core.field.QM31)
    (czx : PVQM31.CanonQM31 z.x) (czy : PVQM31.CanonQM31 z.y) :
    ∃ endpoint, host_semantic.endpoint_values columns .S2 z = ok endpoint ∧
      ∀ l < 29, ∃ q, PVQM31.CanonQM31 q ∧
        endpoint.val[l]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO } := by
  have h29 : (29#usize).val = 29 := rfl
  have h0v : (0#usize).val = 0 := rfl
  let CellOk (w : aspis_core.field.wide_exact.WideExact) : Prop :=
    ∃ q, PVQM31.CanonQM31 q ∧ w = { c0 := q, c1 := aspis_core.field.QM31.ZERO }
  have hloop : ∀ (k : Nat) (out : Array aspis_core.field.wide_exact.WideExact 29#usize)
      (l : Usize), l.val + k = 29 →
      (∀ j < 29, CellOk out.val[j]!) →
      ∃ out', host_semantic.endpoint_values_loop columns .S2 z out l = ok out' ∧
        (∀ j < 29, CellOk out'.val[j]!) := by
    intro k
    induction k with
    | zero =>
      intro out l hl cout
      unfold host_semantic.endpoint_values_loop
      rw [loop.eq_def]; dsimp only
      have hnot : ¬ (l < 29#usize) := by intro hc; change l.val < (29#usize).val at hc; omega
      have hbody : host_semantic.endpoint_values_loop.body columns .S2 z out l = ok (.done out) := by
        unfold host_semantic.endpoint_values_loop.body; simp only [hnot, ↓reduceIte]
      rw [hbody, bind_ok]; exact ⟨out, rfl, cout⟩
    | succ k ih =>
      intro out l hl cout
      unfold host_semantic.endpoint_values_loop
      rw [loop.eq_def]; dsimp only
      have hlt : l < 29#usize := by change l.val < (29#usize).val; omega
      obtain ⟨v, hv, hveq⟩ := array_index_ok_s7 columns l (by rw [h29]; omega)
      have hv_len : v.val.length = 1024 := by rw [hveq]; exact hcols l.val (by omega)
      have hv_canon : ∀ x ∈ v.val, PVQM31.CanonQM31 x := by
        rw [hveq]; exact ccols l.val (by omega)
      obtain ⟨r, rows, coeffs, htry, hunw, hcoeffs, hcoeffs_idx, _⟩ :=
        column_vec_to_s2_coeffs_canon platform v hv_len hv_canon
      obtain ⟨q, hq, cq⟩ := eval_message_qm31_total_canon platform coeffs hcoeffs_idx z czx czy
      have hwe := Pin3Con.wide_exact_from_qm31_canon q cq
      obtain ⟨out1, hout1, hout1_spec⟩ := array_update_ok_s7 out l
        { c0 := q, c1 := aspis_core.field.QM31.ZERO } (by rw [h29]; omega)
      have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 :=
        I2.usize_succ30 platform l (by omega)
      have hbody : host_semantic.endpoint_values_loop.body columns .S2 z out l =
          ok (.cont (out1, Usize.wrapping_add l 1#usize)) := by
        unfold host_semantic.endpoint_values_loop.body
        simp only [hlt, ↓reduceIte, hv, htry, hunw, hcoeffs, hq, hwe, hout1, lift, bind_ok]
      rw [hbody, bind_ok]
      refine ih out1 (Usize.wrapping_add l 1#usize) (by omega) (fun j hj => ?_)
      rw [hout1_spec j (by rw [h29]; exact hj)]
      split_ifs
      · exact ⟨q, cq, rfl⟩
      · exact cout j hj
  unfold host_semantic.endpoint_values
  let we0 : aspis_core.field.wide_exact.WideExact :=
    { c0 := aspis_core.field.QM31.ZERO, c1 := aspis_core.field.QM31.ZERO }
  have hdef : aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default = ok we0 := by
    unfold aspis_core.field.wide_exact.WideExact.Insts.CoreDefaultDefault.default
      aspis_core.field.QM31.Insts.CoreDefaultDefault.default
      aspis_core.field.CM31.Insts.CoreDefaultDefault.default
      aspis_core.field.M31.Insts.CoreDefaultDefault.default
    simp only [we0, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
      aspis_core.field.M31.ZERO, core.default.DefaultU32, bind_ok]
    rfl
  rw [hdef, bind_ok]
  dsimp only
  have cinit : ∀ j < 29, CellOk (Array.repeat 29#usize we0).val[j]! := by
    intro j hj
    have hj' : j < (Array.repeat 29#usize we0).val.length := by simp [h29, hj]
    rw [getElem!_pos _ j hj']
    simp only [Array.repeat_val, List.getElem_replicate]
    exact ⟨aspis_core.field.QM31.ZERO, PVQM31.qm31_zero_canon, rfl⟩
  exact hloop 29 (Array.repeat 29#usize we0) 0#usize (by omega) cinit

/-! ## 4. Generic Wire Encoding, Framing & `parse_record` Totality for Rows 25 & 26 -/

private lemma usize_max_ge_s7 (_platform : I1.PlatformWord64) : 4294967295 ≤ Usize.max := by
  have := PlatformWord.usize_max_ge
  omega

private lemma vec_push_u8_total_s7 (v : alloc.vec.Vec U8) (b : U8)
    (hfit : v.val.length + 1 ≤ Usize.max) :
    ∃ v', alloc.vec.Vec.push v b = ok v' ∧ v'.val = v.val ++ [b] := by
  unfold alloc.vec.Vec.push
  have hlt : v.length < Usize.max := by change v.val.length < Usize.max; omega
  have hle : v.val.length + 1 ≤ Usize.max := hfit
  simp [hlt, hle]

private lemma toChunksExact_append_32_s7 (c rest : List U8) (hc : c.length = 32) :
    (List.toChunksExact 32 (by decide) (c ++ rest)).1 =
      c :: (List.toChunksExact 32 (by decide) rest).1 := by
  rw [List.toChunksExact]
  have hnotlt : ¬ (c ++ rest).length < 32 := by simp [hc]
  simp only [hnotlt, ↓reduceDIte]
  have htake : (c ++ rest).take 32 = c := by
    rw [List.take_append_of_le_length (by omega), ← hc, List.take_length]
  have hdrop : (c ++ rest).drop 32 = rest := by
    rw [List.drop_append_of_le_length (by omega), ← hc, List.drop_length, List.nil_append]
  rw [htake, hdrop]

private lemma toChunksExact_nil_32_s7 :
    (List.toChunksExact 32 (by decide) ([] : List U8)).1 = [] := by
  unfold List.toChunksExact
  simp

private def ValidChunksS7 (platform : I1.PlatformWord64) : Nat → List U8 → Prop
  | 0, l => l = []
  | n + 1, l =>
      ∃ (c rest : List U8) (q : aspis_core.field.QM31) (hc : c.length = 32),
        l = c ++ rest ∧
        aspis_core.field.wide_exact.WideExact.from_le_bytes (Slice.from c (by
          have := usize_max_ge_s7 platform; omega)) =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO }) ∧
        ValidChunksS7 platform n rest

private lemma validChunksS7_length {platform : I1.PlatformWord64} :
    ∀ {n : Nat} {l : List U8}, ValidChunksS7 platform n l → l.length = 32 * n
  | 0, _, rfl => rfl
  | n + 1, _, ⟨c, rest, _, hc, rfl, _, hrest⟩ => by
      have hr := validChunksS7_length hrest
      simp [hc, hr]; omega

private lemma validChunksS7_append {platform : I1.PlatformWord64} {m n : Nat} {l1 l2 : List U8}
    (h1 : ValidChunksS7 platform m l1) (h2 : ValidChunksS7 platform n l2) :
    ValidChunksS7 platform (m + n) (l1 ++ l2) := by
  induction m generalizing l1 with
  | zero =>
    subst h1; simpa [ValidChunksS7] using h2
  | succ k ih =>
    obtain ⟨c, rest, q, hc, rfl, hdec, hrest⟩ := h1
    rw [Nat.succ_add]
    exact ⟨c, rest ++ l2, q, hc, by simp [List.append_assoc], hdec, ih hrest⟩

private lemma validChunksS7_toChunksExact {platform : I1.PlatformWord64} :
    ∀ {n : Nat} {l : List U8}, ValidChunksS7 platform n l →
      ∀ chunk ∈ (List.toChunksExact 32 (by decide) l).1,
        ∃ (hc : chunk.length = 32) (q : aspis_core.field.QM31),
          aspis_core.field.wide_exact.WideExact.from_le_bytes (Slice.from chunk (by
            have := usize_max_ge_s7 platform; omega)) =
            ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO })
  | 0, _, rfl => by rw [toChunksExact_nil_32_s7]; simp
  | n + 1, _, ⟨c, rest, q, hc, rfl, hdec, hrest⟩ => by
      rw [toChunksExact_append_32_s7 c rest hc]
      intro ch hch
      simp only [List.mem_cons] at hch
      rcases hch with rfl | hch
      · exact ⟨hc, q, hdec⟩
      · exact validChunksS7_toChunksExact hrest ch hch

private lemma validate_record_fields_loop_ok_s7 (row : U8) :
    ∀ (chunks : List (Slice U8)) (rem : Slice U8) (cnt : Usize),
      cnt.val + chunks.length ≤ Usize.max →
      (∀ s ∈ chunks, ∃ q,
        aspis_core.field.wide_exact.WideExact.from_le_bytes s =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO })) →
      r1_wire.validate_record_fields_loop
        { iter := { chunks := chunks, remainder := rem }, count := cnt } row = ok (.Ok ()) := by
  intro chunks
  induction chunks with
  | nil =>
    intro rem cnt _ _
    unfold r1_wire.validate_record_fields_loop
    apply Pin3Fold.loop_done_step
    unfold r1_wire.validate_record_fields_loop.body
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorChunksExact,
      core.slice.iter.IteratorChunksExact.next]
  | cons ch rest ih =>
    intro rem cnt hfit hchunks
    obtain ⟨q, hdec⟩ := hchunks ch (List.mem_cons_self ..)
    have hcnt_add : ∃ cnt', cnt + 1#usize = ok cnt' ∧ cnt'.val = cnt.val + 1 := by
      have h1 : (1#usize).val = 1 := rfl
      have hle : cnt.val + (1#usize).val ≤ Usize.max := by rw [h1]; simp at hfit; omega
      have hlt : cnt.val + 1 < 2 ^ System.Platform.numBits := by
        have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by
          simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits]
        omega
      refine ⟨UScalar.ofNatCore (cnt.val + 1) hlt, ?_, rfl⟩
      simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, hlt, h1]
    obtain ⟨cnt', hcnt', hcnt'_val⟩ := hcnt_add
    have hne_zero : core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31
        aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok false :=
      qm31_ne_canon_false_s7 PVQM31.qm31_zero_canon PVQM31.qm31_zero_canon rfl
    unfold r1_wire.validate_record_fields_loop
    have hrest_fit : cnt'.val + rest.length ≤ Usize.max := by
      rw [hcnt'_val]; simp at hfit; omega
    have hrest_ch : ∀ s ∈ rest, ∃ q,
        aspis_core.field.wide_exact.WideExact.from_le_bytes s =
          ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :=
      fun s hs => hchunks s (List.mem_cons_of_mem ch hs)
    apply Pin3Fold.loop_cont_step _ _ _ _ ?_ (ih rem cnt' hrest_fit hrest_ch)
    unfold r1_wire.validate_record_fields_loop.body
    have hnext_it : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorChunksExact U8)
        { iter := { chunks := ch :: rest, remainder := rem }, count := cnt } =
        ok (some (cnt, ch), { iter := { chunks := rest, remainder := rem }, count := cnt' }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.iter.traits.iterator.IteratorChunksExact,
        core.slice.iter.IteratorChunksExact.next, hcnt']
    rw [hnext_it, bind_ok]
    show (do let o1 ← aspis_core.field.wide_exact.WideExact.from_le_bytes ch; _) = _
    simp only [bind_tc_eq, hdec, bind_ok, aspis_core.field.wide_exact.WideExact.impl.c1, hne_zero,
      Bool.false_eq_true, ↓reduceIte]

private lemma encode_value_slice_loop_total_gen (platform : I1.PlatformWord64)
    {N : Usize} (hN : N.val ≤ 200)
    (wv : Array aspis_core.field.wide_exact.WideExact N)
    (hwv : ∀ i < N.val, ∃ q, PVQM31.CanonQM31 q ∧
      wv.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :
    ∀ (n : Nat) (out : alloc.vec.Vec U8) (idx : Usize),
      idx.val ≤ N.val → N.val - idx.val = n →
      ValidChunksS7 platform idx.val out.val →
      ∃ enc, r1_wire.encode_value_slice_loop (Array.to_slice wv) out idx = ok enc ∧
        ValidChunksS7 platform N.val enc.val := by
  intro n
  induction n with
  | zero =>
    intro out idx hle hn hv
    have hlen : (Array.to_slice wv).val.length = N.val := by simpa [Array.to_slice] using wv.property
    have hge : ¬ idx < Slice.len (Array.to_slice wv) := by
      intro hlt
      have hlt' : idx.val < (Slice.len (Array.to_slice wv)).val := hlt
      simp [Slice.len, Array.to_slice, hlen] at hlt'
      omega
    have hidxN : idx.val = N.val := by omega
    refine ⟨out, ?_, by rwa [← hidxN]⟩
    unfold r1_wire.encode_value_slice_loop
    apply Pin3Fold.loop_done_step
    unfold r1_wire.encode_value_slice_loop.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro out idx hle hn hv
    have hlen : (Array.to_slice wv).val.length = N.val := by simpa [Array.to_slice] using wv.property
    have hlt : idx < Slice.len (Array.to_slice wv) := by
      change idx.val < (Slice.len (Array.to_slice wv)).val
      simp [Slice.len, Array.to_slice, hlen]; omega
    have hil : idx.val < wv.val.length := by rw [wv.property]; omega
    have hidx : Slice.index_usize (Array.to_slice wv) idx = ok wv.val[idx.val]! := by
      simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hil,
        List.getElem!_eq_getElem?_getD]
    obtain ⟨q, cq, hq⟩ := hwv idx.val (by omega)
    obtain ⟨bytes, hto, hfrom⟩ := Pin3Con.wide_exact_to_le_bytes_roundtrip q cq
    have hout_len : out.val.length = 32 * idx.val := validChunksS7_length hv
    have hblen : bytes.val.length = 32 := bytes.property
    have hfit : out.val.length + (Array.to_slice bytes).val.length ≤ Usize.max := by
      have := usize_max_ge_s7 platform
      simp [Array.to_slice, hblen, hout_len]; omega
    obtain ⟨out1, hext, hout1_val⟩ := Pin3Con.vec_extend_u8_total out (Array.to_slice bytes) hfit
    have hv_one : ValidChunksS7 platform 1 bytes.val := by
      refine ⟨bytes.val, [], q, hblen, by simp, ?_, rfl⟩
      simpa only [Array.to_slice] using hfrom
    have hi1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      I2.usize_succ30 platform idx (by omega)
    have hv1 : ValidChunksS7 platform (Usize.wrapping_add idx 1#usize).val out1.val := by
      rw [hi1, hout1_val]
      simpa [Array.to_slice] using validChunksS7_append hv hv_one
    obtain ⟨enc, henc, hvN⟩ := ih out1 (Usize.wrapping_add idx 1#usize) (by omega) (by omega) hv1
    refine ⟨enc, ?_, hvN⟩
    unfold r1_wire.encode_value_slice_loop
    apply Pin3Fold.loop_cont_step _ _ _ _ ?_ henc
    unfold r1_wire.encode_value_slice_loop.body
    simp only [hlt, ↓reduceIte, hidx, hq, hto, lift, hext, bind_ok]

private theorem encode_and_record_total_gen (platform : I1.PlatformWord64)
    {N : Usize} (hN : N.val ≤ 120)
    (row tag : U8) (sz : Usize) (hrow14 : 14 ≤ row.val) (hsz : sz.val = 32 * N.val)
    (hshape : r1_wire.row_shape row = ok (some (tag, sz)))
    (wv : Array aspis_core.field.wide_exact.WideExact N)
    (hwv : ∀ i < N.val, ∃ q, PVQM31.CanonQM31 q ∧
      wv.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :
    ∃ enc wire,
      r1_wire.encode_value_slice (Array.to_slice wv) = ok enc ∧
      enc.val.length = sz.val ∧
      r1_wire.record row (alloc.vec.Vec.deref enc) = ok (.Ok wire) ∧
      wire.val.length = 5 + sz.val ∧
      (alloc.vec.Vec.deref wire).val.map sourceByte =
        framed4 (sourceByte tag) (enc.val.map sourceByte) ∧
      r1_wire.parse_record row (alloc.vec.Vec.deref wire) =
        ok (.Ok (alloc.vec.Vec.deref enc)) := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨enc, henc_loop, hvN⟩ := encode_value_slice_loop_total_gen platform (by omega) wv hwv
    N.val (alloc.vec.Vec.new U8) 0#usize (by omega) (by omega)
    (by rw [h0v]; rfl)
  have henc : r1_wire.encode_value_slice (Array.to_slice wv) = ok enc := henc_loop
  have henc_len : enc.val.length = sz.val := by
    rw [hsz]; exact validChunksS7_length hvN
  have hval_fields : r1_wire.validate_record_fields row (alloc.vec.Vec.deref enc) = ok (.Ok ()) := by
    unfold r1_wire.validate_record_fields
    unfold core.slice.Slice.chunks_exact
    have h32 : (32#usize).val > 0 := by have : (32#usize).val = 32 := rfl; omega
    simp only [h32, ↓reduceDIte, bind_tc_eq, bind_ok]
    simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_eq, bind_ok]
    apply validate_record_fields_loop_ok_s7 row
    · have hlen_chunks : (List.toChunksExact 32 (by decide) enc.val).1.length = N.val := by
        have : ∀ n l, ValidChunksS7 platform n l →
            (List.toChunksExact 32 (by decide) l).1.length = n := by
          intro n
          induction n with
          | zero => intro l hl; subst hl; rw [toChunksExact_nil_32_s7]; rfl
          | succ k ih =>
            intro l ⟨c, rest, _, hc, hl, _, hr⟩
            subst hl
            rw [toChunksExact_append_32_s7 c rest hc]; simp [ih rest hr]
        exact this N.val enc.val hvN
      have hmax := usize_max_ge_s7 platform
      change (0#usize).val + ((List.toChunksExact 32 (by decide)
        (alloc.vec.Vec.deref enc).val).1.attach.map _).length ≤ Usize.max
      rw [List.length_map, List.length_attach]
      have hderef : (alloc.vec.Vec.deref enc).val = enc.val := by simp [alloc.vec.Vec.deref]
      rw [hderef, hlen_chunks, h0v]
      omega
    · intro s hs
      have hderef : (alloc.vec.Vec.deref enc).val = enc.val := by simp [alloc.vec.Vec.deref]
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hs
      obtain ⟨c, hc, rfl⟩ := hs
      rw [hderef] at hc
      obtain ⟨_, q, hdec⟩ := validChunksS7_toChunksExact hvN c hc
      exact ⟨q, hdec⟩
  set sz32 : U32 := UScalar.cast .U32 sz
  have hsz32_val : sz32.val = sz.val :=
    PlatformWord.cast_usize_to_u32_val sz (by omega)
  set hdr := core.num.U32.to_le_bytes sz32
  have hhdr_len : hdr.val.length = 4 := hdr.property
  have h5v : (5#usize).val = 5 := rfl
  have h5add_val : (Usize.wrapping_add 5#usize sz).val = 5 + sz.val := by
    rw [PlatformWord.usize_wrapping_add_val 5#usize sz (by rw [h5v]; omega), h5v]
  have hcap : (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz)).val = [] := rfl
  obtain ⟨out1, hout1, hout1_val⟩ := vec_push_u8_total_s7
    (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize sz)) tag
    (by rw [hcap]; simp; have := usize_max_ge_s7 platform; omega)
  rw [hcap, List.nil_append] at hout1_val
  obtain ⟨out2, hout2, hout2_val⟩ := Pin3Con.vec_extend_u8_total out1 (Array.to_slice hdr)
    (by have := usize_max_ge_s7 platform
        have hlen1 : out1.val.length = 1 := by simp [hout1_val]
        have hlenh : (Array.to_slice hdr).val.length = 4 := by simpa [Array.to_slice] using hhdr_len
        omega)
  obtain ⟨wire, hwire, hwire_val⟩ := Pin3Con.vec_extend_u8_total out2 (alloc.vec.Vec.deref enc)
    (by have := usize_max_ge_s7 platform
        have hlen2 : out2.val.length = 5 := by
          have : (Array.to_slice hdr).val.length = 4 := by simpa [Array.to_slice] using hhdr_len
          simp [hout2_val, hout1_val, this]
        have hlene : (alloc.vec.Vec.deref enc).val.length = sz.val := by
          simpa [alloc.vec.Vec.deref] using henc_len
        omega)
  have hwire_list : wire.val = tag :: hdr.val ++ enc.val := by
    simp [hwire_val, hout2_val, hout1_val, Array.to_slice, alloc.vec.Vec.deref]
  have hwire_len : wire.val.length = 5 + sz.val := by
    rw [hwire_list]; simp [hhdr_len, henc_len]; omega
  have hparse : r1_wire.parse_record row (alloc.vec.Vec.deref wire) =
      ok (.Ok (alloc.vec.Vec.deref enc)) := by
    have hlen_ok : (Slice.len (alloc.vec.Vec.deref wire) != Usize.wrapping_add 5#usize sz) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      change (alloc.vec.Vec.deref wire).val.length = (Usize.wrapping_add 5#usize sz).val
      rw [h5add_val]
      simpa [alloc.vec.Vec.deref] using hwire_len
    unfold r1_wire.parse_record
    simp only [hshape, lift, bind_tc_eq, bind_ok, hlen_ok, Bool.false_eq_true, ↓reduceIte]
    have hidx0 : Slice.index_usize (alloc.vec.Vec.deref wire) 0#usize = ok tag := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwire_list, h0v]
    simp only [hidx0, bind_tc_eq, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hhdr_val_eq : hdr.val = [hdr.val[0]!, hdr.val[1]!, hdr.val[2]!, hdr.val[3]!] := by
      match h : hdr.val, hhdr_len with
      | [b0, b1, b2, b3], _ => rfl
    set b0 := hdr.val[0]!
    set b1 := hdr.val[1]!
    set b2 := hdr.val[2]!
    set b3 := hdr.val[3]!
    have hwl : wire.val = tag :: b0 :: b1 :: b2 :: b3 :: enc.val := by
      rw [hwire_list, hhdr_val_eq]; rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have h4v : (4#usize).val = 4 := rfl
    have hi1 : Slice.index_usize (alloc.vec.Vec.deref wire) 1#usize = ok b0 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl, h1v]
    have hi2 : Slice.index_usize (alloc.vec.Vec.deref wire) 2#usize = ok b1 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl, h2v]
    have hi3 : Slice.index_usize (alloc.vec.Vec.deref wire) 3#usize = ok b2 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl, h3v]
    have hi4 : Slice.index_usize (alloc.vec.Vec.deref wire) 4#usize = ok b3 := by
      simp [Slice.index_usize, alloc.vec.Vec.deref, hwl, h4v]
    simp only [hi1, hi2, hi3, hi4, lift, bind_tc_eq, bind_ok]
    have hrt : core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = sz32 := by
      have hmk : Array.make 4#usize [b0, b1, b2, b3] = hdr := by
        apply Aeneas.Std.Array.ext
        simpa using hhdr_val_eq.symm
      rw [hmk]
      exact I3.u32_roundtrip36 sz32
    have hcast_back : UScalar.cast .Usize sz32 = sz := by
      apply UScalar.eq_of_val_eq
      rw [PlatformWord.cast_u32_to_usize_val sz32, hsz32_val]
    simp only [hrt, hcast_back, lift, bind_tc_eq, bind_ok, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte]
    have hslice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (alloc.vec.Vec.deref wire)
        { start := 5#usize } = ok (alloc.vec.Vec.deref enc) := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
        core.slice.index.SliceIndexRangeFromUsizeSlice.index
      have h5le : (5#usize).val ≤ (alloc.vec.Vec.deref wire).val.length := by
        simp [alloc.vec.Vec.deref, hwl, h5v]
      simp only [h5le, ↓reduceIte]
      congr 1
      apply Slice.ext
      simp [Slice.drop, alloc.vec.Vec.deref, hwl, h5v]
    have hge14 : row ≥ 14#u8 := by change 14 ≤ row.val; exact hrow14
    simp only [hslice, hge14, ↓reduceIte, hval_fields, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    change (if (Slice.len (alloc.vec.Vec.deref wire) != Usize.wrapping_add 5#usize sz) = true then
        ok (core.result.Result.Err (r1_wire.Error.Length row))
      else if (tag != tag) = true then
        ok (core.result.Result.Err (r1_wire.Error.Tag row))
      else if (sz != sz) = true then
        ok (core.result.Result.Err (r1_wire.Error.Length row))
      else ok (core.result.Result.Ok (alloc.vec.Vec.deref enc))) =
      ok (core.result.Result.Ok (alloc.vec.Vec.deref enc))
    simp only [hlen_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hrec : r1_wire.record row (alloc.vec.Vec.deref enc) = ok (.Ok wire) := by
    unfold r1_wire.record
    rw [hshape, bind_ok]
    have hlen_enc_eq : Slice.len (alloc.vec.Vec.deref enc) = sz := by
      apply UScalar.eq_of_val_eq
      change (alloc.vec.Vec.deref enc).val.length = sz.val
      simpa [alloc.vec.Vec.deref] using henc_len
    dsimp only [hdr, sz32] at hout2
    simp [hlen_enc_eq, lift, hout1, hout2, hwire, hparse, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_, hframed⟩ := r1_wire_record_ok_shape_s7 platform row tag sz (by omega) hshape
    (alloc.vec.Vec.deref enc) wire hrec
  exact ⟨enc, wire, henc, henc_len, hrec, hwire_len,
    by simpa [alloc.vec.Vec.deref] using hframed, hparse⟩

theorem encode_and_record_total_25 (platform : I1.PlatformWord64)
    (a1 : Array aspis_core.field.wide_exact.WideExact 116#usize)
    (ha1 : ∀ i < 116, ∃ q, PVQM31.CanonQM31 q ∧
      a1.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :
    ∃ v25 rec25,
      r1_wire.encode_value_slice (Array.to_slice a1) = ok v25 ∧
      v25.val.length = 3712 ∧
      r1_wire.record 25#u8 (alloc.vec.Vec.deref v25) = ok (.Ok rec25) ∧
      rec25.val.length = 3717 ∧
      (alloc.vec.Vec.deref rec25).val.map sourceByte = framed4 4 (v25.val.map sourceByte) ∧
      r1_wire.parse_record 25#u8 (alloc.vec.Vec.deref rec25) =
        ok (.Ok (alloc.vec.Vec.deref v25)) := by
  have h116 : (116#usize).val = 116 := rfl
  have h3712 : (3712#usize).val = 3712 := rfl
  obtain ⟨v25, rec25, henc, hlen, hrec, hwlen, hfr, hparse⟩ :=
    encode_and_record_total_gen platform (N := 116#usize) (by rw [h116]; omega)
      25#u8 4#u8 3712#usize (by change 14 ≤ 25; omega) (by rw [h3712, h116])
      (row_shape_25_s7 platform) a1 (by simpa [h116] using ha1)
  have htag4 : sourceByte 4#u8 = (4 : Fin 256) := rfl
  exact ⟨v25, rec25, henc, by simpa [h3712] using hlen, hrec,
    by rw [h3712] at hwlen; omega, by simpa [htag4] using hfr, hparse⟩

theorem encode_and_record_total_26 (platform : I1.PlatformWord64)
    (endpoint : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (hend : ∀ i < 29, ∃ q, PVQM31.CanonQM31 q ∧
      endpoint.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO }) :
    ∃ v26 rec26,
      r1_wire.encode_value_slice (Array.to_slice endpoint) = ok v26 ∧
      v26.val.length = 928 ∧
      r1_wire.record 26#u8 (alloc.vec.Vec.deref v26) = ok (.Ok rec26) ∧
      rec26.val.length = 933 ∧
      (alloc.vec.Vec.deref rec26).val.map sourceByte = framed4 5 (v26.val.map sourceByte) ∧
      r1_wire.parse_record 26#u8 (alloc.vec.Vec.deref rec26) =
        ok (.Ok (alloc.vec.Vec.deref v26)) := by
  have h29 : (29#usize).val = 29 := rfl
  have h928 : (928#usize).val = 928 := rfl
  obtain ⟨v26, rec26, henc, hlen, hrec, hwlen, hfr, hparse⟩ :=
    encode_and_record_total_gen platform (N := 29#usize) (by rw [h29]; omega)
      26#u8 5#u8 928#usize (by change 14 ≤ 26; omega) (by rw [h928, h29])
      row_shape_26_s7 endpoint (by simpa [h29] using hend)
  have htag5 : sourceByte 5#u8 = (5 : Fin 256) := rfl
  exact ⟨v26, rec26, henc, by simpa [h928] using hlen, hrec,
    by rw [h928] at hwlen; omega, by simpa [htag5] using hfr, hparse⟩

/-! ## 5. `s57Arith4` Record Payload Agreement for Rows 25 & 26 on THIS Run's `pointF` & `scp25` -/

private theorem wideExactToQ4_c0_zero (q : aspis_core.field.QM31) :
    wideExactToQ4 { c0 := q, c1 := aspis_core.field.QM31.ZERO } = qm31ToQ4 q := by
  funext i
  fin_cases i <;> rfl

private theorem array_wide_exact_reconstruct_eq (_platform : I1.PlatformWord64)
    {N : Usize} {n : Nat} (hN : N.val = n)
    (arr : Array aspis_core.field.wide_exact.WideExact N)
    (harr : ∀ i < n, ∃ q, PVQM31.CanonQM31 q ∧
      arr.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO })
    (v : Fin n → Q4)
    (hv : ∀ i : Fin n, v i = wideExactToQ4 (arr.val[i.val]!))
    (hp : ((List.finRange n).map fun i =>
      open Classical in
      if h : ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i)) = ok w then
        Classical.choose h
      else aspis_core.field.wide_exact.WideExact.ZERO).length = N.val) :
    (Array.from ((List.finRange n).map fun i =>
      open Classical in
      if h : ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i)) = ok w then
        Classical.choose h
      else aspis_core.field.wide_exact.WideExact.ZERO) hp :
        Array aspis_core.field.wide_exact.WideExact N) = arr := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [Array.from_val, arr.property, hN]
  · intro i hi1 hi2
    have hin : i < n := by simpa [arr.property, hN] using hi2
    have hval := Array.from_val ((List.finRange n).map fun i =>
      open Classical in
      if h : ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i)) = ok w then
        Classical.choose h
      else aspis_core.field.wide_exact.WideExact.ZERO) hp
    have hfin : ∀ h' : i < (List.finRange n).length, (List.finRange n)[i]'h' = ⟨i, hin⟩ :=
      fun _ => by ext; simp
    simp only [hval, List.getElem_map]
    obtain ⟨q, cq, hcell⟩ := harr i hin
    have hvi : v ⟨i, hin⟩ = qm31ToQ4 q := by
      rw [hv ⟨i, hin⟩, hcell, wideExactToQ4_c0_zero]
    have hq_rt : q4ToQM31 (v ⟨i, hin⟩) = q := by
      rw [hvi, q4ToQM31_qm31ToQ4_of_canon cq]
    have hfrom : aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v ⟨i, hin⟩)) =
        ok { c0 := q, c1 := aspis_core.field.QM31.ZERO } := by
      rw [hq_rt]; exact Pin3Con.wide_exact_from_qm31_canon q cq
    rw [← getElem!_pos arr.val i hi2, hcell]
    exact dite_choose_eq (f := id)
      (by rw [hfin]; exact hfrom)
      (fun x hx => by rw [hfin] at hx; exact Result.ok_injective (hx.symm.trans hfrom))

theorem s57Arith4_claims_payload_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (alpha : List Q4) (pointF : Array aspis_core.field.QM31 10#usize)
    (hpt : q4ListToArray10 alpha = pointF)
    (val39 : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (q4 q5 : aspis_core.field.QM31)
    (extras : Array aspis_core.field.QM31 29#usize)
    (a1 : Array aspis_core.field.wide_exact.WideExact 116#usize)
    (v25 : alloc.vec.Vec U8)
    (hpc : host_semantic.point_claims columns pointF = ok (.Ok val39))
    (hq4 : Array.index_usize pointF 8#usize = ok q4)
    (hq5 : Array.index_usize pointF 9#usize = ok q5)
    (hextras : host_semantic.column_extras columns .S2 q4 q5 = ok extras)
    (ha1 : host_semantic.before_z0_values val39 extras = ok a1)
    (ha1_canon : ∀ i < 116, ∃ q, PVQM31.CanonQM31 q ∧
      a1.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO })
    (hv25 : r1_wire.encode_value_slice (Array.to_slice a1) = ok v25)
    (hv25_len : v25.val.length = 3712) :
    let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
    let cols4 := (columns, dc, c, eta)
    (a4.encodeClaims (a4.claimsRecord cols4 alpha)).1 = v25.val.map sourceByte := by
  intro a4 cols4
  have h116 : (116#usize).val = 116 := rfl
  let rClaims : Result (Array aspis_core.field.wide_exact.WideExact 116#usize) := do
    let r1 ← host_semantic.point_claims columns pointF
    match r1 with
    | .Err _ => fail .panic
    | .Ok v39 =>
      let q4' ← Array.index_usize pointF 8#usize
      let q5' ← Array.index_usize pointF 9#usize
      let ex' ← host_semantic.column_extras columns .S2 q4' q5'
      host_semantic.before_z0_values v39 ex'
  have hrClaims_ok : rClaims = ok a1 := by
    simp only [rClaims, hpc, hq4, hq5, hextras, ha1, bind_tc_eq, bind_ok]
  have hrec_eq : ∀ i : Fin 116, a4.claimsRecord cols4 alpha i = wideExactToQ4 (a1.val[i.val]!) := by
    intro i
    change ((s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).claimsRecord
      (columns, dc, c, eta) alpha) i = _
    unfold s57Arith4
    simp only []
    exact congrFun (dite_choose_eq
      (f := fun arr : Array aspis_core.field.wide_exact.WideExact 116#usize =>
        fun j : Fin 116 => wideExactToQ4 (arr.val[j.val]!))
      (by rw [hpt]; exact hrClaims_ok)
      (fun x hx => by rw [hpt] at hx; exact Result.ok_injective (hx.symm.trans hrClaims_ok))) i
  set v := a4.claimsRecord cols4 alpha
  have harr_eq : ∀ hp,
      (Array.from ((List.finRange 116).map fun i =>
        open Classical in
        if h : ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i)) = ok w then
          Classical.choose h
        else aspis_core.field.wide_exact.WideExact.ZERO) hp :
          Array aspis_core.field.wide_exact.WideExact 116#usize) = a1 :=
    fun hp => array_wide_exact_reconstruct_eq platform h116 a1 ha1_canon v hrec_eq hp
  change ((s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).encodeClaims v).1 =
    v25.val.map sourceByte
  unfold s57Arith4
  simp only []
  exact dite_subtype_choose_val_eq (f := fun bs : alloc.vec.Vec U8 => bs.val.map sourceByte)
    ⟨by rw [harr_eq]; exact hv25, hv25_len⟩
    (fun x hx => by have h1 := hx.1; rw [harr_eq] at h1; exact Result.ok_injective (h1.symm.trans hv25))

theorem s57Arith4_endpoint_payload_eq (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (scp25 : aspis_core.circle.SecureCirclePoint) (z0 : Circle4)
    (hscp25 : scpEqCircle4 scp25 z0)
    (endpoint : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (v26 : alloc.vec.Vec U8)
    (hend : host_semantic.endpoint_values columns .S2 { x := scp25.x, y := scp25.y } = ok endpoint)
    (hend_canon : ∀ i < 29, ∃ q, PVQM31.CanonQM31 q ∧
      endpoint.val[i]! = { c0 := q, c1 := aspis_core.field.QM31.ZERO })
    (hv26 : r1_wire.encode_value_slice (Array.to_slice endpoint) = ok v26)
    (hv26_len : v26.val.length = 928) :
    let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
    let cols4 := (columns, dc, c, eta)
    (a4.encodeEndpoint (a4.endpointRecord cols4 z0)).1 = v26.val.map sourceByte := by
  intro a4 cols4
  have h29 : (29#usize).val = 29 := rfl
  have hpt_eq : ({ x := q4ToQM31 z0.1, y := q4ToQM31 z0.2 } :
      aspis_core.r0.domain.Point aspis_core.field.QM31) = { x := scp25.x, y := scp25.y } := by
    rw [q4ToQM31_of_qm31EqQ4 (canon_of_qm31EqQ4 hscp25.1) hscp25.1,
        q4ToQM31_of_qm31EqQ4 (canon_of_qm31EqQ4 hscp25.2) hscp25.2]
  have hend_model : host_semantic.endpoint_values columns .S2
      { x := q4ToQM31 z0.1, y := q4ToQM31 z0.2 } = ok endpoint := by
    rw [hpt_eq]; exact hend
  have hrec_eq : ∀ i : Fin 29, a4.endpointRecord cols4 z0 i =
      wideExactToQ4 (endpoint.val[i.val]!) := by
    intro i
    change ((s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).endpointRecord
      (columns, dc, c, eta) z0) i = _
    unfold s57Arith4
    simp only []
    exact congrFun (dite_choose_eq
      (f := fun arr : Array aspis_core.field.wide_exact.WideExact 29#usize =>
        fun j : Fin 29 => wideExactToQ4 (arr.val[j.val]!))
      hend_model
      (fun x hx => Result.ok_injective (hx.symm.trans hend_model))) i
  set v := a4.endpointRecord cols4 z0
  have harr_eq : ∀ hp,
      (Array.from ((List.finRange 29).map fun i =>
        open Classical in
        if h : ∃ w, aspis_core.field.wide_exact.WideExact.from_qm31 (q4ToQM31 (v i)) = ok w then
          Classical.choose h
        else aspis_core.field.wide_exact.WideExact.ZERO) hp :
          Array aspis_core.field.wide_exact.WideExact 29#usize) = endpoint :=
    fun hp => array_wide_exact_reconstruct_eq platform h29 endpoint hend_canon v hrec_eq hp
  change ((s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr).encodeEndpoint v).1 =
    v26.val.map sourceByte
  unfold s57Arith4
  simp only []
  exact dite_subtype_choose_val_eq (f := fun bs : alloc.vec.Vec U8 => bs.val.map sourceByte)
    ⟨by rw [harr_eq]; exact hv26, hv26_len⟩
    (fun x hx => by have h1 := hx.1; rw [harr_eq] at h1; exact Result.ok_injective (h1.symm.trans hv26))

#print axioms eval_message_qm31_total_canon
#print axioms column_extras_total_canon
#print axioms before_z0_values_total_canon
#print axioms endpoint_values_total_canon
#print axioms encode_and_record_total_25
#print axioms encode_and_record_total_26
#print axioms s57Arith4_claims_payload_eq
#print axioms s57Arith4_endpoint_payload_eq

end PTOP.R2L.S7
end
