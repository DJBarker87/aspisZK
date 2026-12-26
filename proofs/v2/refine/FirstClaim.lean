import AbsorbedMatch

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP Polynomial
set_option maxRecDepth 4096
local notation "m" => Record.excluded

private def DenseValue (s : DenseDot) (n : ℕ) (v : F) : Prop :=
  (∀ i < 5, (limb s.sums i).val ≤ n * Refine.cap) ∧
  eval5 (limb s.sums 0).val (limb s.sums 1).val (limb s.sums 2).val
    (limb s.sums 3).val (limb s.sums 4).val = v

private theorem dense_initial :
    ∃ s, DenseDot.new = Result.ok s ∧ DenseValue s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0
    simp [eval5]

private theorem dense_push {s : DenseDot} {n : ℕ} {v : F} (hs : DenseValue s n v)
    (room : (n + 1) * Refine.cap < 18446744073709551616)
    {x y : Quintic} (cx : CanonF x) (cy : CanonF y) :
    ∃ t, DenseDot.push s x y = Result.ok t ∧ DenseValue t (n + 1) (v + absF x * absF y) := by
  obtain ⟨r, er, a, b, c, d, e, ha, hb, hc, hd, he, val⟩ := raw_product x y cx cy
  let s0 := limb s.sums 0; let s1 := limb s.sums 1; let s2 := limb s.sums 2
  let s3 := limb s.sums 3; let s4 := limb s.sums 4
  let w0 := U64.wrapping_add s0 (limb r 0)
  let w1 := U64.wrapping_add s1 (limb r 1)
  let w2 := U64.wrapping_add s2 (limb r 2)
  let w3 := U64.wrapping_add s3 (limb r 3)
  let w4 := U64.wrapping_add s4 (limb r 4)
  have heta : s.sums = five s0 s1 s2 s3 s4 := (expand_five s.sums).symm
  have hrun : DenseDot.push s x y = Result.ok ⟨five w0 w1 w2 w3 w4⟩ := by
    simp only [DenseDot.push, er, bind_ok, bind_lift, idx0, idx1, idx2, idx3, idx4]
    rw [heta]
    simp [five, Array.update, Array.make, limb, s0, s1, s2, s3, s4, w0, w1, w2, w3, w4]
  have fits {i : ℕ} {z : M} (hi : i < 5) (h : Fits (limb r i) Refine.cap z) :
      Fits (U64.wrapping_add (limb s.sums i) (limb r i)) ((n + 1) * Refine.cap)
        ((limb s.sums i).val + z) := by
    rw [Nat.succ_mul] at room ⊢
    exact sum_fit ⟨hs.1 i hi, rfl⟩ h room
  have f0 := fits (by decide) ha
  have f1 := fits (by decide) hb
  have f2 := fits (by decide) hc
  have f3 := fits (by decide) hd
  have f4 := fits (by decide) he
  refine ⟨⟨five w0 w1 w2 w3 w4⟩, hrun, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact f0.1
    · exact f1.1
    · exact f2.1
    · exact f3.1
    · exact f4.1
  · change eval5 w0.val w1.val w2.val w3.val w4.val = v + absF x * absF y
    rw [f0.2, f1.2, f2.2, f3.2, f4.2, eval5_add, val, hs.2]

private theorem array30_get {α : Type} (a : Array α 30#usize) (j : Usize) (hj : j.val < 30) :
    ∃ x, Array.index_usize a j = Result.ok x ∧ a.val[j.val]? = some x := by
  have hlt : j.val < a.val.length := by rw [a.property]; exact hj
  refine ⟨a.val[j.val], ?_, List.getElem?_eq_getElem hlt⟩
  simp [Array.index_usize, List.getElem?_eq_getElem hlt]

theorem batch_loop1_run (g : BatchValues) (h : Columns)
    (cg : ∀ i < 30, ∃ z, g.val[i]? = some z ∧ CanonG z)
    (ch : ∀ i < 30, ∃ q, h.val[i]? = some q ∧ CanonF q)
    (gF : ℕ → F) (hF : ℕ → F)
    (hgF : ∀ i < 30, ∀ z, g.val[i]? = some z → absF z.lo = gF i)
    (hhF : ∀ i < 30, ∀ q, h.val[i]? = some q → absF q = hF i)
    (dot : DenseDot) (j : Usize) (lo : 1 ≤ j.val) (le : j.val ≤ 30) (v : F)
    (pre : DenseValue dot (j.val - 1) v) :
    ∃ dot', batch_parts_and_horner_g_commuted_loop1 g h dot j = Result.ok dot' ∧
      DenseValue dot' 29 (v + ∑ k ∈ Finset.range (30 - j.val), gF (j.val + k) * hF (j.val + k)) := by
  generalize e : 30 - j.val = n
  induction n generalizing dot j v with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨dot, ?_, ?_⟩
    · rw [batch_parts_and_horner_g_commuted_loop1, loop]
      simp only [batch_parts_and_horner_g_commuted_loop1.body, COLS,
        show ¬j < 30#usize from Nat.not_lt.mpr stop.ge, ↓reduceIte, bind_ok]
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have h29 : j.val - 1 = 29 := by omega
      exact h29 ▸ pre
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨gv, egv, cgv⟩ := cg j.val lt
    obtain ⟨qv, eqv, cqv⟩ := ch j.val lt
    have ig : Array.index_usize g j = Result.ok gv := by simp [Array.index_usize, egv]
    have ih' : Array.index_usize h j = Result.ok qv := by simp [Array.index_usize, eqv]
    have room : (j.val - 1 + 1) * Refine.cap < 18446744073709551616 := by unfold Refine.cap; omega
    obtain ⟨dot1, edot1, hdot1⟩ := dense_push pre room cgv.1 cqv
    have hstep : batch_parts_and_horner_g_commuted_loop1.body g h dot j =
        Result.ok (.cont (dot1, inc j)) := by
      simp only [batch_parts_and_horner_g_commuted_loop1.body, COLS,
        show j < 30#usize from lt, ↓reduceIte, ig, ih', edot1, bind_lift, bind_ok, inc]
    have hnext : (inc j).val = j.val + 1 := next_val j 30#usize lt
    have hdot1' : DenseValue dot1 ((inc j).val - 1) (v + gF j.val * hF j.val) := by
      rw [hnext, Nat.add_sub_cancel, ← hgF j.val lt gv egv, ← hhF j.val lt qv eqv]
      exact (show j.val - 1 + 1 = j.val by omega) ▸ hdot1
    obtain ⟨dot', edot', hdot'⟩ := ih dot1 (inc j) (by omega) (by omega)
      (v + gF j.val * hF j.val) hdot1' (by omega)
    refine ⟨dot', ?_, ?_⟩
    · rw [batch_parts_and_horner_g_commuted_loop1, loop]
      simp only [hstep, bind_ok]
      exact edot'
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum : ∑ k ∈ Finset.range n, gF ((inc j).val + k) * hF ((inc j).val + k) =
          ∑ k ∈ Finset.range n, gF (j.val + (k + 1)) * hF (j.val + (k + 1)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hnext, Nat.add_assoc, Nat.add_comm 1 k]
      rw [hsum] at hdot'
      have heq : v + gF j.val * hF j.val +
          ∑ k ∈ Finset.range n, gF (j.val + (k + 1)) * hF (j.val + (k + 1)) =
          v + (∑ k ∈ Finset.range n, gF (j.val + (k + 1)) * hF (j.val + (k + 1)) +
            gF j.val * hF j.val) := by ring
      exact heq ▸ hdot'

theorem batch_loop2_run (g : BatchValues) (h : Columns)
    (cg : ∀ i < 30, ∃ z, g.val[i]? = some z ∧ CanonG z)
    (ch : ∀ i < 30, ∃ q, h.val[i]? = some q ∧ CanonF q)
    (gF : ℕ → F) (hF : ℕ → F)
    (hgF : ∀ i < 30, ∀ z, g.val[i]? = some z → absF z.hi = gF i)
    (hhF : ∀ i < 30, ∀ q, h.val[i]? = some q → absF q = hF i)
    (dot : DenseDot) (j : Usize) (lo : 1 ≤ j.val) (le : j.val ≤ 30) (v : F)
    (pre : DenseValue dot (j.val - 1) v) :
    ∃ dot', batch_parts_and_horner_g_commuted_loop2 g h dot j = Result.ok dot' ∧
      DenseValue dot' 29 (v + ∑ k ∈ Finset.range (30 - j.val), gF (j.val + k) * hF (j.val + k)) := by
  generalize e : 30 - j.val = n
  induction n generalizing dot j v with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨dot, ?_, ?_⟩
    · rw [batch_parts_and_horner_g_commuted_loop2, loop]
      simp only [batch_parts_and_horner_g_commuted_loop2.body, COLS,
        show ¬j < 30#usize from Nat.not_lt.mpr stop.ge, ↓reduceIte, bind_ok]
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have h29 : j.val - 1 = 29 := by omega
      exact h29 ▸ pre
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨gv, egv, cgv⟩ := cg j.val lt
    obtain ⟨qv, eqv, cqv⟩ := ch j.val lt
    have ig : Array.index_usize g j = Result.ok gv := by simp [Array.index_usize, egv]
    have ih' : Array.index_usize h j = Result.ok qv := by simp [Array.index_usize, eqv]
    have room : (j.val - 1 + 1) * Refine.cap < 18446744073709551616 := by unfold Refine.cap; omega
    obtain ⟨dot1, edot1, hdot1⟩ := dense_push pre room cgv.2 cqv
    have hstep : batch_parts_and_horner_g_commuted_loop2.body g h dot j =
        Result.ok (.cont (dot1, inc j)) := by
      simp only [batch_parts_and_horner_g_commuted_loop2.body, COLS,
        show j < 30#usize from lt, ↓reduceIte, ig, ih', edot1, bind_lift, bind_ok, inc]
    have hnext : (inc j).val = j.val + 1 := next_val j 30#usize lt
    have hdot1' : DenseValue dot1 ((inc j).val - 1) (v + gF j.val * hF j.val) := by
      rw [hnext, Nat.add_sub_cancel, ← hgF j.val lt gv egv, ← hhF j.val lt qv eqv]
      exact (show j.val - 1 + 1 = j.val by omega) ▸ hdot1
    obtain ⟨dot', edot', hdot'⟩ := ih dot1 (inc j) (by omega) (by omega)
      (v + gF j.val * hF j.val) hdot1' (by omega)
    refine ⟨dot', ?_, ?_⟩
    · rw [batch_parts_and_horner_g_commuted_loop2, loop]
      simp only [hstep, bind_ok]
      exact edot'
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum : ∑ k ∈ Finset.range n, gF ((inc j).val + k) * hF ((inc j).val + k) =
          ∑ k ∈ Finset.range n, gF (j.val + (k + 1)) * hF (j.val + (k + 1)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hnext, Nat.add_assoc, Nat.add_comm 1 k]
      rw [hsum] at hdot'
      have heq : v + gF j.val * hF j.val +
          ∑ k ∈ Finset.range n, gF (j.val + (k + 1)) * hF (j.val + (k + 1)) =
          v + (∑ k ∈ Finset.range n, gF (j.val + (k + 1)) * hF (j.val + (k + 1)) +
            gF j.val * hF j.val) := by ring
      exact heq ▸ hdot'

theorem batch_parts_value {data ood : Slice U8} {values : alloc.vec.Vec Quintic}
    {g : BatchValues} {inactive : Decic} {k : Quintic} {z : Decic}
    (decoded : Decoded data 120 values) (good : wordsOK (bytes ood.val) 1800)
    (cg : ∀ a ∈ g.val, CanonG a) (ck : CanonF k) (ci : CanonG inactive)
    (gVal : Fin 29 → G)
    (hgVal : ∀ j : Fin 29, ∃ gv, g.val[j.val + 1]? = some gv ∧ CanonG gv ∧ gVal j = absG gv)
    (run : batch_parts_and_horner_g_commuted g (alloc.vec.Vec.deref values) ood inactive k =
      Result.ok z) :
    absG z = absG inactive +
      algebraMap F G (absF k) *
        (algebraMap F G (columnValue (bytes data.val) (bytes ood.val) (absF k) 0) +
          ∑ j : Fin 29, gVal j *
            algebraMap F G (columnValue (bytes data.val) (bytes ood.val) (absF k) (j.val + 1))) := by
  obtain ⟨b, eb, bval, hb⟩ := build_multiplier k ck
  obtain ⟨out, eout, cols⟩ := columns_run decoded good hb (Array.repeat 30#usize Quintic.ZERO)
    0#usize (by decide) (by simp [ColumnsOK])
  rw [bval] at cols
  obtain ⟨dot0, edot0, hdot0⟩ := dense_initial
  have cg_idx : ∀ i < 30, ∃ gv, g.val[i]? = some gv ∧ CanonG gv := by
    intro i hi
    have hlt : i < g.val.length := by rw [g.property]; exact hi
    exact ⟨g.val[i], List.getElem?_eq_getElem hlt, cg _ (List.getElem_mem hlt)⟩
  have ch_idx : ∀ i < 30, ∃ q, out.val[i]? = some q ∧ CanonF q := by
    intro i hi
    obtain ⟨q, eq, cq, _⟩ := cols i hi
    exact ⟨q, eq, cq⟩
  let gLo : ℕ → F := fun i => (g.val[i]?.map fun x => absF x.lo).getD 0
  let gHi : ℕ → F := fun i => (g.val[i]?.map fun x => absF x.hi).getD 0
  let hVal : ℕ → F := fun i => columnValue (bytes data.val) (bytes ood.val) (absF k) i
  have hgLo : ∀ i < 30, ∀ gv, g.val[i]? = some gv → absF gv.lo = gLo i := by
    intro i _ gv hgv; simp [gLo, hgv]
  have hgHi : ∀ i < 30, ∀ gv, g.val[i]? = some gv → absF gv.hi = gHi i := by
    intro i _ gv hgv; simp [gHi, hgv]
  have hhVal : ∀ i < 30, ∀ q, out.val[i]? = some q → absF q = hVal i := by
    intro i hi q hq
    obtain ⟨q', eq', _, rq'⟩ := cols i hi
    rw [hq, Option.some.injEq] at eq'
    exact eq' ▸ rq'
  obtain ⟨dotLo, edotLo, hdotLo⟩ := batch_loop1_run g out cg_idx ch_idx gLo hVal hgLo hhVal
    dot0 1#usize (by decide) (by decide) 0 hdot0
  obtain ⟨qLo, eqLo, cqLo, rqLo⟩ := dense_finish dotLo
  obtain ⟨h0, eh0, ch0, rh0⟩ := cols 0 (by decide)
  have ih0 : Array.index_usize out 0#usize = Result.ok h0 := by
    rw [List.getElem?_eq_getElem (by rw [out.property]; decide), Option.some.injEq] at eh0
    simp [Array.index_usize, eh0]
  obtain ⟨lo, elo, clo, rlo⟩ := f_add qLo h0 cqLo ch0
  obtain ⟨dotHi, edotHi, hdotHi⟩ := batch_loop2_run g out cg_idx ch_idx gHi hVal hgHi hhVal
    dot0 1#usize (by decide) (by decide) 0 hdot0
  obtain ⟨hi, ehi, chi, rhi⟩ := dense_finish dotHi
  obtain ⟨u, eu, _, ru⟩ := g_scale_add ⟨lo, hi⟩ inactive k ⟨clo, chi⟩ ci ck
  simp only [batch_parts_and_horner_g_commuted, eb, eout, edot0, edotLo, eqLo, ih0, elo,
    edotHi, ehi, Decic.new, eu, bind_ok] at run
  rw [Result.ok.injEq] at run
  subst z
  have hlo_val : absF qLo = ∑ j : Fin 29, gLo (j.val + 1) * hVal (j.val + 1) := by
    rw [rqLo]
    have hv := hdotLo.2
    rw [zero_add] at hv
    rw [Fin.sum_univ_eq_sum_range (fun idx => gLo (idx + 1) * hVal (idx + 1)) 29]
    refine hv.trans ?_
    apply Finset.sum_congr rfl
    intro idx _
    rw [UScalar.ofNatCore_val_eq, Nat.add_comm 1 idx]
  have hhi_val : absF hi = ∑ j : Fin 29, gHi (j.val + 1) * hVal (j.val + 1) := by
    rw [rhi]
    have hv := hdotHi.2
    rw [zero_add] at hv
    rw [Fin.sum_univ_eq_sum_range (fun idx => gHi (idx + 1) * hVal (idx + 1)) 29]
    refine hv.trans ?_
    apply Finset.sum_congr rfl
    intro idx _
    rw [UScalar.ofNatCore_val_eq, Nat.add_comm 1 idx]
  have hpair : absG ⟨lo, hi⟩ = algebraMap F G (hVal 0) +
      ∑ j : Fin 29, gVal j * algebraMap F G (hVal (j.val + 1)) := by
    rw [absG, rlo, hlo_val, hhi_val, rh0]
    simp only [map_add, map_sum, map_mul, Finset.mul_sum]
    have hsplit : ∑ j : Fin 29, gVal j * algebraMap F G (hVal (j.val + 1)) =
        (∑ j : Fin 29, algebraMap F G (gLo (j.val + 1)) * algebraMap F G (hVal (j.val + 1))) +
        ∑ j : Fin 29, AdjoinRoot.root (quadratic F) *
          (algebraMap F G (gHi (j.val + 1)) * algebraMap F G (hVal (j.val + 1))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨gv, hgv, _, hv⟩ := hgVal j
      rw [hv, absG, ← hgLo (j.val + 1) (by omega) gv hgv, ← hgHi (j.val + 1) (by omega) gv hgv]
      ring
    rw [hsplit]
    ring
  rw [ru, hpair]
  ring

theorem columnValue_eq_sum (data ood : Bytes) (t : F) (col : Fin 30) :
    columnValue data ood t col.val = ∑ r : Fin 7, readAnswers data ood r col * t ^ r.val := by
  rw [columnValue, Fin.sum_univ_seven]
  simp only [readAnswers, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 by rfl, show (4 : Fin 7).val = 4 by rfl,
    show (5 : Fin 7).val = 5 by rfl, show (6 : Fin 7).val = 6 by rfl]
  norm_num
  ring

theorem firstClaim_eq_commuted {D : Geometry M F G} (hEmb : D.e = algebraMap F G)
    (a : Packet D) :
    firstClaim D a = readG (a.body .kappa 0) 0 +
      algebraMap F G (a.w .kappa) *
        (algebraMap F G (columnValue (a.body .ood 0) (a.body .affineBatch 0) (a.w .kappa) 0) +
          ∑ j : Fin 29, (a.w .affineBatch : Coeff G) j *
            algebraMap F G (columnValue (a.body .ood 0) (a.body .affineBatch 0) (a.w .kappa) (j.val + 1))) := by
  let x := a.body .ood 0
  let y := a.body .affineBatch 0
  let t : F := a.w .kappa
  let g : Coeff G := a.w .affineBatch
  have hcomb : firstClaim D a = readG (a.body .kappa 0) 0 +
      ∑ i : Fin 7, batch g (fun col => algebraMap F G (readAnswers x y i col)) *
        (algebraMap F G t) ^ (i.val + 1) := by
    simp [firstClaim, combined, hEmb, ofFn_eq_sum_monomial, eval_monomial, Fin.sum_univ_succ,
      x, y, t, g]
  rw [hcomb]
  have hcol0 : algebraMap F G (columnValue x y t 0) =
      ∑ i : Fin 7, algebraMap F G (readAnswers x y i 0) * (algebraMap F G t) ^ i.val := by
    rw [show (0 : ℕ) = (0 : Fin 30).val from rfl, columnValue_eq_sum x y t 0, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow]
  have hcolj (j : Fin 29) : algebraMap F G (columnValue x y t (j.val + 1)) =
      ∑ i : Fin 7, algebraMap F G (readAnswers x y i j.succ) * (algebraMap F G t) ^ i.val := by
    rw [show j.val + 1 = j.succ.val from rfl, columnValue_eq_sum x y t j.succ, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow]
  have hinner : ∑ i : Fin 7, batch g (fun col => algebraMap F G (readAnswers x y i col)) *
        (algebraMap F G t) ^ (i.val + 1) =
      algebraMap F G t *
        (algebraMap F G (columnValue x y t 0) +
          ∑ j : Fin 29, g j * algebraMap F G (columnValue x y t (j.val + 1))) := by
    rw [hcol0]
    simp_rw [hcolj, batch, smul_eq_mul, add_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : ∑ i : Fin 7, algebraMap F G (readAnswers x y i 0) * (algebraMap F G t) ^ (i.val + 1) =
        ∑ i : Fin 7, algebraMap F G t * (algebraMap F G (readAnswers x y i 0) * (algebraMap F G t) ^ i.val) := by
      apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
    have h2 : ∑ j : Fin 29, ∑ i : Fin 7,
          g j * algebraMap F G (readAnswers x y i j.succ) * (algebraMap F G t) ^ (i.val + 1) =
        ∑ j : Fin 29, ∑ i : Fin 7,
          algebraMap F G t * (g j * (algebraMap F G (readAnswers x y i j.succ) * (algebraMap F G t) ^ i.val)) := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      rw [pow_succ]; ring
    rw [h1, h2]
    simp_rw [← Finset.mul_sum]
    rw [← mul_add]
  rw [hinner]

set_option maxRecDepth 4096 in
theorem prepared_claim_value {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {slices : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {g g' : BatchValues} {p : PreparedF5W24} {ks : List Bytes}
    (valid : wireChecks (bytes b.val)) (ck : CanonF p.kappa) (cg : ∀ a ∈ g'.val, CanonG a)
    (gVal : Fin 29 → G)
    (hgVal : ∀ j : Fin 29, ∃ gv, g'.val[j.val + 1]? = some gv ∧ CanonG gv ∧ gVal j = absG gv)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g)
      (.Ok p, g') ks) :
    absG p.claim = readG (slice (bytes b.val) 9840 40) 0 +
      algebraMap F G (absF p.kappa) *
        (algebraMap F G (columnValue (pieces (bytes b.val) [] 27 2400)
            (slice (bytes b.val) 8040 1800) (absF p.kappa) 0) +
          ∑ j : Fin 29, gVal j *
            algebraMap F G (columnValue (pieces (bytes b.val) [] 27 2400)
              (slice (bytes b.val) 8040 1800) (absF p.kappa) (j.val + 1))) := by
  have len := valid.1.1
  rw [bytes_length] at len
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [Observed.PreparedF5W24_from_proof_with_slices, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, _, er, run, _⟩ := (returns_bind h).mp run
  rcases state with ⟨a, vals, last⟩ | err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
  obtain ⟨tail, et, run⟩ := (returns_local h).mp run
  have window := semantic_window h b sem tail s len es et a vals last _
    (state_rows H h pub slices sem s a vals last _ ⟨er, rfl⟩)
  obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z, seed⟩
  · simp [returns_pure] at run
  iterate 6 obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨ood, eo, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨encoded, eenc, run⟩ := (returns_local h).mp run
  obtain ⟨inactive, ei, run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨first, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨second, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨final, _, run⟩ := (returns_local h).mp run
  obtain ⟨st, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨batch, t₁⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨data, _, run⟩ := (returns_local h).mp run
  obtain ⟨⟨k, t₂⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨u, t₃⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨v, t₄⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨q, t₅⟩, _, _, run, _⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨⟨rho, t₆⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, batchRun, run⟩ := (returns_local h).mp run
    obtain ⟨eq, _⟩ := returns_pure.mp run
    cases eq
    obtain ⟨_, _, data27, _, _, _, _, decoded, hdata27⟩ := window
    obtain ⟨r_opt, er_opt, hmap, hcan⟩ := g_decode option_laws encoded
    rw [ei, Result.ok.injEq] at er_opt
    have hci : CanonG d := hcan d er_opt.symm
    have hval_d : absG d = readG (bytes encoded.val) 0 := by
      rw [← er_opt] at hmap
      simp only [Option.map_some] at hmap
      split_ifs at hmap
      exact Option.some.inj hmap
    have hb_ood : bytes ood.val = slice (bytes b.val) 8040 1800 := by
      obtain ⟨s0, es0, _, hbytes0⟩ := region b 8040#usize 9840#usize 1800 (by decide) (by simp; omega)
      rw [eo, Result.ok.injEq] at es0
      exact es0 ▸ hbytes0
    have hb_enc : bytes encoded.val = slice (bytes b.val) 9840 40 := by
      obtain ⟨s1, es1, _, hbytes1⟩ := region b 9840#usize 9880#usize 40 (by decide) (by simp; omega)
      rw [eenc, Result.ok.injEq] at es1
      exact es1 ▸ hbytes1
    have hval := batch_parts_value decoded (ood_canonical valid eo) cg ck hci gVal hgVal batchRun
    rw [hval, hval_d, hb_enc, hb_ood, (hdata27 []).1]

theorem source_fold_inputs {D : Geometry M F G} (hEmb : D.e = algebraMap F G)
    {H : Bytes → Block} (h : SHA H) {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {b : Slice U8} {s : SolanaDigest}
    {ks : List Bytes} {r : Values} {data : Bytes} {stops : Stops} {z : Digest}
    {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (src : Source H pub o b s ks r)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes)
    (coins : SourceCoins D H b s ks r log success leaves) :
    FoldInputs D (packet D (Refine.history (pin3H H) (pin3Ks ks))
      (Online.attempt basisF D (v2Packing D)
        (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)) r := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let att := Online.attempt basisF D (v2Packing D) t log success leaves
  let a := packet D t att
  refine ⟨?_, coins.fold₀, coins.fold₁⟩
  rw [firstClaim_eq_commuted hEmb a]
  obtain ⟨pre, mid, _, prep, _, _⟩ := src.phases
  have hval := prepared_claim_value h src.wire src.coins.1 src.coins.2.2.2
    (fun j : Fin 29 => (a.w .affineBatch : Coeff G) j) coins.affine prep
  have hb27 : a.body .ood 0 = pieces (bytes b.val) [] 27 2400 := by
    have h1 := boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok 27
      [3] 2400 (by decide) rfl (by decide)
    change bodies t (script log) .ood 0 = pieces (Pin3Wire.swapMagic (bytes b.val)) r.claims 27 2400 at h1
    rw [show a.body .ood 0 = bodies t (script log) .ood 0 from rfl, h1, Pin3Wire.pieces_swapMagic]
    rfl
  have hb30 : a.body .affineBatch 0 = slice (bytes b.val) 8040 1800 :=
    (boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok 30
      [] 1800 (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have hb31 : a.body .kappa 0 = slice (bytes b.val) 9840 40 :=
    (boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok 31
      [] 40 (by decide) rfl (by decide)).trans (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have hkap : a.w .kappa = absF r.p.kappa := coins.kappa
  rw [hb27, hb30, hb31, hkap, hval]

#print axioms batch_loop1_run
#print axioms batch_loop2_run
#print axioms batch_parts_value
#print axioms columnValue_eq_sum
#print axioms firstClaim_eq_commuted
#print axioms prepared_claim_value
#print axioms source_fold_inputs
end
end V2.Refine.OnlineProof
