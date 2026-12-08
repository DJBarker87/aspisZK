import PlatformWord
import R2LX8WeightsMaterialize

/-!
# Stage 8 `prover.round`, `prover.fold`, and `BinaryTree.root` Totality

Proves totality and output-length invariants for:
- Exits #11 (`hc0`) & #20 (`hc1`): `prover.round q w` (for `q.val.length = w.val.length ≤ 1024`)
- Exits #13 (`hq1`), #14 (`hw1`), #22 (`hfinal`): `prover.fold q alpha dual` (`out.len = q.len / 4`)
- Exit #19 (`hroot`): `multiproof.BinaryTree.root tree` (when `tree.levels.val.length = 19` and
  `tree.levels.val[18]!.val.length ≥ 1`).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Exits #11 (`hc0`) & #20 (`hc1`): `prover.round` -/

private theorem perm_entry_lt_4 (_platform : I1.PlatformWord64) (t : Usize) (ht : t.val < 4) :
    ∃ p : Usize, Array.index_usize weights.PERM t = ok p ∧ p.val < 4 := by
  have h4v : (4#usize).val = 4 := rfl
  obtain ⟨p, hp⟩ := array_index_ok_x8 weights.PERM t (by rw [h4v]; exact ht)
  refine ⟨p, hp, ?_⟩
  have hlen : t.val < weights.PERM.val.length := by rw [weights.PERM.property, h4v]; exact ht
  have hpeq : p = weights.PERM.val[t.val]'hlen := by
    have : Array.index_usize weights.PERM t = ok (weights.PERM.val[t.val]'hlen) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlen]
    rw [hp] at this; simpa using this
  rw [hpeq]
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have htv : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by omega
  rcases htv with h | h | h | h <;> simp [weights.PERM, h, h0, h1, h2, h3]

private theorem round_loop_inner2_total (platform : I1.PlatformWord64)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (d s : Usize) (hd : 4 * d.val + 3 < q.val.length) (hw : 4 * d.val + 3 < w.val.length)
    (hq_bound : q.val.length ≤ 1024) (hs : s.val < 4) :
    ∀ (k : Nat) (t : Usize) (c : Array aspis_core.field.wide_exact.WideExact 7#usize),
      t.val + k = 4 →
      ∃ out, prover.round_loop0_loop0_loop0 { start := t, «end» := 4#usize } q w c d s = ok out := by
  intro k
  induction k with
  | zero =>
    intro t c ht
    have h4v : (4#usize).val = 4 := rfl
    unfold prover.round_loop0_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 t 4#usize (by rw [h4v]; omega)
    have hbody : prover.round_loop0_loop0_loop0.body q w d s { start := t, «end» := 4#usize } c =
        ok (.done c) := by
      unfold prover.round_loop0_loop0_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨c, rfl⟩
  | succ k ih =>
    intro t c ht
    have h4v : (4#usize).val = 4 := rfl
    have h7v : (7#usize).val = 7 := rfl
    unfold prover.round_loop0_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform t 4#usize (by rw [h4v]; omega)
    obtain ⟨p, hp, hp4⟩ := perm_entry_lt_4 platform t (by omega)
    have hi1v : (Usize.wrapping_add s p).val = s.val + p.val :=
      PlatformWord.usize_wrapping_add_val s p (by omega)
    have hi2v : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
      simpa [h4v] using PlatformWord.usize_wrapping_mul_val 4#usize d (by rw [h4v]; omega)
    have hi3v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s).val = 4 * d.val + s.val := by
      simpa [hi2v] using
        PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize d) s (by rw [hi2v]; omega)
    have hi5v : (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) t).val = 4 * d.val + t.val := by
      simpa [hi2v] using
        PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize d) t (by rw [hi2v]; omega)
    obtain ⟨we, hwe⟩ := array_index_ok_x8 c (Usize.wrapping_add s p) (by rw [h7v, hi1v]; omega)
    obtain ⟨we1, hwe1⟩ := slice_index_ok_x8 q (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s) (by rw [hi3v]; omega)
    obtain ⟨we2, hwe2⟩ := slice_index_ok_x8 w (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) t) (by rw [hi5v]; omega)
    obtain ⟨we3, hwe3⟩ := wide_exact_mul_total we1 we2
    obtain ⟨we4, hwe4⟩ := wide_exact_add_total we we3
    obtain ⟨a, ha⟩ := array_update_ok_x8 c (Usize.wrapping_add s p) we4 (by rw [h7v, hi1v]; omega)
    have ht1v : (Usize.wrapping_add t 1#usize).val = t.val + 1 :=
      usize_wrapping_add_one_x8 platform t (by omega)
    have hbody : prover.round_loop0_loop0_loop0.body q w d s { start := t, «end» := 4#usize } c =
        ok (.cont ({ start := Usize.wrapping_add t 1#usize, «end» := 4#usize }, a)) := by
      unfold prover.round_loop0_loop0_loop0.body
      simp only [hnext, lift, bind_ok]
      show (do
        let i ← Array.index_usize weights.PERM t
        let we ← Array.index_usize c (Usize.wrapping_add s i)
        let we1 ← Slice.index_usize q (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s)
        let we2 ← Slice.index_usize w (Usize.wrapping_add (Usize.wrapping_mul 4#usize d) t)
        let we3 ← aspis_core.field.wide_exact.WideExact.mul we1 we2
        let we4 ← aspis_core.field.wide_exact.WideExact.add we we3
        let a ← Array.update c (Usize.wrapping_add s i) we4
        ok (ControlFlow.cont (({ start := Usize.wrapping_add t 1#usize, «end» := 4#usize } : core.ops.range.Range Usize), a))) = _
      simp only [hp, hwe, hwe1, hwe2, hwe3, hwe4, ha, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add t 1#usize) a (by omega)

private theorem round_loop_inner1_total (platform : I1.PlatformWord64)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (d : Usize) (hd : 4 * d.val + 3 < q.val.length) (hw : 4 * d.val + 3 < w.val.length)
    (hq_bound : q.val.length ≤ 1024) :
    ∀ (k : Nat) (s : Usize) (c : Array aspis_core.field.wide_exact.WideExact 7#usize),
      s.val + k = 4 →
      ∃ out, prover.round_loop0_loop0 { start := s, «end» := 4#usize } q w c d = ok out := by
  intro k
  induction k with
  | zero =>
    intro s c hs
    have h4v : (4#usize).val = 4 := rfl
    unfold prover.round_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s 4#usize (by rw [h4v]; omega)
    have hbody : prover.round_loop0_loop0.body q w d { start := s, «end» := 4#usize } c =
        ok (.done c) := by
      unfold prover.round_loop0_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨c, rfl⟩
  | succ k ih =>
    intro s c hs
    have h4v : (4#usize).val = 4 := rfl
    have h0v : (0#usize).val = 0 := rfl
    unfold prover.round_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s 4#usize (by rw [h4v]; omega)
    obtain ⟨c1, hc1⟩ := round_loop_inner2_total platform q w d s hd hw hq_bound (by omega) 4 0#usize c (by omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : prover.round_loop0_loop0.body q w d { start := s, «end» := 4#usize } c =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := 4#usize }, c1)) := by
      unfold prover.round_loop0_loop0.body
      simp only [hnext, bind_ok]
      show (do let c1 ← prover.round_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize } q w c d s; ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 4#usize } : core.ops.range.Range Usize), c1))) = _
      simp only [hc1, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) c1 (by omega)

private theorem round_loop0_total (platform : I1.PlatformWord64)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (heq : q.val.length = w.val.length) (hq_bound : q.val.length ≤ 1024)
    (e : Usize) (he : 4 * e.val ≤ q.val.length) :
    ∀ (k : Nat) (d : Usize) (c : Array aspis_core.field.wide_exact.WideExact 7#usize),
      d.val + k = e.val →
      ∃ out, prover.round_loop0 { start := d, «end» := e } q w c = ok out := by
  intro k
  induction k with
  | zero =>
    intro d c hd
    unfold prover.round_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 d e (by omega)
    have hbody : prover.round_loop0.body q w { start := d, «end» := e } c = ok (.done c) := by
      unfold prover.round_loop0.body; simp only [hnext, bind_ok]; rfl
    rw [hbody]; simp only [bind_ok]; exact ⟨c, rfl⟩
  | succ k ih =>
    intro d c hd
    have h0v : (0#usize).val = 0 := rfl
    unfold prover.round_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform d e (by omega)
    obtain ⟨c1, hc1⟩ := round_loop_inner1_total platform q w d (by omega) (by omega) hq_bound 4 0#usize c (by omega)
    have hd1v : (Usize.wrapping_add d 1#usize).val = d.val + 1 :=
      usize_wrapping_add_one_x8 platform d (by omega)
    have hbody : prover.round_loop0.body q w { start := d, «end» := e } c =
        ok (.cont ({ start := Usize.wrapping_add d 1#usize, «end» := e }, c1)) := by
      unfold prover.round_loop0.body
      simp only [hnext, bind_ok]
      show (do let c1 ← prover.round_loop0_loop0 { start := 0#usize, «end» := 4#usize } q w c d; ok (ControlFlow.cont (({ start := Usize.wrapping_add d 1#usize, «end» := e } : core.ops.range.Range Usize), c1))) = _
      simp only [hc1, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add d 1#usize) c1 (by omega)

private theorem round_loop1_total (platform : I1.PlatformWord64) :
    ∀ (k : Nat) (c : Array aspis_core.field.wide_exact.WideExact 7#usize) (i : Usize),
      i.val + k = 7 →
      ∃ out, prover.round_loop1 c i = ok out := by
  intro k
  induction k with
  | zero =>
    intro c i hi
    have h7v : (7#usize).val = 7 := rfl
    unfold prover.round_loop1
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < 7#usize) := by intro hc; change i.val < (7#usize).val at hc; omega
    have hbody : prover.round_loop1.body c i = ok (.done c) := by
      unfold prover.round_loop1.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨c, rfl⟩
  | succ k ih =>
    intro c i hi
    have h7v : (7#usize).val = 7 := rfl
    unfold prover.round_loop1
    rw [loop.eq_def]; dsimp only
    have hlt : i < 7#usize := by change i.val < (7#usize).val; omega
    obtain ⟨we, hwe⟩ := array_index_ok_x8 c i (by rw [h7v]; omega)
    obtain ⟨we1, hwe1⟩ := wide_exact_mul_m31_total we weights.QUARTER
    obtain ⟨a, ha⟩ := array_update_ok_x8 c i we1 (by rw [h7v]; omega)
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : prover.round_loop1.body c i = ok (.cont (a, Usize.wrapping_add i 1#usize)) := by
      unfold prover.round_loop1.body
      simp only [hlt, ↓reduceIte, hwe, hwe1, ha, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih a (Usize.wrapping_add i 1#usize) (by omega)

/-- Exits #11 (`hc0`) & #20 (`hc1`): `prover.round q w` returns `ok c` whenever
`q.val.length = w.val.length ≤ 1024`. -/
theorem prover_round_total (platform : I1.PlatformWord64)
    (q w : Slice aspis_core.field.wide_exact.WideExact)
    (heq : q.val.length = w.val.length) (hq_bound : q.val.length ≤ 1024) :
    ∃ c, prover.round q w = ok c := by
  have h4v : (4#usize).val = 4 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hlen_eq : Slice.len q = Slice.len w := by
    apply UScalar.eq_of_val_eq; exact heq
  obtain ⟨e, he_div, hev⟩ := UScalar.div_spec (x := Slice.len q) (y := 4#usize) (by omega)
  have he4 : 4 * e.val ≤ q.val.length := by
    have : e.val = q.val.length / 4 := by simpa [Slice.len, h4v] using hev
    omega
  obtain ⟨c1, hc1⟩ := round_loop0_total platform q w heq hq_bound e he4 e.val 0#usize
    (Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO) (by omega)
  obtain ⟨c2, hc2⟩ := round_loop1_total platform 7 c1 0#usize (by omega)
  have hm : massert (Slice.len q = Slice.len w) = ok () := by simp [massert, hlen_eq]
  unfold prover.round
  simp only [hm, he_div, hc1, hc2, bind_ok]
  exact ⟨c2, rfl⟩

/-! ## 2. Exits #13 (`hq1`), #14 (`hw1`), #22 (`hfinal`): `prover.fold` -/

private theorem fold_group_total (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact)
    (at_idx : Usize) (hat : at_idx.val + 3 < q.val.length) (hq_bound : q.val.length ≤ 1024)
    (alpha : aspis_core.field.wide_exact.WideExact) (dual : Bool) :
    ∃ out, prover.fold_group q at_idx alpha dual = ok out := by
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  have ha1 : (Usize.wrapping_add at_idx 1#usize).val = at_idx.val + 1 :=
    usize_wrapping_add_one_x8 platform at_idx (by omega)
  have ha2 : (Usize.wrapping_add at_idx 2#usize).val = at_idx.val + 2 := by
    simpa [h2v] using PlatformWord.usize_wrapping_add_val at_idx 2#usize (by rw [h2v]; omega)
  have ha3 : (Usize.wrapping_add at_idx 3#usize).val = at_idx.val + 3 := by
    simpa [h3v] using PlatformWord.usize_wrapping_add_val at_idx 3#usize (by rw [h3v]; omega)
  obtain ⟨w0, hw0⟩ := slice_index_ok_x8 q at_idx (by omega)
  obtain ⟨w1, hw1⟩ := slice_index_ok_x8 q (Usize.wrapping_add at_idx 1#usize) (by rw [ha1]; omega)
  obtain ⟨w2, hw2⟩ := slice_index_ok_x8 q (Usize.wrapping_add at_idx 2#usize) (by rw [ha2]; omega)
  obtain ⟨w3, hw3⟩ := slice_index_ok_x8 q (Usize.wrapping_add at_idx 3#usize) (by rw [ha3]; omega)
  unfold prover.fold_group
  cases dual with
  | true =>
    obtain ⟨a4, ha4⟩ := wide_exact_mul_total alpha w1
    obtain ⟨a5, ha5⟩ := wide_exact_add_total w2 a4
    obtain ⟨a6, ha6⟩ := wide_exact_mul_total alpha a5
    obtain ⟨a7, ha7⟩ := wide_exact_add_total w3 a6
    obtain ⟨a8, ha8⟩ := wide_exact_mul_total alpha a7
    obtain ⟨a9, ha9⟩ := wide_exact_add_total w0 a8
    obtain ⟨r, hr⟩ := wide_exact_mul_m31_total a9 weights.QUARTER
    simp only [↓reduceIte, hw0, hw3, hw2, hw1, ha4, ha5, ha6, ha7, ha8, ha9, hr, lift, bind_ok]
    exact ⟨r, rfl⟩
  | false =>
    obtain ⟨a4, ha4⟩ := wide_exact_mul_total alpha w3
    obtain ⟨a5, ha5⟩ := wide_exact_add_total w2 a4
    obtain ⟨a6, ha6⟩ := wide_exact_mul_total alpha a5
    obtain ⟨a7, ha7⟩ := wide_exact_add_total w1 a6
    obtain ⟨a8, ha8⟩ := wide_exact_mul_total alpha a7
    obtain ⟨r, hr⟩ := wide_exact_add_total w0 a8
    simp only [Bool.false_eq_true, ↓reduceIte, hw0, hw1, hw2, hw3, ha4, ha5, ha6, ha7, ha8, hr, lift, bind_ok]
    exact ⟨r, rfl⟩

private theorem fold_loop_total (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hq_bound : q.val.length ≤ 1024)
    (alpha : aspis_core.field.wide_exact.WideExact) (dual : Bool)
    (count : Usize) (hcount : 4 * count.val ≤ q.val.length) :
    ∀ (k : Nat) (out : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (i : Usize),
      i.val + k = count.val → out.val.length = i.val →
      ∃ res, prover.fold_loop q alpha dual count out i = ok res ∧ res.val.length = count.val := by
  intro k
  induction k with
  | zero =>
    intro out i hi hout
    unfold prover.fold_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < count) := by intro hc; change i.val < count.val at hc; omega
    have hbody : prover.fold_loop.body q alpha dual count out i = ok (.done out) := by
      unfold prover.fold_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl, by omega⟩
  | succ k ih =>
    intro out i hi hout
    have h4v : (4#usize).val = 4 := rfl
    unfold prover.fold_loop
    rw [loop.eq_def]; dsimp only
    have hlt : i < count := by change i.val < count.val; omega
    have hi1v : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      simpa [h4v] using PlatformWord.usize_wrapping_mul_val 4#usize i (by rw [h4v]; omega)
    obtain ⟨we, hwe⟩ := fold_group_total platform q (Usize.wrapping_mul 4#usize i)
      (by rw [hi1v]; omega) hq_bound alpha dual
    obtain ⟨out1, hout1, hout1_len⟩ := vec_push_ok_x8 platform out we (by omega)
    have hi2v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : prover.fold_loop.body q alpha dual count out i =
        ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
      unfold prover.fold_loop.body
      simp only [hlt, ↓reduceIte, hwe, hout1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih out1 (Usize.wrapping_add i 1#usize) (by omega) (by omega)

/-- Exits #13 (`hq1`), #14 (`hw1`), #22 (`hfinal`): `prover.fold q alpha dual` returns `ok out`
with `out.val.length = q.val.length / 4` whenever `q.val.length ≤ 1024`. -/
theorem prover_fold_total (platform : I1.PlatformWord64)
    (q : Slice aspis_core.field.wide_exact.WideExact) (hq_bound : q.val.length ≤ 1024)
    (alpha : aspis_core.field.wide_exact.WideExact) (dual : Bool) :
    ∃ out, prover.fold q alpha dual = ok out ∧ out.val.length = q.val.length / 4 := by
  have h4v : (4#usize).val = 4 := rfl
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨count, hdiv, hcv⟩ := UScalar.div_spec (x := Slice.len q) (y := 4#usize) (by omega)
  have hcv' : count.val = q.val.length / 4 := by simpa [Slice.len, h4v] using hcv
  obtain ⟨res, hres, hres_len⟩ := fold_loop_total platform q hq_bound alpha dual count (by omega)
    count.val (alloc.vec.Vec.with_capacity _ count) 0#usize (by omega)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])
  unfold prover.fold
  simp only [hdiv, hres, bind_ok]
  exact ⟨res, rfl, by rw [hres_len, hcv']⟩

/-! ## 3. Exit #19 (`hroot`): `multiproof.BinaryTree.root` -/

/-- Exit #19 (`hroot`): `multiproof.BinaryTree.root tree` returns `ok root` whenever
`tree.levels.val.length = 19` and its top level is nonempty. -/
theorem binary_tree_root_total (_platform : I1.PlatformWord64)
    (tree : multiproof.BinaryTree)
    (hlevels : tree.levels.val.length = 19)
    (htop : (tree.levels.val[18]'(by omega)).val.length ≥ 1) :
    ∃ root, multiproof.BinaryTree.root tree = ok root := by
  have h18v : (UScalar.cast .Usize multiproof.LEAF_BITS).val = 18 := by
    rw [PlatformWord.cast_u32_to_usize_val]
    unfold multiproof.LEAF_BITS
    decide
  have h0v : (0#usize).val = 0 := rfl
  have hlt18 : (UScalar.cast .Usize multiproof.LEAF_BITS).val < tree.levels.slice.val.length := by
    change (UScalar.cast .Usize multiproof.LEAF_BITS).val < tree.levels.val.length; omega
  have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec (Array U8 32#usize))) tree.levels (UScalar.cast .Usize multiproof.LEAF_BITS) =
      ok (tree.levels.slice.val[(UScalar.cast .Usize multiproof.LEAF_BITS).val]'hlt18) := by
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index, Slice.index_usize, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hlt18]
  let topVec := tree.levels.slice.val[(UScalar.cast .Usize multiproof.LEAF_BITS).val]'hlt18
  have htop_len : (0#usize).val < topVec.val.length := by
    have heq : topVec = tree.levels.val[18]'(by omega) := by
      show tree.levels.val[(UScalar.cast .Usize multiproof.LEAF_BITS).val]'hlt18 = tree.levels.val[18]'(by omega)
      simp only [h18v]
    rw [heq, h0v]; omega
  obtain ⟨root, hroot⟩ := vec_index_slice_ok_x8 topVec 0#usize htop_len
  unfold multiproof.BinaryTree.root
  simp only [hv_idx, lift, bind_ok]
  exact ⟨root, hroot⟩

#print axioms prover_round_total
#print axioms prover_fold_total
#print axioms binary_tree_root_total

end PTOP.R2L.X8
end
