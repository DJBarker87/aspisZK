import AspisTraceLinkValueBlock

/-! Emitted `fee_conservation.write_partial_bits` refinement for the pinned
`ProverAspis` extraction: exact cell placement for all 30 partial bits and
exact frame preservation for every other `(col, row)` cell and all column lengths. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_statement.pool_v1.fee_conservation

/-- Row index of partial bit `bit < 30` relative to `base`. -/
def feeBitRow (base bit : Nat) : Nat :=
  if bit < 10 then base + 6 else if bit < 24 then base + 7 else base + 10

/-- Column index of partial bit `bit < 30`. -/
def feeBitCol (bit : Nat) : Nat :=
  if bit < 10 then 3 + bit else if bit < 24 then 2 + bit - 10 else 10 + bit - 24

/-- Inverse lookup: which partial bit index (if any) lives at `(r, c)`. -/
def feeBitOf (base r c : Nat) : Option Nat :=
  if r = base + 6 ∧ 3 ≤ c ∧ c < 13 then some (c - 3)
  else if r = base + 7 ∧ 2 ≤ c ∧ c < 16 then some (c + 8)
  else if r = base + 10 ∧ 10 ≤ c ∧ c < 16 then some (c + 14)
  else none

theorem feeBit_bijection (base bit r c : Nat) (hbit : bit < 30) :
    feeBitCol bit < 16 ∧
    feeBitRow base bit ≤ base + 10 ∧
    feeBitOf base (feeBitRow base bit) (feeBitCol bit) = some bit ∧
    (feeBitOf base r c = some bit → r = feeBitRow base bit ∧ c = feeBitCol bit) := by
  unfold feeBitRow feeBitCol feeBitOf
  split_ifs <;> simp_all <;> omega

theorem feeBitOf_lt (base r c t : Nat) (h : feeBitOf base r c = some t) : t < 30 := by
  unfold feeBitOf at h
  split_ifs at h <;> cases h <;> omega

/-- Width-generic `IteratorRange.next` for `s < e`. -/
theorem range_next_lt (s e : Usize) (h : s.val < e.val) :
    ∃ t : Usize, t.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := s, «end» := e } =
      ok (some s, { start := t, «end» := e }) := by
  have hb : s.val + 1 < 2 ^ UScalarTy.Usize.numBits := by have := e.hBounds; omega
  let t := Usize.ofNatCore (s.val + 1) hb
  refine ⟨t, by simp [t], ?_⟩
  have hm' : s.val < UScalar.max .Usize := by
    have := e.hBounds; rw [UScalar.max_def]; omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, core.clone.CloneUsize,
    core.iter.range.UScalarStep.forward_checked, h, hm', t, Usize.ofNatCore]

/-- Width-generic `IteratorRange.next` for `e ≤ s`. -/
theorem range_next_ge (s e : Usize) (h : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e } =
    ok (none, { start := s, «end» := e }) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, Nat.not_lt.mpr h]

theorem array_index_mut_ok {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]!, fun x => a.set i x) := by
  have h1 : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem h1,
    getElem!_pos a.val i.val h1]

theorem vec_index_ok {α : Type} [Inhabited α]
    (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]!) := by
  have h1 : i.val < v.slice.val.length := hi
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, Slice.index_usize,
    List.getElem?_eq_getElem h1, getElem!_pos v.val i.val hi]
  rfl

theorem vec_index_mut_ok {α : Type} [Inhabited α]
    (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val]!, fun x => v.set i x) := by
  have h1 : i.val < v.slice.val.length := hi
  simp [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice, Slice.index_mut_usize,
    Slice.index_usize, alloc.vec.Vec.set, List.getElem?_eq_getElem h1,
    getElem!_pos v.val i.val hi, Functor.map]
  exact ⟨rfl, funext fun _ => rfl⟩

theorem vec_set_len {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) :
    (v.set i x).val.length = v.val.length := by
  simp [alloc.vec.Vec.set]

theorem getElem!_set_list_gen {α : Type} [Inhabited α] (l : List α) (i k : Nat) (x : α)
    (hi : i < l.length) : (l.set i x)[k]! = if k = i then x else l[k]! := by
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl, getElem!_pos (l.set k x) k (by simp [hi])]
    simp
  · rw [if_neg hk]
    by_cases hkl : k < l.length
    · rw [getElem!_pos (l.set i x) k (by simp [hkl]), getElem!_pos l k hkl,
        List.getElem_set_ne (Ne.symm hk)]
    · rw [getElem!_neg (l.set i x) k (by simp; omega), getElem!_neg l k (by omega)]

theorem vec_set_get {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (x : α)
    (hi : i.val < v.val.length) (k : Nat) :
    (v.set i x).val[k]! = if k = i.val then x else v.val[k]! := by
  have h : (v.set i x).val = v.val.set i.val x := by simp [alloc.vec.Vec.set]
  rw [h]
  exact getElem!_set_list_gen v.val i.val k x hi

theorem partial_bit_cell_spec (base bit : Usize) (hbase : base.val + 10 < 2 ^ 32) (hbit : bit.val < 30) :
    ∃ r c, partial_bit_cell base bit = ok (r, c) ∧
      r.val = feeBitRow base.val bit.val ∧ c.val = feeBitCol bit.val := by
  unfold partial_bit_cell feeBitRow feeBitCol
  by_cases h10 : bit < 10#usize
  · have h10' : bit.val < 10 := by rw [UScalar.lt_equiv] at h10; simpa using h10
    rw [if_pos h10, if_pos h10', if_pos h10']
    simp only [lift, bind_ok]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [uadd _ _ (by simp; omega)]; simp
    · rw [uadd _ _ (by simp; omega)]; simp
  · have h10' : ¬ bit.val < 10 := by rw [UScalar.lt_equiv] at h10; simpa using h10
    rw [if_neg h10, if_neg h10', if_neg h10']
    by_cases h24 : bit < 24#usize
    · have h24' : bit.val < 24 := by rw [UScalar.lt_equiv] at h24; simpa using h24
      rw [if_pos h24, if_pos h24', if_pos h24']
      simp only [lift, bind_ok]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · rw [uadd _ _ (by simp; omega)]; simp
      · have hadd : (Usize.wrapping_add 2#usize bit).val = 2 + bit.val := by
          rw [uadd _ _ (by simp; omega)]; simp
        rw [Usize.wrapping_sub_val_eq, hadd]
        simp only [show (10#usize : Usize).val = 10 by simp]
        have hsz := usize_size_ge
        rw [UScalar.size_def] at hsz ⊢
        rw [show 2 + bit.val + (2 ^ UScalarTy.Usize.numBits - 10) =
          (2 + bit.val - 10) + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h24' : ¬ bit.val < 24 := by rw [UScalar.lt_equiv] at h24; simpa using h24
      rw [if_neg h24, if_neg h24', if_neg h24']
      simp only [lift, bind_ok]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · rw [uadd _ _ (by simp; omega)]; simp
      · have hadd : (Usize.wrapping_add 10#usize bit).val = 10 + bit.val := by
          rw [uadd _ _ (by simp; omega)]; simp
        rw [Usize.wrapping_sub_val_eq, hadd]
        simp only [show (24#usize : Usize).val = 24 by simp]
        have hsz := usize_size_ge
        rw [UScalar.size_def] at hsz ⊢
        rw [show 10 + bit.val + (2 ^ UScalarTy.Usize.numBits - 24) =
          (10 + bit.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem write_partial_bit_spec
    (cols : Array (alloc.vec.Vec ProverAspis.aspis_core.field.M31) 16#usize)
    (base bit : Usize) (p : U32)
    (hbase : base.val + 10 < 2 ^ 32) (hbit : bit.val < 30)
    (hlen : ∀ c < 16, base.val + 11 ≤ (cols.val[c]!).val.length) :
    ∃ cols', write_partial_bit cols base bit p = ok cols' ∧
      (∀ c < 16, (cols'.val[c]!).val.length = (cols.val[c]!).val.length) ∧
      (∀ c < 16, ∀ r, ((cols'.val[c]!).val[r]!).val =
        if c = feeBitCol bit.val ∧ r = feeBitRow base.val bit.val
        then p.val / 2 ^ bit.val % 2 else ((cols.val[c]!).val[r]!).val) := by
  obtain ⟨row, col, hcell, hr, hc⟩ := partial_bit_cell_spec base bit hbase hbit
  obtain ⟨hc16, hr10, _, _⟩ := feeBit_bijection base.val bit.val 0 0 hbit
  have hcol16 : col.val < (16#usize).val := by rw [hc]; simpa using hc16
  have hrowlen : row.val < (cols.val[col.val]!).val.length := by
    have := hlen col.val (by rw [hc]; exact hc16); omega
  let bi : U32 := UScalar.cast .U32 bit
  have hbi : bi.val = bit.val := by
    change (UScalar.cast .U32 bit).val = bit.val
    rw [UScalar.cast_val_eq]
    have h32 : UScalarTy.U32.numBits = 32 := rfl
    exact Nat.mod_eq_of_lt (by rw [h32]; omega)
  let v : U32 := U32.wrapping_shr p bi &&& 1#u32
  have hv : v.val = p.val / 2 ^ bit.val % 2 := by
    rw [← hbi]; exact bit_val p bi (by rw [hbi]; omega)
  let v1 := (cols.val[col.val]!).set row v
  let cols' := cols.set col v1
  refine ⟨cols', ?_, fun c hc' => ?_, fun c hc' r => ?_⟩
  · unfold write_partial_bit
    rw [hcell]; simp only [lift, bind_ok]
    change (do
      let (vv, b) ← Array.index_mut_usize cols col
      let (_, b1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ProverAspis.aspis_core.field.M31) vv row
      ok (b (b1 v))) = ok cols'
    rw [array_index_mut_ok cols col hcol16]; simp only [bind_ok]
    change (do
      let (_, b1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ProverAspis.aspis_core.field.M31) (cols.val[col.val]!) row
      ok (cols.set col (b1 v))) = ok cols'
    rw [vec_index_mut_ok (cols.val[col.val]!) row hrowlen]; simp only [bind_ok]
    rfl
  · change ((cols.set col v1).val[c]!).val.length = _
    have hset : (cols.set col v1).val[c]! = if c = col.val then v1 else cols.val[c]! := by
      rw [Array.set_val_eq]; exact getElem!_set_list_gen cols.val col.val c v1 (by rw [cols.property]; exact hcol16)
    rw [hset]
    by_cases e : c = col.val
    · subst e; rw [if_pos rfl]; exact vec_set_len _ _ _
    · rw [if_neg e]
  · change (((cols.set col v1).val[c]!).val[r]!).val = _
    have hset : (cols.set col v1).val[c]! = if c = col.val then v1 else cols.val[c]! := by
      rw [Array.set_val_eq]; exact getElem!_set_list_gen cols.val col.val c v1 (by rw [cols.property]; exact hcol16)
    rw [hset]
    by_cases ec : c = col.val
    · subst ec
      rw [if_pos rfl, vec_set_get _ row v hrowlen r]
      by_cases er : r = row.val
      · subst er
        rw [if_pos rfl, if_pos ⟨hc, hr⟩, hv]
      · rw [if_neg er, if_neg (by intro ⟨_, h2⟩; exact er (h2.trans hr.symm))]
    · rw [if_neg ec, if_neg (by intro ⟨h1, _⟩; exact ec (h1.trans hc.symm))]

theorem write_partial_bits_loop_spec (base : Usize) (p : U32) (hbase : base.val + 10 < 2 ^ 32) :
    ∀ (n : Nat) (s : Usize) (cols : Array (alloc.vec.Vec ProverAspis.aspis_core.field.M31) 16#usize),
      s.val + n = 30 →
      (∀ c < 16, base.val + 11 ≤ (cols.val[c]!).val.length) →
      ∃ cols', write_partial_bits_loop { start := s, «end» := 30#usize } cols base p = ok cols' ∧
        (∀ c < 16, (cols'.val[c]!).val.length = (cols.val[c]!).val.length) ∧
        (∀ c < 16, ∀ r, ((cols'.val[c]!).val[r]!).val =
          match feeBitOf base.val r c with
          | some t => if s.val ≤ t then p.val / 2 ^ t % 2 else ((cols.val[c]!).val[r]!).val
          | none => ((cols.val[c]!).val[r]!).val)
  | 0, s, cols, hs, hlen => by
      refine ⟨cols, ?_, fun _ _ => rfl, fun c _ r => ?_⟩
      · rw [write_partial_bits_loop, loop]
        simp [write_partial_bits_loop.body, range_next_ge s 30#usize (by simp; omega)]
      · cases h : feeBitOf base.val r c with
        | none => rfl
        | some t =>
          have ht := feeBitOf_lt base.val r c t h
          simp [if_neg (by omega : ¬ s.val ≤ t)]
  | n + 1, s, cols, hs, hlen => by
      have hslt : s.val < (30#usize).val := by simp; omega
      obtain ⟨t, ht, hnext⟩ := range_next_lt s 30#usize hslt
      obtain ⟨cols1, hstep, hlen1, hcell1⟩ := write_partial_bit_spec cols base s p hbase (by omega) hlen
      have hlen1' : ∀ c < 16, base.val + 11 ≤ (cols1.val[c]!).val.length := fun c hc => by
        rw [hlen1 c hc]; exact hlen c hc
      obtain ⟨cols', hrest, hlen', hcell'⟩ := write_partial_bits_loop_spec base p hbase n t cols1 (by omega) hlen1'
      refine ⟨cols', ?_, fun c hc => (hlen' c hc).trans (hlen1 c hc), fun c hc r => ?_⟩
      · rw [write_partial_bits_loop, loop]
        have hb : write_partial_bits_loop.body base p { start := s, «end» := 30#usize } cols =
            ok (ControlFlow.cont ({ start := t, «end» := 30#usize }, cols1)) := by
          unfold write_partial_bits_loop.body
          simp [hnext, hstep]
        simp only [hb, bind_ok]
        exact hrest
      · rw [hcell' c hc r, ht]
        cases h : feeBitOf base.val r c with
        | none =>
          dsimp only
          rw [hcell1 c hc r]
          have hne : ¬ (c = feeBitCol s.val ∧ r = feeBitRow base.val s.val) := by
            rintro ⟨rfl, rfl⟩
            obtain ⟨_, _, hbi, _⟩ := feeBit_bijection base.val s.val 0 0 (by omega)
            rw [hbi] at h; cases h
          rw [if_neg hne]
        | some b =>
          dsimp only
          by_cases hsb : s.val + 1 ≤ b
          · rw [if_pos hsb, if_pos (by omega)]
          · rw [if_neg hsb, hcell1 c hc r]
            obtain ⟨_, _, hbi, hinv⟩ := feeBit_bijection base.val b r c (feeBitOf_lt base.val r c b h)
            obtain ⟨hr, hc'⟩ := hinv h
            by_cases e : b = s.val
            · subst e
              rw [if_pos ⟨hc', hr⟩, if_pos (Nat.le_refl _)]
            · have hne : ¬ (c = feeBitCol s.val ∧ r = feeBitRow base.val s.val) := by
                rintro ⟨e1, e2⟩
                obtain ⟨_, _, hbi2, _⟩ := feeBit_bijection base.val s.val 0 0 (by omega)
                rw [e1, e2, hbi2] at h; cases h; exact e rfl
              rw [if_neg hne, if_neg (by omega)]

/-- Complete specification of emitted `fee_conservation.write_partial_bits`. -/
theorem write_partial_bits_spec
    (cols : Array (alloc.vec.Vec ProverAspis.aspis_core.field.M31) 16#usize)
    (base : Usize) (hbase : base.val + 10 < 2 ^ 32)
    (hlen : ∀ c < 16, base.val + 11 ≤ (cols.val[c]!).val.length) :
    ∃ cols', write_partial_bits cols base = ok cols' ∧
      (∀ c < 16, (cols'.val[c]!).val.length = (cols.val[c]!).val.length) ∧
      (∀ c < 16, ∀ r, ((cols'.val[c]!).val[r]!).val =
        match feeBitOf base.val r c with
        | some t => (((cols.val[2]!).val[base.val + 6]!).val) / 2 ^ t % 2
        | none => ((cols.val[c]!).val[r]!).val) := by
  have hb6 : (Usize.wrapping_add base 6#usize).val = base.val + 6 := by
    rw [uadd _ _ (by simp; omega)]; simp
  have hlen2 : (Usize.wrapping_add base 6#usize).val < (cols.val[2]!).val.length := by
    rw [hb6]; have := hlen 2 (by omega); omega
  let m := (cols.val[2]!).val[base.val + 6]!
  obtain ⟨cols', hloop, hlen', hcell'⟩ := write_partial_bits_loop_spec base m hbase 30 0#usize cols (by simp) hlen
  refine ⟨cols', ?_, hlen', fun c hc r => ?_⟩
  · unfold write_partial_bits
    rw [index_ok_gen cols 2#usize (by simp)]
    simp only [lift, bind_ok, show (2#usize : Usize).val = 2 by simp]
    rw [vec_index_ok (cols.val[2]!) _ hlen2]
    simp only [bind_ok, hb6]
    exact hloop
  · rw [hcell' c hc r]
    cases feeBitOf base.val r c with
    | none => rfl
    | some t => simp [show (0#usize : Usize).val = 0 by simp, m]

#print axioms feeBit_bijection
#print axioms feeBitOf_lt
#print axioms range_next_lt
#print axioms range_next_ge
#print axioms partial_bit_cell_spec
#print axioms write_partial_bit_spec
#print axioms write_partial_bits_loop_spec
#print axioms write_partial_bits_spec
end AspisRefine.TraceLink
