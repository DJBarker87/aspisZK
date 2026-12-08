import Pin3FoldBase
import ColumnShape36d

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Con
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact := ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private lemma p_val_eq : aspis_core.field.P.val = M31P := by
  unfold aspis_core.field.P; rfl

private lemma m31_mod_p_of_canon (x : aspis_core.field.M31) (cx : CanonM31 x) :
    (x % aspis_core.field.P) = ok x := by
  have hp := p_val_eq
  have hne : (aspis_core.field.P.val != 0) = true := by
    rw [bne_iff_ne, hp]; decide
  have hrem : (x % aspis_core.field.P) = ok ⟨x.bv.umod aspis_core.field.P.bv⟩ := by
    simp only [HMod.hMod, UScalar.rem, hne, ↓reduceIte]
  rw [hrem]
  congr 1
  apply UScalar.eq_of_val_eq
  change x.val % aspis_core.field.P.val = x.val
  rw [hp]
  exact Nat.mod_eq_of_lt cx

theorem wide_exact_from_qm31_canon (q : aspis_core.field.QM31) (cq : CanonQM31 q) :
    aspis_core.field.wide_exact.WideExact.from_qm31 q =
      ok { c0 := q, c1 := aspis_core.field.QM31.ZERO } := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  unfold aspis_core.field.wide_exact.WideExact.from_qm31
  unfold aspis_core.field.wide_exact.canonical_qm31
  unfold aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  simp only [m31_mod_p_of_canon a cq.1.1, m31_mod_p_of_canon b cq.1.2,
    m31_mod_p_of_canon c cq.2.1, m31_mod_p_of_canon d cq.2.2, bind_ok]

private lemma wide_values_loop_total (coeffs : Array aspis_core.field.QM31 28#usize)
    (cc : ∀ i < 28, CanonQM31 coeffs.val[i]!) :
    ∀ (n : Nat) (out : Array aspis_core.field.wide_exact.WideExact 28#usize) (i : Usize),
      28 - i.val = n →
      (∀ k < i.val, out.val[k]! = { c0 := coeffs.val[k]!, c1 := aspis_core.field.QM31.ZERO }) →
      ∃ wv, host_sumcheck.wide_values_loop coeffs out i = ok wv ∧
        ∀ k < 28, wv.val[k]! = { c0 := coeffs.val[k]!, c1 := aspis_core.field.QM31.ZERO } := by
  intro n
  induction n with
  | zero =>
    intro out i hn hprev
    have hge : ¬ i < 28#usize := by intro h; change i.val < 28 at h; omega
    refine ⟨out, ?_, fun k hk => hprev k (by omega)⟩
    unfold host_sumcheck.wide_values_loop
    apply loop_done_step
    unfold host_sumcheck.wide_values_loop.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro out i hn hprev
    have hlt : i < 28#usize := by change i.val < 28; omega
    have hil : i.val < coeffs.val.length := by have h := coeffs.property; change coeffs.val.length = 28 at h; omega
    have hidx : Array.index_usize coeffs i = ok coeffs.val[i.val]! := by
      simp [Array.index_usize, List.getElem?_eq_getElem hil, List.getElem!_eq_getElem?_getD]
    have hfrom := wide_exact_from_qm31_canon coeffs.val[i.val]! (cc i.val (by omega))
    have hol : i.val < out.val.length := by have h := out.property; change out.val.length = 28 at h; omega
    have hidx_lt : i.val < 28 := by omega
    have hupd : ∃ out1, Array.update out i { c0 := coeffs.val[i.val]!, c1 := aspis_core.field.QM31.ZERO } = ok out1 ∧
        out1.val = out.val.set i.val { c0 := coeffs.val[i.val]!, c1 := aspis_core.field.QM31.ZERO } := by
      simp [Array.update, hidx_lt]
    obtain ⟨out1, hout1, hout1_val⟩ := hupd
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by change i.val + 1 < 4294967296; omega)
    have hprev1 : ∀ k < (Usize.wrapping_add i 1#usize).val,
        out1.val[k]! = { c0 := coeffs.val[k]!, c1 := aspis_core.field.QM31.ZERO } := by
      intro k hk
      rw [hi1] at hk
      rw [hout1_val]
      by_cases hki : k = i.val
      · subst hki
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hol, Option.getD_some]
      · have hklt : k < i.val := by omega
        have hkl : k < out.val.length := by omega
        have hp := hprev k hklt
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki),
          List.getElem?_eq_getElem hkl, Option.getD_some] at hp ⊢
        exact hp
    obtain ⟨wv, hwv, hspec⟩ := ih out1 (Usize.wrapping_add i 1#usize) (by omega) hprev1
    refine ⟨wv, ?_, hspec⟩
    unfold host_sumcheck.wide_values_loop
    apply loop_cont_step _ _ _ _ ?_ hwv
    unfold host_sumcheck.wide_values_loop.body
    simp only [hlt, ↓reduceIte, hidx, hfrom, hout1, lift, bind_ok]

theorem wide_values_total (coeffs : Array aspis_core.field.QM31 28#usize)
    (cc : ∀ i < 28, CanonQM31 coeffs.val[i]!) :
    ∃ wv, host_sumcheck.wide_values coeffs = ok wv ∧
      ∀ k < 28, wv.val[k]! = { c0 := coeffs.val[k]!, c1 := aspis_core.field.QM31.ZERO } := by
  unfold host_sumcheck.wide_values
  exact wide_values_loop_total coeffs cc 28 (Array.repeat 28#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize rfl
    (fun k hk => by change k < 0 at hk; omega)

private lemma limb_count_val : aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val = 8 := by
  unfold aspis_core.field.wide_exact.WideExact.LIMB_COUNT; rfl

private lemma byte_len_val : aspis_core.field.wide_exact.WideExact.BYTE_LEN.val = 32 := by
  unfold aspis_core.field.wide_exact.WideExact.BYTE_LEN; rfl

private lemma getElem!_setSlice!_of_lt {α : Type} [Inhabited α] (l s : List α) (off i : Nat)
    (hi : i < off) (hlen : i < l.length) : (l.setSlice! off s)[i]! = l[i]! := by
  simp only [List.setSlice!]
  have hlt_take : i < (l.take off).length := by rw [List.length_take]; omega
  have hlt_app : i < (l.take off ++ s.take (min s.length (l.length - off))).length := by
    rw [List.length_append]; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt_app,
    List.getElem?_append_left hlt_take, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hlen]

private lemma getElem!_setSlice!_in {α : Type} [Inhabited α] (l s : List α) (off b : Nat)
    (hb : b < s.length) (hfit : off + s.length ≤ l.length) :
    (l.setSlice! off s)[off + b]! = s[b]! := by
  simp only [List.setSlice!]
  have hmin : min s.length (l.length - off) = s.length := by omega
  have htake : (l.take off).length = off := by rw [List.length_take]; omega
  rw [hmin, List.take_length]
  have hlt1 : off + b < (l.take off ++ s).length := by rw [List.length_append, htake]; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt1,
    List.getElem?_append_right (by omega : (l.take off).length ≤ off + b), htake,
    Nat.add_sub_cancel_left]

private lemma to_le_bytes_loop_spec (limbs : Array U32 8#usize) :
    ∀ (n : Nat) (bytes : Array U8 32#usize) (idx : Usize),
      8 - idx.val = n →
      (∀ k < idx.val, ∀ b < 4, bytes.val[4 * k + b]! = (core.num.U32.to_le_bytes limbs.val[k]!).val[b]!) →
      ∃ out, aspis_core.field.wide_exact.WideExact.to_le_bytes_loop limbs bytes idx = ok out ∧
        ∀ k < 8, ∀ b < 4, out.val[4 * k + b]! = (core.num.U32.to_le_bytes limbs.val[k]!).val[b]! := by
  intro n
  induction n with
  | zero =>
    intro bytes idx hn hprev
    have hge : ¬ idx < aspis_core.field.wide_exact.WideExact.LIMB_COUNT := by
      intro h
      have h' : idx.val < aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val := h
      rw [limb_count_val] at h'; omega
    refine ⟨bytes, ?_, fun k hk => hprev k (by omega)⟩
    unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
    apply loop_done_step
    unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
    simp only [hge, ↓reduceIte]
  | succ m ih =>
    intro bytes idx hn hprev
    have hlt : idx < aspis_core.field.wide_exact.WideExact.LIMB_COUNT := by
      change idx.val < aspis_core.field.wide_exact.WideExact.LIMB_COUNT.val
      rw [limb_count_val]; omega
    have hmul : (Usize.wrapping_mul 4#usize idx).val = 4 * idx.val := by
      have h4 : (4#usize).val = 4 := rfl
      simpa [h4] using usize_wrapping_mul_val 4#usize idx (by rw [h4]; omega)
    have hadd : (Usize.wrapping_add (Usize.wrapping_mul 4#usize idx) 4#usize).val = 4 * idx.val + 4 := by
      have h4 : (4#usize).val = 4 := rfl
      simpa [hmul, h4] using usize_wrapping_add_val (Usize.wrapping_mul 4#usize idx) 4#usize (by rw [hmul, h4]; omega)
    have hblen : bytes.val.length = 32 := bytes.property
    have hllen : idx.val < limbs.val.length := by have h := limbs.property; change limbs.val.length = 8 at h; omega
    have hidx_l : Array.index_usize limbs idx = ok limbs.val[idx.val]! := by
      simp [Array.index_usize, List.getElem?_eq_getElem hllen, List.getElem!_eq_getElem?_getD]
    set src := core.num.U32.to_le_bytes limbs.val[idx.val]!
    have hsrc_len : src.val.length = 4 := src.property
    have hstep_body : ∃ bytes1 : Array U8 32#usize,
        aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body limbs bytes idx =
          ok (.cont (bytes1, Usize.wrapping_add idx 1#usize)) ∧
        bytes1.val = bytes.val.setSlice! (4 * idx.val) src.val := by
      unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      unfold core.array.Array.index_mut core.ops.index.IndexMutSlice core.slice.index.Slice.index_mut
        core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      have hcond1 : (Usize.wrapping_mul 4#usize idx).val ≤ (Usize.wrapping_add (Usize.wrapping_mul 4#usize idx) 4#usize).val := by
        rw [hmul, hadd]; omega
      have hcond2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize idx) 4#usize).val ≤ 32 := by rw [hadd]; omega
      have h28 : 4 * idx.val ≤ 28 := by omega
      have hsl : (List.slice (4 * idx.val) (4 * idx.val + 4) bytes.val).length = 4 := by
        simp [List.slice, hblen]; omega
      have hset_len : (bytes.val.setSlice! (4 * idx.val) src.val).length = 32 := by
        simp [List.setSlice!, hblen, hsrc_len]; omega
      simp [Array.to_slice, Slice.len, Slice.length, hblen, hcond1, hcond2, h28, hmul, hadd, hidx_l,
        core.slice.Slice.copy_from_slice, hsrc_len, src, hsl, hset_len, Array.from_slice, UScalar.le_equiv]
    obtain ⟨bytes1, hbody, hbytes1_val⟩ := hstep_body
    have hi1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_val idx 1#usize (by change idx.val + 1 < 4294967296; omega)
    have hprev1 : ∀ k < (Usize.wrapping_add idx 1#usize).val, ∀ b < 4,
        bytes1.val[4 * k + b]! = (core.num.U32.to_le_bytes limbs.val[k]!).val[b]! := by
      intro k hk b hb
      rw [hi1] at hk
      rw [hbytes1_val]
      by_cases hki : k = idx.val
      · rw [hki]
        exact getElem!_setSlice!_in bytes.val src.val (4 * idx.val) b (by omega) (by omega)
      · have hkl : k < idx.val := by omega
        rw [getElem!_setSlice!_of_lt bytes.val src.val (4 * idx.val) (4 * k + b) (by omega) (by omega)]
        exact hprev k hkl b hb
    obtain ⟨out, hout, hspec⟩ := ih bytes1 (Usize.wrapping_add idx 1#usize) (by omega) hprev1
    refine ⟨out, ?_, hspec⟩
    unfold aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
    exact loop_cont_step _ _ _ _ hbody hout

private lemma listN_ext {α : Type} : ∀ {m : Nat} {a b : Data.ListN.ListN α m}, a.toList = b.toList → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons _ _, .cons _ _, h => by
      simp only [Data.ListN.ListN.toList] at h
      injection h with h1 h2
      subst h1
      exact congrArg _ (listN_ext h2)

theorem wide_exact_to_le_bytes_roundtrip (q : aspis_core.field.QM31) (cq : CanonQM31 q) :
    ∃ bytes : Array U8 32#usize,
      aspis_core.field.wide_exact.WideExact.to_le_bytes { c0 := q, c1 := aspis_core.field.QM31.ZERO } = ok bytes ∧
      aspis_core.field.wide_exact.WideExact.from_le_bytes (Array.to_slice bytes) =
        ok (some { c0 := q, c1 := aspis_core.field.QM31.ZERO }) := by
  set we : aspis_core.field.wide_exact.WideExact := { c0 := q, c1 := aspis_core.field.QM31.ZERO }
  set limbs : Array U32 8#usize := Array.make 8#usize
    [q.c0.a, q.c0.b, q.c1.a, q.c1.b, 0#u32, 0#u32, 0#u32, 0#u32]
  obtain ⟨bytes, hloop, hbytes⟩ := to_le_bytes_loop_spec limbs 8 (Array.repeat 32#usize 0#u8) 0#usize rfl
    (fun k hk => by change k < 0 at hk; omega)
  have hto : aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok bytes := by
    unfold aspis_core.field.wide_exact.WideExact.to_le_bytes
    unfold aspis_core.field.wide_exact.WideExact.to_limbs
    simpa only [we, limbs, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, bind_ok] using hloop
  refine ⟨bytes, hto, ?_⟩
  have hblen : bytes.val.length = 32 := bytes.property
  have hword : ∀ k < 8,
      core.num.U32.from_le_bytes (Array.make 4#usize
        [bytes.val[4 * k]!, bytes.val[4 * k + 1]!, bytes.val[4 * k + 2]!, bytes.val[4 * k + 3]!]) =
        limbs.val[k]! := by
    intro k hk
    have h0 := hbytes k hk 0 (by omega)
    have h1 := hbytes k hk 1 (by omega)
    have h2 := hbytes k hk 2 (by omega)
    have h3 := hbytes k hk 3 (by omega)
    simp only [Nat.add_zero] at h0
    set arr := core.num.U32.to_le_bytes limbs.val[k]!
    have hmk : Array.make 4#usize
        [bytes.val[4 * k]!, bytes.val[4 * k + 1]!, bytes.val[4 * k + 2]!, bytes.val[4 * k + 3]!] = arr := by
      change bytes.val[4 * k]! = arr.val[0]! at h0
      change bytes.val[4 * k + 1]! = arr.val[1]! at h1
      change bytes.val[4 * k + 2]! = arr.val[2]! at h2
      change bytes.val[4 * k + 3]! = arr.val[3]! at h3
      rcases arr with ⟨l⟩
      cases l with | cons a0 l1 =>
      cases l1 with | cons a1 l2 =>
      cases l2 with | cons a2 l3 =>
      cases l3 with | cons a3 l4 =>
      cases l4 with | nil =>
        have hv : (Array.make 4#usize
            [bytes.val[4 * k]!, bytes.val[4 * k + 1]!, bytes.val[4 * k + 2]!, bytes.val[4 * k + 3]!]).val =
            [a0, a1, a2, a3] := by
          trans [bytes.val[4 * k]!, bytes.val[4 * k + 1]!, bytes.val[4 * k + 2]!, bytes.val[4 * k + 3]!]
          · simp
          · simp [h0, h1, h2, h3, Data.ListN.ListN.toList]; exact ⟨rfl, rfl, rfl, rfl⟩
        exact congrArg Std.Array.mk (listN_ext hv)
    rw [hmk]
    exact I3.u32_roundtrip36 limbs.val[k]!
  have hidx_b : ∀ i : Usize, (hi : i.val < 32) →
      Slice.index_usize (Array.to_slice bytes) i = ok bytes.val[i.val]! := by
    intro i hi
    have hil : i.val < bytes.val.length := by omega
    simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hil, List.getElem!_eq_getElem?_getD]
  unfold aspis_core.field.wide_exact.WideExact.from_le_bytes
  have hlen_eq : (Slice.len (Array.to_slice bytes) != aspis_core.field.wide_exact.WideExact.BYTE_LEN) = false := by
    simp only [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    rw [byte_len_val]
    simp [Slice.len, Array.to_slice, hblen]
  simp only [hlen_eq, Bool.false_eq_true, ↓reduceIte]
  repeat (first | rw [hidx_b _ (by decide), bind_ok] | simp only [lift, bind_ok])
  have hw0 := hword 0 (by decide)
  have hw1 := hword 1 (by decide)
  have hw2 := hword 2 (by decide)
  have hw3 := hword 3 (by decide)
  have hw4 := hword 4 (by decide)
  have hw5 := hword 5 (by decide)
  have hw6 := hword 6 (by decide)
  have hw7 := hword 7 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd] at hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
  change aspis_core.field.wide_exact.WideExact.from_limbs
    (Array.make 8#usize [
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[0]!, bytes.val[1]!, bytes.val[2]!, bytes.val[3]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[4]!, bytes.val[5]!, bytes.val[6]!, bytes.val[7]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[8]!, bytes.val[9]!, bytes.val[10]!, bytes.val[11]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[12]!, bytes.val[13]!, bytes.val[14]!, bytes.val[15]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[16]!, bytes.val[17]!, bytes.val[18]!, bytes.val[19]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[20]!, bytes.val[21]!, bytes.val[22]!, bytes.val[23]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[24]!, bytes.val[25]!, bytes.val[26]!, bytes.val[27]!]),
      core.num.U32.from_le_bytes (Array.make 4#usize [bytes.val[28]!, bytes.val[29]!, bytes.val[30]!, bytes.val[31]!])]) = _
  simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  unfold aspis_core.field.wide_exact.WideExact.from_limbs
  have hnotge : ∀ (x : U32), x.val < M31P → ¬ (x >= aspis_core.field.P) := by
    intro x hx hge
    have hge' : aspis_core.field.P.val ≤ x.val := hge
    rw [p_val_eq] at hge'; omega
  have h0 : ¬ (q.c0.a >= aspis_core.field.P) := hnotge q.c0.a cq.1.1
  have h1 : ¬ (q.c0.b >= aspis_core.field.P) := hnotge q.c0.b cq.1.2
  have h2 : ¬ (q.c1.a >= aspis_core.field.P) := hnotge q.c1.a cq.2.1
  have h3 : ¬ (q.c1.b >= aspis_core.field.P) := hnotge q.c1.b cq.2.2
  have hz : ¬ (0#u32 >= aspis_core.field.P) := hnotge 0#u32 (by decide)
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have ha : ¬ PVSourcePort.Reduce.m31Modulus ≤ a.val := by have := cq.1.1; change a.val < PVSourcePort.Reduce.m31Modulus at this; omega
  have hb : ¬ PVSourcePort.Reduce.m31Modulus ≤ b.val := by have := cq.1.2; change b.val < PVSourcePort.Reduce.m31Modulus at this; omega
  have hc : ¬ PVSourcePort.Reduce.m31Modulus ≤ c.val := by have := cq.2.1; change c.val < PVSourcePort.Reduce.m31Modulus at this; omega
  have hd : ¬ PVSourcePort.Reduce.m31Modulus ≤ d.val := by have := cq.2.2; change d.val < PVSourcePort.Reduce.m31Modulus at this; omega
  simp [limbs, Array.index_usize, Array.make, ha, hb, hc, hd, hz,
    we, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO]

#print axioms wide_exact_from_qm31_canon
#print axioms wide_values_total
#print axioms wide_exact_to_le_bytes_roundtrip
end Pin3Con
