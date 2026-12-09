import R2LStages8

noncomputable section
namespace PTOP.R2L.Facts
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Stages
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Fact 2: `QueriesPostStepMatchesModel` (`R2LStages8.lean:36`) -/

private local instance : Inhabited Pair5 :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

private abbrev Block32 := Array U8 32#usize

private theorem usize_mul_val2 (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b h

private theorem usize_add_val2 (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

private theorem array_index_usize_eq2 {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have hlt : i.val < a.val.length := by simpa [a.property] using hi
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i (by simpa [Array.length] using hlt))
  rw [hx, hval, getElem!_pos a.val i.val hlt]

/-! ### Little-endian 32-byte rank vs 8 `u32` words -/

private def leBytesNat (f : Nat → Nat) (start len : Nat) : Nat :=
  (List.range len).foldr (fun k acc => f (start + k) + 256 * acc) 0

private theorem leBytesNat_succ (f : Nat → Nat) (start len : Nat) :
    leBytesNat f start (len + 1) = f start + 256 * leBytesNat f (start + 1) len := by
  unfold leBytesNat
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
  simp only [Nat.add_zero]
  congr 1; congr 1
  congr 1; funext x y
  congr 1; congr 1; omega

private theorem leBytesNat_add (f : Nat → Nat) (start a b : Nat) :
    leBytesNat f start (a + b) = leBytesNat f start a + 256 ^ a * leBytesNat f (start + a) b := by
  induction a generalizing start with
  | zero => simp [leBytesNat]
  | succ a ih =>
    rw [Nat.succ_add, leBytesNat_succ, leBytesNat_succ, ih (start + 1)]
    have hpow : 256 ^ (a + 1) = 256 * 256 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, show 1 + a = a + 1 by omega]
    omega

private theorem leBytesNat_lt (f : Nat → Nat) (hf : ∀ k, f k < 256) (start len : Nat) :
    leBytesNat f start len < 256 ^ len := by
  induction len generalizing start with
  | zero => simp [leBytesNat]
  | succ len ih =>
    rw [leBytesNat_succ, Nat.pow_succ]
    have h1 := hf start
    have h2 := ih (start + 1)
    omega

private theorem leBytesNat_div_mod (f : Nat → Nat) (hf : ∀ k, f k < 256)
    (j : Nat) (hj : j < 8) :
    (leBytesNat f 0 32 / 2 ^ (32 * j)) % 2 ^ 32 = leBytesNat f (4 * j) 4 := by
  have h1 : leBytesNat f 0 32 = leBytesNat f 0 (4 * j + (32 - 4 * j)) :=
    congrArg (leBytesNat f 0) (by omega)
  have h2 : leBytesNat f (4 * j) (32 - 4 * j) = leBytesNat f (4 * j) (4 + (28 - 4 * j)) :=
    congrArg (leBytesNat f (4 * j)) (by omega)
  rw [h1, leBytesNat_add, Nat.zero_add]
  have hpow : 256 ^ (4 * j) = 2 ^ (32 * j) := by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
    exact congrArg (2 ^ ·) (by omega)
  have hlt1 : leBytesNat f 0 (4 * j) < 2 ^ (32 * j) := by
    rw [← hpow]; exact leBytesNat_lt f hf 0 (4 * j)
  rw [hpow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt1, Nat.zero_add]
  rw [h2, leBytesNat_add]
  have hpow4 : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
  have hlt2 : leBytesNat f (4 * j) 4 < 2 ^ 32 := by
    rw [← hpow4]; exact leBytesNat_lt f hf (4 * j) 4
  rw [hpow4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]

private theorem u32_from_le_bytes_val (b0 b1 b2 b3 : U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
  let n := b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val))
  have hb0 : b0.val < 256 := b0.bv.isLt
  have hb1 : b1.val < 256 := b1.bv.isLt
  have hb2 : b2.val < 256 := b2.bv.isLt
  have hb3 : b3.val < 256 := b3.bv.isLt
  have hn_lt : n < 2 ^ 32 := by dsimp [n]; omega
  have hbv : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv =
      BitVec.ofNat 32 n := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hmk : (Array.make 4#usize [b0, b1, b2, b3]).val = [b0, b1, b2, b3] := rfl
    unfold core.num.U32.from_le_bytes
    rw [BitVec.getElem_cast, ← getElem!_pos _ i (by simp [hi]), BitVec.fromLEBytes_getElem!,
      hmk, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
    have htest : ∀ (x y : Nat) (k : Nat), k < 8 →
        (x + 256 * y).testBit k = x.testBit k := fun x y k hk => by
      rw [Nat.testBit, Nat.testBit, show (256 : Nat) = 2 ^ 8 by norm_num]
      have hdiv : (x + 2 ^ 8 * y) / 2 ^ k = x / 2 ^ k + 2 ^ (8 - k) * y := by
        have hpow : 2 ^ 8 = 2 ^ k * 2 ^ (8 - k) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      have heven : 2 ∣ 2 ^ (8 - k) * y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      obtain ⟨q, hq⟩ := heven
      simp [Nat.and_one_is_mod, hq, Nat.add_mul_mod_self_left]
    have hdiv8 : ∀ (x y : Nat), x < 256 → (x + 256 * y) / 256 = y := fun x y hx => by
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx, Nat.zero_add]
    have htb_shift : ∀ (m r : Nat), m.testBit (r + 8) = (m / 256).testBit r := fun m r => by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_add, Nat.div_div_eq_div_mul, show (2 : Nat) ^ 8 = 256 by norm_num, Nat.mul_comm]
    have hq_cases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases hq_cases with hq | hq | hq | hq
    · have hi8 : i < 8 := by omega
      have hmod : i % 8 = i := Nat.mod_eq_of_lt hi8
      rw [hq, hmod]
      change b0.bv.toNat.testBit i = n.testBit i
      dsimp [n]
      rw [htest b0.val _ i hi8]
      rfl
    · have hi1 : i = (i % 8) + 8 := by omega
      have hlt8 : i % 8 < 8 := Nat.mod_lt i (by omega)
      rw [hq]
      change b1.bv.toNat.testBit (i % 8) = n.testBit i
      rw [hi1, htb_shift]
      dsimp [n]
      rw [hdiv8 b0.val _ hb0, htest b1.val _ (i % 8) hlt8]
      exact congrArg b1.bv.toNat.testBit (by omega)
    · have hi2 : i = (i % 8 + 8) + 8 := by omega
      have hlt8 : i % 8 < 8 := Nat.mod_lt i (by omega)
      rw [hq]
      change b2.bv.toNat.testBit (i % 8) = n.testBit i
      rw [hi2, htb_shift, htb_shift]
      dsimp [n]
      rw [hdiv8 b0.val _ hb0, hdiv8 b1.val _ hb1, htest b2.val _ (i % 8) hlt8]
      exact congrArg b2.bv.toNat.testBit (by omega)
    · have hi3 : i = ((i % 8 + 8) + 8) + 8 := by omega
      rw [hq]
      change b3.bv.toNat.testBit (i % 8) = n.testBit i
      rw [hi3, htb_shift, htb_shift, htb_shift]
      dsimp [n]
      rw [hdiv8 b0.val _ hb0, hdiv8 b1.val _ hb1, hdiv8 b2.val _ hb2]
      exact congrArg b3.bv.toNat.testBit (by omega)
  show (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv.toNat = n
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]

private theorem sourceState_get_val (s : State) (k : Nat) (hk : k < 32) :
    ((sourceState s).val[k]!).val = (s ⟨k, hk⟩).val := by
  have hlen : (sourceState s).val.length = 32 := by
    simpa using (sourceState s).property
  have hsb : (sourceState s).val.map sourceByte = bytes s := sourceState_bytes s
  have hk_lt : k < (sourceState s).val.length := by omega
  have h1 : ((sourceState s).val.map sourceByte)[k]! = (bytes s)[k]! := congrArg (·[k]!) hsb
  rw [getElem!_pos _ k (by simp [hlen, hk]), List.getElem_map] at h1
  have h2 : (bytes s)[k]! = s ⟨k, hk⟩ := by
    rw [getElem!_pos _ k (by simp [bytes, hk])]
    unfold bytes
    rw [List.getElem_ofFn]
  rw [h2] at h1
  have hv := congrArg Fin.val h1
  have hlt256 : ((sourceState s).val[k]).val < 256 := ((sourceState s).val[k]).bv.isLt
  rw [getElem!_pos _ k hk_lt]
  simpa [sourceByte, Nat.mod_eq_of_lt hlt256] using hv

private theorem block_rank_sourceState (platform : I1.PlatformWord64) (s : State) :
    ∃ a : Array U32 8#usize,
      aspis_core.r0_transcript.block_rank (sourceState s) = ok a ∧
      ∀ j, j < 8 → a.val[j]!.val = (Semantic.rank s / 2 ^ (32 * j)) % 2 ^ 32 := by
  have h8v : (8#usize).val = 8 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have h4v : (4#usize).val = 4 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  let f : Nat → Nat := fun k => (s ⟨k % 32, Nat.mod_lt _ (by omega)⟩).val
  have hf_lt : ∀ k, f k < 256 := fun k => (s ⟨k % 32, Nat.mod_lt _ (by omega)⟩).isLt
  have hrank : Semantic.rank s = leBytesNat f 0 32 := by
    unfold Semantic.rank leBytesNat
    simp [f]
  have hspec := core.array.from_fn.spec 8#usize
    aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (sourceState s)
    (fun _ g => g = sourceState s)
    (fun j v => v.val = (Semantic.rank s / 2 ^ (32 * j)) % 2 ^ 32)
    rfl
    (by
      intro i g hi hg
      rw [hg]
      have hi8 : i.val < 8 := by rw [h8v] at hi; exact hi
      let j0 := Usize.wrapping_mul 4#usize i
      have hj0 : j0.val = 4 * i.val := by
        simpa [j0, h4v] using usize_mul_val2 platform 4#usize i (by rw [h4v]; omega)
      let j1 := Usize.wrapping_add j0 1#usize
      have hj1 : j1.val = 4 * i.val + 1 := by
        simpa [j1, hj0, h1v] using usize_add_val2 platform j0 1#usize (by rw [hj0, h1v]; omega)
      let j2 := Usize.wrapping_add j0 2#usize
      have hj2 : j2.val = 4 * i.val + 2 := by
        simpa [j2, hj0, h2v] using usize_add_val2 platform j0 2#usize (by rw [hj0, h2v]; omega)
      let j3 := Usize.wrapping_add j0 3#usize
      have hj3 : j3.val = 4 * i.val + 3 := by
        simpa [j3, hj0, h3v] using usize_add_val2 platform j0 3#usize (by rw [hj0, h3v]; omega)
      have ha0 := array_index_usize_eq2 (sourceState s) j0 (by rw [h32v, hj0]; omega)
      have ha1 := array_index_usize_eq2 (sourceState s) j1 (by rw [h32v, hj1]; omega)
      have ha2 := array_index_usize_eq2 (sourceState s) j2 (by rw [h32v, hj2]; omega)
      have ha3 := array_index_usize_eq2 (sourceState s) j3 (by rw [h32v, hj3]; omega)
      simp only [aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,
        lift, bind_tc_ok, j0, j1, j2, j3, ha0, ha1, ha2, ha3, bind_ok, WP.spec_ok]
      refine ⟨?_, rfl⟩
      rw [u32_from_le_bytes_val, hj0, hj1, hj2, hj3,
        sourceState_get_val s (4 * i.val) (by omega),
        sourceState_get_val s (4 * i.val + 1) (by omega),
        sourceState_get_val s (4 * i.val + 2) (by omega),
        sourceState_get_val s (4 * i.val + 3) (by omega),
        hrank, leBytesNat_div_mod f hf_lt i.val hi8]
      rw [leBytesNat_succ, leBytesNat_succ, leBytesNat_succ, leBytesNat_succ]
      simp [leBytesNat, f, Nat.mod_eq_of_lt (show 4 * i.val < 32 by omega),
        Nat.mod_eq_of_lt (show 4 * i.val + 1 < 32 by omega),
        Nat.mod_eq_of_lt (show 4 * i.val + 2 < 32 by omega),
        Nat.mod_eq_of_lt (show 4 * i.val + 3 < 32 by omega),
        Nat.add_assoc])
  obtain ⟨a, ha, hpost⟩ := I2.spec_to_ok29 hspec
  refine ⟨a, ?_, ?_⟩
  · unfold aspis_core.r0_transcript.block_rank; exact ha
  · intro j hj
    have hlen : a.val.length = 8 := by simpa [h8v] using a.property
    rw [getElem!_pos a.val j (by omega)]
    exact hpost j (by omega)

private theorem query_words_sourceState (platform : I1.PlatformWord64)
    (s : State) :
    ∃ w : Array U32 8#usize,
      aspis_core.r0_transcript.query_words (sourceState s) = ok w ∧
      ∀ j, j < 8 → w.val[j]!.val = (Semantic.rank s / 2 ^ (32 * j)) % 2 ^ 18 := by
  have h8v : (8#usize).val = 8 := rfl
  obtain ⟨a, ha, ha_val⟩ := block_rank_sourceState platform s
  have hqbound : aspis_core.r0_transcript.QUERY_BOUND = ok 262144#u32 := by
    unfold aspis_core.r0_transcript.QUERY_BOUND
    change UScalar.shiftLeft_IScalar 1#u32 18#i32 = ok 262144#u32
    unfold UScalar.shiftLeft_IScalar
    rw [if_pos (by decide)]
    unfold UScalar.shiftLeft
    rw [if_pos (by decide)]
    rfl
  have hspec := core.array.from_fn.spec 8#usize
    aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    a
    (fun _ g => g = a)
    (fun j v => v.val = (Semantic.rank s / 2 ^ (32 * j)) % 2 ^ 18)
    rfl
    (by
      intro i g hi hg
      rw [hg]
      have hi8 : i.val < 8 := by rw [h8v] at hi; exact hi
      have hidx := array_index_usize_eq2 a i (by rw [h8v]; exact hi8)
      simp only [aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,
        hidx, hqbound, lift, bind_ok, WP.spec_ok]
      refine ⟨?_, rfl⟩
      have hand : (a.val[i.val]! &&& Std.U32.wrapping_sub 262144#u32 1#u32).val =
          a.val[i.val]!.val &&& (Std.U32.wrapping_sub 262144#u32 1#u32).val :=
        BitVec.toNat_and _ _
      rw [hand]
      have hmask : (Std.U32.wrapping_sub 262144#u32 1#u32).val = 2 ^ 18 - 1 := by decide
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod, ha_val i.val hi8]
      have hdvd : (2 ^ 18 : Nat) ∣ 2 ^ 32 := ⟨2 ^ 14, by norm_num⟩
      exact Nat.mod_mod_of_dvd _ hdvd)
  obtain ⟨w, hw, hpost⟩ := I2.spec_to_ok29 hspec
  refine ⟨w, ?_, ?_⟩
  · unfold aspis_core.r0_transcript.query_words
    simp only [ha, bind_ok, hw]
  · intro j hj
    have hlen : w.val.length = 8 := by simpa [h8v] using w.property
    rw [getElem!_pos w.val j (by omega)]
    exact hpost j (by omega)

/-! ### `Slice.contains` and `QueryScan.scan_loop` vs `scanWords5` -/

private theorem list_anyM_u32_eq (l : List U32) (x : U32) :
    List.anyM (core.cmp.PartialEqU32.eq x) l = ok (decide (x.val ∈ l.map UScalar.val)) := by
  induction l with
  | nil => simp [List.anyM, pure, Pure.pure]
  | cons y ys ih =>
    simp only [List.anyM, core.cmp.PartialEqU32, bind_tc_ok, List.map_cons, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy; simp [pure, Pure.pure]
    · have hne : x.val ≠ y.val := fun h => hxy (UScalar.eq_of_val_eq h)
      have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp [hbeq, hne, ih]

private theorem slice_contains_u32_eq (s : Slice U32) (x : U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 s x =
      ok (decide (x.val ∈ s.val.map UScalar.val)) :=
  list_anyM_u32_eq s.val x

private theorem array_slice_range_to_u32 (_platform : I1.PlatformWord64)
    (a : Array U32 22#usize) (len : Usize) (hlen : len.val ≤ 22) :
    ∃ s : Slice U32,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U32)) a { «end» := len } = ok s ∧
      s.val = a.val.take len.val := by
  have h22v : (22#usize).val = 22 := rfl
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hle : len.val ≤ a.val.length := by
    have : a.val.length = 22 := by simpa [h22v] using a.property
    omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have hcond : len ≤ (Array.to_slice a).len := by
    show len.val ≤ (Array.to_slice a).len.val
    simpa [Slice.len, Slice.length, Array.val_to_slice] using hle
  have htake_le : (a.val.take len.val).length ≤ Usize.max := by
    simp [List.length_take]; omega
  refine ⟨Slice.from (a.val.take len.val) htake_le, ?_, Slice.from_val _ _⟩
  simp [hcond, Array.val_to_slice, List.slice, hlen]

private theorem query_scan_loop_eq (platform : I1.PlatformWord64)
    (words : Array U32 8#usize) :
    ∀ (k : Nat) (hk : k ≤ 8) (i : Usize) (hi : i.val = 8 - k)
      (scan : aspis_core.r0_transcript.QueryScan)
      (hlen : scan.accepted_len.val ≤ 22)
      (hdraws : scan.draws.val + k ≤ 64),
      let remWords := (List.range k).map (fun j => words.val[i.val + j]!.val)
      let qs0 := (scan.accepted.val.take scan.accepted_len.val).map UScalar.val
      let res := scanWords5 remWords qs0
      ∃ (b : Bool) (scan1 : aspis_core.r0_transcript.QueryScan),
        aspis_core.r0_transcript.QueryScan.scan_loop scan words i = ok (b, scan1) ∧
        b = res.2 ∧
        (scan1.accepted.val.take scan1.accepted_len.val).map UScalar.val = res.1 ∧
        scan1.accepted_len.val = res.1.length ∧
        scan1.accepted_len.val ≤ 22 ∧
        scan1.draws.val ≤ scan.draws.val + k := by
  intro k
  induction k with
  | zero =>
    intro hk i hi scan hlen hdraws
    have h8v : (8#usize).val = 8 := rfl
    have hnotlt : ¬ (i < 8#usize) := by
      intro h; have : i.val < (8#usize).val := h; omega
    have hlen_qs : ((scan.accepted.val.take scan.accepted_len.val).map UScalar.val).length =
        scan.accepted_len.val := by
      have ha22 : scan.accepted.val.length = 22 := by
        have h22v : (22#usize).val = 22 := rfl
        simpa [h22v] using scan.accepted.property
      simp [List.length_take]; omega
    refine ⟨false, scan, ?_, rfl, rfl, hlen_qs.symm, hlen, by omega⟩
    unfold aspis_core.r0_transcript.QueryScan.scan_loop
    rw [loop]
    simp [aspis_core.r0_transcript.QueryScan.scan_loop.body, hnotlt]
  | succ m ih =>
    intro hk i hi scan hlen hdraws
    have h8v : (8#usize).val = 8 := rfl
    have h22v : (22#usize).val = 22 := rfl
    have h64v : (64#usize).val = 64 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hqcount : (aspis_core.r0_transcript.QUERY_COUNT).val = 22 := by
      unfold aspis_core.r0_transcript.QUERY_COUNT; rfl
    have hqmax : (aspis_core.r0_transcript.QUERY_MAX_DRAWS).val = 64 := by
      unfold aspis_core.r0_transcript.QUERY_MAX_DRAWS; rfl
    have hlt : i < 8#usize := by show i.val < (8#usize).val; omega
    have hcand := array_index_usize_eq2 words i (by rw [h8v]; omega)
    have ha22 : scan.accepted.val.length = 22 := by simpa [h22v] using scan.accepted.property
    have hqs_len : ((scan.accepted.val.take scan.accepted_len.val).map UScalar.val).length =
        scan.accepted_len.val := by simp [List.length_take]; omega
    have hrem : (List.range (m + 1)).map (fun j => words.val[i.val + j]!.val) =
        words.val[i.val]!.val :: (List.range m).map (fun j => words.val[(i.val + 1) + j]!.val) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Nat.add_assoc, Nat.add_comm]
    by_cases hfull : scan.accepted_len.val = 22
    · have hfull_eq : scan.accepted_len = aspis_core.r0_transcript.QUERY_COUNT :=
        UScalar.eq_of_val_eq (by omega)
      refine ⟨true, scan, ?_, ?_, ?_, ?_, hlen, by omega⟩
      · unfold aspis_core.r0_transcript.QueryScan.scan_loop
        rw [loop]
        simp [aspis_core.r0_transcript.QueryScan.scan_loop.body, hlt, hcand, hfull_eq]
      · change true = (scanWords5 _ _).2
        rw [hrem]; unfold scanWords5; rw [hqs_len, if_pos hfull]
      · change _ = (scanWords5 _ _).1
        rw [hrem]; unfold scanWords5; rw [hqs_len, if_pos hfull]
      · change scan.accepted_len.val = (scanWords5 _ _).1.length
        rw [hrem]; unfold scanWords5; rw [hqs_len, if_pos hfull]; exact hqs_len.symm
    · have hnotfull : scan.accepted_len ≠ aspis_core.r0_transcript.QUERY_COUNT := fun h =>
        hfull (by rw [congrArg UScalar.val h, hqcount])
      have hnotmax : scan.draws ≠ aspis_core.r0_transcript.QUERY_MAX_DRAWS := fun h => by
        have := congrArg UScalar.val h; omega
      let cand := words.val[i.val]!
      obtain ⟨sl, hsl, hsl_val⟩ := array_slice_range_to_u32 platform scan.accepted scan.accepted_len hlen
      have hcont := slice_contains_u32_eq sl cand
      let draws1 := Usize.wrapping_add scan.draws 1#usize
      have hdraws1 : draws1.val = scan.draws.val + 1 := by
        simpa [draws1, h1v] using usize_add_val2 platform scan.draws 1#usize (by rw [h1v]; omega)
      let i1 := Usize.wrapping_add i 1#usize
      have hi1 : i1.val = i.val + 1 := by
        simpa [i1, h1v] using usize_add_val2 platform i 1#usize (by rw [h1v]; omega)
      by_cases hmem : cand.val ∈ (scan.accepted.val.take scan.accepted_len.val).map UScalar.val
      · have hcont_t : core.slice.Slice.contains core.cmp.PartialEqU32 sl words.val[i.val]! = ok true := by
          rw [hcont, hsl_val]; exact congrArg ok (decide_eq_true hmem)
        let scan_next : aspis_core.r0_transcript.QueryScan :=
          { accepted := scan.accepted, accepted_len := scan.accepted_len, draws := draws1 }
        have hstep : aspis_core.r0_transcript.QueryScan.scan_loop.body words scan i =
            ok (ControlFlow.cont (scan_next, i1)) := by
          unfold aspis_core.r0_transcript.QueryScan.scan_loop.body
          simp only [hlt, ↓reduceIte, hcand, hnotfull, hnotmax, lift, bind_tc_ok, hsl, bind_ok,
            hcont_t, draws1, i1, scan_next]
          rfl
        obtain ⟨b, scan1, hloop1, hb, hqs1, hlen1, hle1, hdr1⟩ :=
          ih (by omega) i1 (by omega) scan_next hlen (by dsimp [scan_next]; omega)
        refine ⟨b, scan1, ?_, ?_, ?_, ?_, hle1, by dsimp [scan_next] at hdr1; omega⟩
        · unfold aspis_core.r0_transcript.QueryScan.scan_loop
          rw [loop]; simp only [hstep, bind_ok]; exact hloop1
        · dsimp only [cand] at hmem
          simp only [hrem, scanWords5, hqs_len, hfull, ↓reduceIte, hmem]
          simpa [scan_next, hi1] using hb
        · dsimp only [cand] at hmem
          simp only [hrem, scanWords5, hqs_len, hfull, ↓reduceIte, hmem]
          simpa [scan_next, hi1] using hqs1
        · dsimp only [cand] at hmem
          simp only [hrem, scanWords5, hqs_len, hfull, ↓reduceIte, hmem]
          simpa [scan_next, hi1] using hlen1
      · have hcont_f : core.slice.Slice.contains core.cmp.PartialEqU32 sl words.val[i.val]! = ok false := by
          rw [hcont, hsl_val]; exact congrArg ok (decide_eq_false hmem)
        have hlen_lt : scan.accepted_len.val < 22 := by omega
        obtain ⟨a1, ha1, ha1_val⟩ := I2.spec_to_ok29
          (Array.update_spec scan.accepted scan.accepted_len words.val[i.val]!
            (by simpa [Array.length, ha22] using hlen_lt))
        let len1 := Usize.wrapping_add scan.accepted_len 1#usize
        have hlen1_v : len1.val = scan.accepted_len.val + 1 := by
          simpa [len1, h1v] using usize_add_val2 platform scan.accepted_len 1#usize (by rw [h1v]; omega)
        let scan_next : aspis_core.r0_transcript.QueryScan :=
          { accepted := a1, accepted_len := len1, draws := draws1 }
        have hstep : aspis_core.r0_transcript.QueryScan.scan_loop.body words scan i =
            ok (ControlFlow.cont (scan_next, i1)) := by
          unfold aspis_core.r0_transcript.QueryScan.scan_loop.body
          simp only [hlt, ↓reduceIte, hcand, hnotfull, hnotmax, lift, bind_tc_ok, hsl, bind_ok,
            hcont_f, Bool.false_eq_true, ha1, draws1, len1, i1, scan_next]
          rfl
        have htake_next : a1.val.take len1.val = scan.accepted.val.take scan.accepted_len.val ++ [cand] := by
          rw [ha1_val, hlen1_v, Array.set_val_eq]
          apply List.ext_getElem
          · simp [List.length_take, ha22]; omega
          · intro idx h1 h2
            simp only [List.getElem_take]
            by_cases hidx : idx = scan.accepted_len.val
            · subst hidx
              have hlen_take : (scan.accepted.val.take scan.accepted_len.val).length = scan.accepted_len.val := by
                rw [List.length_take]; omega
              rw [List.getElem_set_self, List.getElem_append_right (le_of_eq hlen_take)]
              simp [hlen_take, cand]
            · have hidx_lt : idx < scan.accepted_len.val := by
                simp [List.length_take, ha22] at h1; omega
              have hlen_take : (scan.accepted.val.take scan.accepted_len.val).length = scan.accepted_len.val := by
                rw [List.length_take]; omega
              rw [List.getElem_set_ne (Ne.symm hidx),
                List.getElem_append_left (by omega : idx < (scan.accepted.val.take scan.accepted_len.val).length),
                List.getElem_take]
        obtain ⟨b, scan1, hloop1, hb, hqs1, hlen1, hle1, hdr1⟩ :=
          ih (by omega) i1 (by omega) scan_next (by dsimp [scan_next]; omega) (by dsimp [scan_next]; omega)
        have hqs_next : (scan_next.accepted.val.take scan_next.accepted_len.val).map UScalar.val =
            (scan.accepted.val.take scan.accepted_len.val).map UScalar.val ++ [words.val[i.val]!.val] := by
          simp [scan_next, htake_next, cand]
        refine ⟨b, scan1, ?_, ?_, ?_, ?_, hle1, by dsimp [scan_next] at hdr1; omega⟩
        · unfold aspis_core.r0_transcript.QueryScan.scan_loop
          rw [loop]; simp only [hstep, bind_ok]; exact hloop1
        · dsimp only [cand] at hmem
          simp only [hrem, scanWords5, hqs_len, hfull, ↓reduceIte, hmem]
          simpa [hqs_next, hi1] using hb
        · dsimp only [cand] at hmem
          simp only [hrem, scanWords5, hqs_len, hfull, ↓reduceIte, hmem]
          simpa [hqs_next, hi1] using hqs1
        · dsimp only [cand] at hmem
          simp only [hrem, scanWords5, hqs_len, hfull, ↓reduceIte, hmem]
          simpa [hqs_next, hi1] using hlen1

/-! ### `queries_from_pairs_loop` vs `scanPairs5` -/

private theorem range_next_usize (_platform : I1.PlatformWord64) (k e : Usize) (hke : k.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := k, «end» := e } =
      ok (some k, { start := Usize.wrapping_add k 1#usize, «end» := e }) := by
  have he_lt : e.val < UScalar.size .Usize := PlatformWord.usize_val_lt_uscalar_size e
  have hsz_max : UScalar.max .Usize = UScalar.size .Usize - 1 := by
    rw [UScalar.max, UScalar.size_def]
  have h1v : (1#usize).val = 1 := rfl
  have hadd : k.val + (1#usize).val ≤ UScalar.max .Usize := by omega
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdUsize
    core.cmp.impls.PartialOrdUsize.lt core.clone.CloneUsize
  have hcmp : (decide (k.val < e.val)) = true := decide_eq_true hke
  simp only [bind_ok, hcmp, ↓reduceIte, hadd, ↓reduceDIte]
  congr 1; congr 1; congr 1
  apply UScalar.eq_of_val_eq
  have hw : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
    rw [Usize.wrapping_add_val_eq, h1v]
    exact Nat.mod_eq_of_lt (by omega)
  simp [hw, h1v]

private theorem range_next_usize_done (k : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := k, «end» := k } =
      ok (none, { start := k, «end» := k }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  have hcmp : (decide (k.val < k.val)) = false := decide_eq_false (Nat.lt_irrefl k.val)
  simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]

private theorem queries_from_pairs_loop_eq (platform : I1.PlatformWord64)
    (blocks : Array Block32 8#usize)
    (advances : Array Block32 8#usize)
    (pairs : List Pair5) (hpairs_len : pairs.length = 8)
    (hblocks : ∀ j, j < 8 → blocks.val[j]! = sourceState pairs[j]!.squeezed)
    (hadvances : ∀ j, j < 8 → advances.val[j]! = sourceState pairs[j]!.advanced)
    (lastState : Array U8 32#usize) (hlast : lastState = sourceState pairs[7]!.advanced) :
    ∀ (k : Nat) (hk : k ≤ 8) (idx : Usize) (hidx : idx.val = 8 - k)
      (scan : aspis_core.r0_transcript.QueryScan)
      (hlen : scan.accepted_len.val ≤ 22)
      (hdraws : scan.draws.val + 8 * k ≤ 64)
      (fallback : State) (hfb : k = 0 → fallback = pairs[7]!.advanced),
      let qs0 := (scan.accepted.val.take scan.accepted_len.val).map UScalar.val
      let outModel := scanPairs5 (pairs.drop idx.val) qs0 fallback
      ∃ (scan1 : aspis_core.r0_transcript.QueryScan) (st1 : Array U8 32#usize),
        aspis_core.r0_transcript.queries_from_pairs_loop
          { start := idx, «end» := 8#usize } blocks advances scan lastState = ok (scan1, st1) ∧
        match outModel with
        | .exhausted _ => scan1.accepted_len.val ≠ 22
        | .accepted _ sel => scan1.accepted_len.val = 22 ∧ st1 = sourceState sel := by
  intro k
  induction k with
  | zero =>
    intro hk idx hidx scan hlen hdraws fallback hfb
    have h8v : (8#usize).val = 8 := rfl
    have hidx8 : idx = 8#usize := UScalar.eq_of_val_eq (by omega)
    have hdrop : pairs.drop idx.val = [] := List.drop_of_length_le (by omega)
    have hqs_len : ((scan.accepted.val.take scan.accepted_len.val).map UScalar.val).length =
        scan.accepted_len.val := by
      have ha22 : scan.accepted.val.length = 22 := by
        have h22v : (22#usize).val = 22 := rfl
        simpa [h22v] using scan.accepted.property
      simp [List.length_take]; omega
    refine ⟨scan, lastState, ?_, ?_⟩
    · unfold aspis_core.r0_transcript.queries_from_pairs_loop
      rw [loop]
      simp [aspis_core.r0_transcript.queries_from_pairs_loop.body, hidx8, range_next_usize_done]
    · simp only [hdrop, scanPairs5, hqs_len]
      by_cases heq : scan.accepted_len.val = 22
      · rw [if_pos heq]
        exact ⟨heq, by rw [hlast, hfb rfl]⟩
      · rw [if_neg heq]
        exact heq
  | succ m ih =>
    intro hk idx hidx scan hlen hdraws fallback _
    have h8v : (8#usize).val = 8 := rfl
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hidx_lt : idx.val < 8 := by omega
    have hnext := range_next_usize platform idx 8#usize (by rw [h8v]; exact hidx_lt)
    have hblk_idx := array_index_usize_eq2 blocks idx (by rw [h8v]; exact hidx_lt)
    have hblk_eq : blocks.val[idx.val]! = sourceState pairs[idx.val]!.squeezed := hblocks idx.val hidx_lt
    obtain ⟨words, hwords, hwords_val⟩ :=
      query_words_sourceState platform pairs[idx.val]!.squeezed
    obtain ⟨b, scan1, hscan1, hb, hqs1, hlen1, hle1, hdr1⟩ :=
      query_scan_loop_eq platform words 8 (by omega) 0#usize (by omega) scan hlen (by omega)
    have hwords_eq : (List.range 8).map (fun j => words.val[(0#usize).val + j]!.val) =
        queryWords5 pairs[idx.val]!.squeezed := by
      unfold queryWords5
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range]
        rw [h0v, Nat.zero_add]
        exact hwords_val j (by simpa using hj1)
    have hscan_call : aspis_core.r0_transcript.QueryScan.scan scan blocks.val[idx.val]! =
        ok (b, scan1) := by
      unfold aspis_core.r0_transcript.QueryScan.scan
      rw [hblk_eq, hwords, bind_ok]
      exact hscan1
    have hdrop : pairs.drop idx.val = pairs[idx.val]! :: pairs.drop (idx.val + 1) := by
      rw [getElem!_pos pairs idx.val (by omega), List.drop_eq_getElem_cons (by omega)]
    rw [hwords_eq] at hb hqs1 hlen1
    by_cases hbt : b = true
    · have hadv_idx := array_index_usize_eq2 advances idx (by rw [h8v]; exact hidx_lt)
      have hadv_eq : advances.val[idx.val]! = sourceState pairs[idx.val]!.advanced :=
        hadvances idx.val hidx_lt
      have hv2 : (scanWords5 (queryWords5 pairs[idx.val]!.squeezed)
          ((scan.accepted.val.take scan.accepted_len.val).map UScalar.val)).2 = true :=
        hb.symm.trans hbt
      have hv1_len : (scanWords5 (queryWords5 pairs[idx.val]!.squeezed)
          ((scan.accepted.val.take scan.accepted_len.val).map UScalar.val)).1.length = 22 := by
        have htrue_len : ∀ ws qs, (scanWords5 ws qs).2 = true → (scanWords5 ws qs).1.length = 22 := by
          intro ws
          induction ws with
          | nil => intro qs h; simp [scanWords5] at h
          | cons w ws ihw =>
            intro qs h
            unfold scanWords5 at h ⊢
            by_cases heq : qs.length = 22
            · simp [heq]
            · simp only [heq, ↓reduceIte] at h ⊢
              exact ihw _ h
        exact htrue_len _ _ hv2
      refine ⟨scan1, advances.val[idx.val]!, ?_, ?_⟩
      · unfold aspis_core.r0_transcript.queries_from_pairs_loop
        rw [loop]
        have hbody : aspis_core.r0_transcript.queries_from_pairs_loop.body blocks advances lastState
            { start := idx, «end» := 8#usize } scan =
            ok (ControlFlow.done (scan1, advances.val[idx.val]!)) := by
          unfold aspis_core.r0_transcript.queries_from_pairs_loop.body
          simp only [hnext, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hblk_idx, hscan_call, hbt,
            ↓reduceIte, hadv_idx]
        simp [hbody]
      · simp only [hdrop, scanPairs5, hv2, ↓reduceIte]
        exact ⟨hlen1.trans hv1_len, hadv_eq⟩
    · have hbf : b = false := Bool.eq_false_iff.mpr hbt
      have hv2 : (scanWords5 (queryWords5 pairs[idx.val]!.squeezed)
          ((scan.accepted.val.take scan.accepted_len.val).map UScalar.val)).2 = false :=
        hb.symm.trans hbf
      let idx1 := Usize.wrapping_add idx 1#usize
      have hidx1 : idx1.val = idx.val + 1 := by
        simpa [idx1, h1v] using usize_add_val2 platform idx 1#usize (by rw [h1v]; omega)
      have hstep : aspis_core.r0_transcript.queries_from_pairs_loop.body blocks advances lastState
          { start := idx, «end» := 8#usize } scan =
          ok (ControlFlow.cont ({ start := idx1, «end» := 8#usize }, scan1)) := by
        unfold aspis_core.r0_transcript.queries_from_pairs_loop.body
        simp only [hnext, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hblk_idx, hscan_call, hbf,
          Bool.false_eq_true, ↓reduceIte, idx1]
      obtain ⟨scan2, st2, hloop2, hout2⟩ :=
        ih (by omega) idx1 (by omega) scan1 hle1 (by omega) pairs[idx.val]!.advanced
          (by intro hm0; congr 1; congr 1; omega)
      refine ⟨scan2, st2, ?_, ?_⟩
      · unfold aspis_core.r0_transcript.queries_from_pairs_loop
        rw [loop]; simp only [hstep, bind_ok]; exact hloop2
      · simp only [hdrop, scanPairs5, hv2, Bool.false_eq_true, ↓reduceIte]
        simpa [hqs1, hidx1] using hout2

/-! ### `WideExact.from_m31` always succeeds on any `U32` -/

private theorem wide_exact_from_m31_ok (u : U32) :
    ∃ we : aspis_core.field.wide_exact.WideExact,
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u = ok we := by
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hp_ne : (2147483647#u32).val ≠ 0 := by decide
  have hm31 : ∀ x : U32, ∃ y : U32, x % aspis_core.field.P = ok y := fun x => by
    rw [hp]
    obtain ⟨y, hy, _⟩ := I2.spec_to_ok29 (U32.rem_spec hp_ne (x := x))
    exact ⟨y, hy⟩
  obtain ⟨y0, hy0⟩ := hm31 u
  obtain ⟨y1, hy1⟩ := hm31 y0
  obtain ⟨y2, hy2⟩ := hm31 0#u32
  refine ⟨{ c0 := { c0 := { a := y1, b := y2 }, c1 := { a := y2, b := y2 } },
            c1 := aspis_core.field.QM31.ZERO }, ?_⟩
  unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.CM31.from_m31
    aspis_core.field.QM31.from_cm31
    aspis_core.field.CM31.ZERO
    aspis_core.field.M31.ZERO
    aspis_core.field.wide_exact.WideExact.from_qm31
    aspis_core.field.wide_exact.canonical_qm31
    aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
  simp [hy0, hy1, hy2, bind_ok]

/-! ### Main theorem for Fact 2: `QueriesPostStepMatchesModel` -/

/-- Fact 2 proved: for EVERY oracle `H`, state `s`, and `payload`, when `blocks15` and `blocks16`
hold the 8 `(squeezed, advanced)` states of `queryAnswers5 H s payload`, `QueriesPostStepMatchesModel`
holds (using only `PlatformWord64` and the stdlib contract `ArrayMapQueryWords8` for opaque `Array.map`). -/
theorem queries_post_step_matches_model (platform : I1.PlatformWord64)
    (H : Hash) (s : State) (payload : Bytes)
    (blocks15 : Array Block32 8#usize)
    (blocks16 : Array Block32 8#usize)
    (h15 : ∀ j, j < 8 → blocks15.val[j]! = sourceState (queryAnswers5 H s payload).pairs[j]!.squeezed)
    (h16 : ∀ j, j < 8 → blocks16.val[j]! = sourceState (queryAnswers5 H s payload).pairs[j]!.advanced) :
    QueriesPostStepMatchesModel H s payload blocks15 blocks16 := by
  have h8v : (8#usize).val = 8 := rfl
  have h7v : (7#usize).val = 7 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have h22v : (22#usize).val = 22 := rfl
  have hqcount : (aspis_core.r0_transcript.QUERY_COUNT).val = 22 := by
    unfold aspis_core.r0_transcript.QUERY_COUNT; rfl
  let q := queryAnswers5 H s payload
  have hpairs_len : q.pairs.length = 8 := pairsAnswers5_length H 8 q.absorbed
  have hadv7 : Array.index_usize blocks16 7#usize = ok blocks16.val[7]! := by
    simpa [h7v] using array_index_usize_eq2 blocks16 7#usize (by rw [h7v, h8v]; omega)
  have hdef : ∃ scan0 : aspis_core.r0_transcript.QueryScan,
      aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default = ok scan0 ∧
      scan0.accepted_len.val = 0 ∧ scan0.draws.val = 0 := by
    unfold aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default
      core.default.DefaultArray.default
    simp only [bind_tc_ok, bind_ok]
    exact ⟨_, rfl, h0v, h0v⟩
  obtain ⟨scan0, hscan0, hlen0, hdraws0⟩ := hdef
  have hlast : blocks16.val[7]! = sourceState q.pairs[7]!.advanced := h16 7 (by omega)
  obtain ⟨scan1, st1, hloop, hmatch⟩ :=
    queries_from_pairs_loop_eq platform blocks15 blocks16 q.pairs hpairs_len h15 h16
      blocks16.val[7]! hlast 8 (by omega) 0#usize (by omega) scan0 (by omega) (by omega)
      q.absorbed (by omega)
  have hq0_empty : (scan0.accepted.val.take scan0.accepted_len.val).map UScalar.val = [] := by
    simp [hlen0]
  have hdrop0 : q.pairs.drop (0#usize).val = q.pairs := by simp [h0v]
  simp only [hdrop0, hq0_empty] at hmatch
  have hqout : q.outcome = scanPairs5 q.pairs [] q.absorbed := rfl
  cases hout : q.outcome with
  | exhausted pos =>
    rw [← hqout, hout] at hmatch
    have hnot22 : scan1.accepted_len ≠ aspis_core.r0_transcript.QUERY_COUNT := fun h =>
      hmatch (by rw [congrArg UScalar.val h, hqcount])
    have hqfp : aspis_core.r0_transcript.queries_from_pairs blocks15 blocks16 =
        ok (core.result.Result.Err (aspis_core.transcript.QuerySampleError.DrawLimitExhausted
          scan1.accepted_len aspis_core.r0_transcript.QUERY_MAX_DRAWS)) := by
      unfold aspis_core.r0_transcript.queries_from_pairs
      simp only [hscan0, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hadv7, hloop,
        aspis_core.r0_transcript.QueryScan.finish, hnot22, ↓reduceIte, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, q]
    refine ⟨core.result.Result.Err verifier.Error.Transcript,
      { state := sourceState q.absorbed, hash := H }, ?_, ?_⟩
    · unfold queriesPostStep
      simp only [hadv7, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hqfp, core.result.Result.map_err,
        transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError,
        transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError.call_once,
        bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      rfl
    · dsimp only [q] at hout
      rw [hout]; exact ⟨verifier.Error.Transcript, rfl⟩
  | accepted pos sel =>
    rw [← hqout, hout] at hmatch
    obtain ⟨hacc22, hst1⟩ := hmatch
    have h22eq : scan1.accepted_len = aspis_core.r0_transcript.QUERY_COUNT :=
      UScalar.eq_of_val_eq (by omega)
    have hqfp : aspis_core.r0_transcript.queries_from_pairs blocks15 blocks16 =
        ok (core.result.Result.Ok (scan1.accepted, st1)) := by
      unfold aspis_core.r0_transcript.queries_from_pairs
      simp only [hscan0, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hadv7, hloop,
        aspis_core.r0_transcript.QueryScan.finish, h22eq, ↓reduceIte, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    have hidx_ok : ∀ (k : Usize), k.val < 22 →
        ∃ u, Array.index_usize scan1.accepted k = ok u := fun k hk =>
      ⟨scan1.accepted.val[k.val]!, array_index_usize_eq2 scan1.accepted k (by rw [h22v]; exact hk)⟩
    have hstep_ok : ∀ {α : Type} (k : Usize) (hk : k.val < 22) (next : Result α),
        (do let u ← Array.index_usize scan1.accepted k
            let we ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u
            trace.value 5#u16 k we
            next) = next := fun k hk next => by
      obtain ⟨u, hu⟩ := hidx_ok k hk
      obtain ⟨we, hwe⟩ := wide_exact_from_m31_ok u
      simp [hu, hwe, trace.value]
    refine ⟨core.result.Result.Ok scan1.accepted, { state := st1, hash := H }, ?_, ?_⟩
    · unfold queriesPostStep
      simp only [hadv7, bind_tc_eq, bind_ok, Aeneas.Std.uncurry, hqfp, core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch]
      repeat rw [hstep_ok _ (by decide)]
    · dsimp only [q] at hout
      rw [hout]
      exact ⟨⟨scan1.accepted, rfl⟩, by rw [hst1]⟩

#print axioms queries_post_step_matches_model
end PTOP.R2L.Facts
end
