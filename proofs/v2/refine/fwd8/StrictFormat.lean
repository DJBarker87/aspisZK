import GeomDec.Soundness

/-!
# Strict Canonical Decoder Bridge for `parseProof` and `format` (`fwd8.StrictFormat`)

Bridges `GeomDec/Decoder.lean`'s strict canonical byte decoders (`decodeM31Strict`, `decodeFStrict`,
`decodeGStrict`, `decodeC1LeafStrict`, `decodeC2LeafStrict`, `decodeFoldLeafStrict`) directly to
`P9/Wire.lean`'s `format`, `wordsOK`, `openingsAt`, and `parseProof`, and connects the strictly
decoded leaf values to `v2ScaledLayout`:

1. `wordsOK_decodeM31Strict`, `wordsOK_decodeFStrict`, `wordsOK_decodeGStrict`: any canonical
   `wordsOK` byte region decodes via the strict decoders and agrees identically with `readF`/`readG`.
2. `format_strict_openings`: `format x` implies that for every opening `j : Fin 21`, all three
   leaves `(c1, c2, fold) := openingsAt x j` pass `decodeC1LeafStrict`, `decodeC2LeafStrict`, and
   `decodeFoldLeafStrict`, and their strictly decoded coordinates agree identically with
   `v2ScaledLayout.c1`, `v2ScaledLayout.c2` (after `dFactor` scaling), and `v2ScaledLayout.fold`.
3. `parseProof_strict_openings`: `parseProof t b x claims stops pubBytes = some z` implies
   `format x` and therefore strict canonical decoding on all 21 opened leaves.
4. Explicit rejection lemmas for malformed lengths, tags, and non-canonical limbs on whole leaves.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Refine.Fwd8

open V2.Sound
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.GeomDec

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: `wordsOK` implies strict canonical decoding (`decodeM31Strict`, `decodeFStrict`, `decodeGStrict`) -/

theorem wordsOK_decodeM31Strict {bs : Bytes} {n : ℕ} (hok : wordsOK bs n)
    {i : ℕ} (hi : i < n / 4) :
    decodeM31Strict bs (4 * i) = some (u32Le bs (4 * i) : M) := by
  unfold decodeM31Strict
  have hlen : 4 * i + 4 ≤ bs.length := by rw [hok.1]; omega
  have hlt : u32Le bs (4 * i) < p := hok.2 i hi
  rw [ite_eq_left ⟨hlen, hlt⟩]

theorem wordsOK_decodeFStrict {bs : Bytes} {n : ℕ} (hok : wordsOK bs n)
    {off : ℕ} (hdvd : 4 ∣ off) (hlen : off + 20 ≤ n) :
    decodeFStrict bs off = some (readF (bs.drop off) 0) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hcond : 4 * q + 20 ≤ bs.length ∧ ∀ k : Fin 5, u32Le bs (4 * q + 4 * k.val) < p := by
    refine ⟨by rw [hok.1]; omega, fun k => ?_⟩
    have hidx : 4 * q + 4 * k.val = 4 * (q + k.val) := by omega
    rw [hidx]
    exact hok.2 (q + k.val) (by omega)
  unfold decodeFStrict decodeFCoordsStrict
  rw [ite_eq_left hcond]
  simp only [Option.map_some]
  congr 1
  unfold readF
  congr 1
  funext k
  simp only [u32Le_eq_word, Payload.word, List.getElem?_drop, Nat.mul_zero, Nat.zero_add,
    Nat.add_assoc]

theorem wordsOK_decodeGStrict {bs : Bytes} {n : ℕ} (hok : wordsOK bs n)
    {off : ℕ} (hdvd : 4 ∣ off) (hlen : off + 40 ≤ n) :
    decodeGStrict bs off = some (readG (bs.drop off) 0) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hcond : 4 * q + 40 ≤ bs.length ∧
      ∀ (j : Fin 2) (k : Fin 5), u32Le bs (4 * q + 20 * j.val + 4 * k.val) < p := by
    refine ⟨by rw [hok.1]; omega, fun j k => ?_⟩
    have hidx : 4 * q + 20 * j.val + 4 * k.val = 4 * (q + 5 * j.val + k.val) := by omega
    rw [hidx]
    exact hok.2 (q + 5 * j.val + k.val) (by omega)
  unfold decodeGStrict decodeGCoordsStrict
  rw [ite_eq_left hcond]
  simp only [Option.map_some]
  congr 1
  unfold readG
  congr 1
  funext j k
  simp only [u32Le_eq_word, Payload.word, List.getElem?_drop, Nat.mul_zero, Nat.zero_add,
    Nat.add_assoc]

/-! ### Part 2: `format x` implies strict C1, C2, and folded leaf decoding on all 21 openings -/

private theorem u32Le_tag_slice_salt (t0 t1 : UInt8) (payload salt : Bytes)
    {off : ℕ} (hoff : off + 4 ≤ payload.length) :
    u32Le ([t0, t1] ++ payload ++ salt) (2 + off) = u32Le payload off := by
  rw [List.append_assoc]
  have h2 : (2 : ℕ) = ([t0, t1] : Bytes).length := rfl
  rw [h2, u32Le_append_right, u32Le_append_left payload salt hoff]

private theorem u32Le_slice_eq (x : Bytes) (start len off : ℕ)
    (hoff : off + 4 ≤ len) :
    u32Le (slice x start len) off = u32Le x (start + off) := by
  unfold u32Le slice
  have hget (d : ℕ) (hd : off + d < len) :
      ((x.drop start).take len)[off + d]? = x[start + off + d]? := by
    rw [List.getElem?_take_of_lt hd, List.getElem?_drop, Nat.add_assoc]
  have h0 : ((x.drop start).take len)[off]? = x[start + off]? := by
    simpa using hget 0 (by omega)
  rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

/-- `format x` guarantees that for every opening `j : Fin 21`, all three wire leaves in
`openingsAt x j` pass `GeomDec/Decoder.lean`'s strict canonical decoders, and the decoded values
agree identically with `v2ScaledLayout` (modulo `dFactor` on C1 and C2). -/
theorem format_strict_openings {x : Bytes} (hf : format x) (j : Fin 21) :
    let leaves := openingsAt x j
    (∃ vals salt, decodeC1LeafStrict leaves.1 = some (vals, salt) ∧ salt.length = 32 ∧
      ∀ (u : Line₁) (s : Lane),
        (v2ScaledLayout.c1 u leaves.1 s).1 = (fun col => dFactor u s * (vals s).1 col) ∧
        (v2ScaledLayout.c1 u leaves.1 s).2 =
          V2.Sound.Geom.bHom (dFactor u s) * Payload.quinticBasis.symm (vals s).2) ∧
    (∃ vals salt, decodeC2LeafStrict leaves.2.1 = some (vals, salt) ∧ salt.length = 32 ∧
      ∀ (u : Line₁) (s : Lane) (h : Fin 2),
        v2ScaledLayout.c2 u leaves.2.1 s h =
          V2.Sound.Geom.bHom (dFactor u s) * Payload.quinticBasis.symm (vals s h)) ∧
    (∃ vals salt, decodeFoldLeafStrict leaves.2.2 = some (vals, salt) ∧ salt.length = 32 ∧
      ∀ (v : Line₂) (s : Lane),
        v2ScaledLayout.fold v leaves.2.2 s = Payload.limbs.symm (vals s)) := by
  intro leaves
  have hlen : x.length = 65372 := hf.1
  obtain ⟨hc12, hfold⟩ := hf.2.2 j.val j.isLt
  set o := 12952 + 928 * j.val
  have hlen512 : (slice x o 512).length = 512 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen160_c2 : (slice x (o + 512) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen160_f : (slice x (o + 736) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen32_1 : (slice x (o + 672) 32).length = 32 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen32_2 : (slice x (o + 704) 32).length = 32 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen32_f : (slice x (o + 896) 32).length = 32 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  refine ⟨?_, ?_, ?_⟩
  · -- C1 leaf (546 bytes, tag `[0x10, 0x71]`)
    have hc1_len : leaves.1.length = 546 := by
      change ([0x10, 0x71] ++ slice x o 512 ++ slice x (o + 672) 32).length = 546
      simp only [List.length_append, List.length_cons, List.length_nil, hlen512, hlen32_1]
    have hc1_tag : leaves.1.take 2 = [0x10, 0x71] := rfl
    have hc1_base : ∀ (s : Lane) (col : Fin 27),
        u32Le leaves.1 (2 + 128 * s.val + 4 * col.val) < p := by
      intro s col
      change u32Le ([0x10, 0x71] ++ slice x o 512 ++ slice x (o + 672) 32)
        (2 + 128 * s.val + 4 * col.val) < p
      rw [show 2 + 128 * s.val + 4 * col.val = 2 + (128 * s.val + 4 * col.val) by omega,
        u32Le_tag_slice_salt _ _ _ _ (by rw [hlen512]; omega),
        u32Le_slice_eq _ _ _ _ (by omega)]
      have hidx : o + (128 * s.val + 4 * col.val) = o + 4 * (32 * s.val + col.val) := by omega
      rw [hidx, ← u32Le_slice_eq x o 672 (4 * (32 * s.val + col.val)) (by omega)]
      exact hc12.2 (32 * s.val + col.val) (by omega)
    have hc1_mask : ∀ (s : Lane) (k : Fin 5),
        u32Le leaves.1 (2 + 128 * s.val + 108 + 4 * k.val) < p := by
      intro s k
      change u32Le ([0x10, 0x71] ++ slice x o 512 ++ slice x (o + 672) 32)
        (2 + 128 * s.val + 108 + 4 * k.val) < p
      rw [show 2 + 128 * s.val + 108 + 4 * k.val = 2 + (128 * s.val + 108 + 4 * k.val) by omega,
        u32Le_tag_slice_salt _ _ _ _ (by rw [hlen512]; omega),
        u32Le_slice_eq _ _ _ _ (by omega)]
      have hidx : o + (128 * s.val + 108 + 4 * k.val) =
          o + 4 * (32 * s.val + 27 + k.val) := by omega
      rw [hidx, ← u32Le_slice_eq x o 672 (4 * (32 * s.val + 27 + k.val)) (by omega)]
      exact hc12.2 (32 * s.val + 27 + k.val) (by omega)
    refine ⟨fun s => (fun col => (u32Le leaves.1 (2 + 128 * s.val + 4 * col.val) : M),
        fun k => (u32Le leaves.1 (2 + 128 * s.val + 108 + 4 * k.val) : M)),
      leaves.1.drop 514, ?_, ?_, ?_⟩
    · unfold decodeC1LeafStrict
      rw [ite_eq_left ⟨hc1_len, hc1_tag, hc1_base, hc1_mask⟩]
    · rw [List.length_drop, hc1_len]
    · intro u s
      exact ⟨rfl, rfl⟩
  · -- C2 leaf (194 bytes, tag `[0x10, 0xf1]`)
    have hc2_len : leaves.2.1.length = 194 := by
      change ([0x10, 0xf1] ++ slice x (o + 512) 160 ++ slice x (o + 704) 32).length = 194
      simp only [List.length_append, List.length_cons, List.length_nil, hlen160_c2, hlen32_2]
    have hc2_tag : leaves.2.1.take 2 = [0x10, 0xf1] := rfl
    have hc2_ok : ∀ (s : Lane) (h : Fin 2) (k : Fin 5),
        u32Le leaves.2.1 (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p := by
      intro s h k
      change u32Le ([0x10, 0xf1] ++ slice x (o + 512) 160 ++ slice x (o + 704) 32)
        (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p
      rw [show 2 + 40 * s.val + 20 * h.val + 4 * k.val =
            2 + (40 * s.val + 20 * h.val + 4 * k.val) by omega,
        u32Le_tag_slice_salt _ _ _ _ (by rw [hlen160_c2]; omega),
        u32Le_slice_eq _ _ _ _ (by omega)]
      have hidx : o + 512 + (40 * s.val + 20 * h.val + 4 * k.val) =
          o + 4 * (128 + 10 * s.val + 5 * h.val + k.val) := by omega
      rw [hidx, ← u32Le_slice_eq x o 672 (4 * (128 + 10 * s.val + 5 * h.val + k.val)) (by omega)]
      exact hc12.2 (128 + 10 * s.val + 5 * h.val + k.val) (by omega)
    refine ⟨fun s h k => (u32Le leaves.2.1 (2 + 40 * s.val + 20 * h.val + 4 * k.val) : M),
      leaves.2.1.drop 162, ?_, ?_, ?_⟩
    · unfold decodeC2LeafStrict
      rw [ite_eq_left ⟨hc2_len, hc2_tag, hc2_ok⟩]
    · rw [List.length_drop, hc2_len]
    · intro u s h
      rfl
  · -- Folded leaf (194 bytes, tag `[0x10, 0x72]`)
    have hf_len : leaves.2.2.length = 194 := by
      change ([0x10, 0x72] ++ slice x (o + 736) 160 ++ slice x (o + 896) 32).length = 194
      simp only [List.length_append, List.length_cons, List.length_nil, hlen160_f, hlen32_f]
    have hf_tag : leaves.2.2.take 2 = [0x10, 0x72] := rfl
    have hf_ok : ∀ (s : Lane) (h : Fin 2) (k : Fin 5),
        u32Le leaves.2.2 (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p := by
      intro s h k
      change u32Le ([0x10, 0x72] ++ slice x (o + 736) 160 ++ slice x (o + 896) 32)
        (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p
      rw [show 2 + 40 * s.val + 20 * h.val + 4 * k.val =
            2 + (40 * s.val + 20 * h.val + 4 * k.val) by omega,
        u32Le_tag_slice_salt _ _ _ _ (by rw [hlen160_f]; omega),
        u32Le_slice_eq _ _ _ _ (by omega)]
      have hidx : o + 736 + (40 * s.val + 20 * h.val + 4 * k.val) =
          (o + 736) + 4 * (10 * s.val + 5 * h.val + k.val) := by omega
      rw [hidx, ← u32Le_slice_eq x (o + 736) 160 (4 * (10 * s.val + 5 * h.val + k.val)) (by omega)]
      exact hfold.2 (10 * s.val + 5 * h.val + k.val) (by omega)
    refine ⟨fun s h k => (u32Le leaves.2.2 (2 + 40 * s.val + 20 * h.val + 4 * k.val) : M),
      leaves.2.2.drop 162, ?_, ?_, ?_⟩
    · unfold decodeFoldLeafStrict
      rw [ite_eq_left ⟨hf_len, hf_tag, hf_ok⟩]
    · rw [List.length_drop, hf_len]
    · intro v s
      rfl

theorem parseProof_implies_format {Q : ℕ} {t : Exchange.Trace}
    {b : Exchange.Strict.Script Q}
    {x claims pubBytes : Bytes} {stops : Stops} {z : Digest}
    (ok : parseProof t b x claims stops pubBytes = some z) : format x := by
  unfold parseProof at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨u, gu, _⟩ := ok
  by_contra hnf
  have hbad : ¬(pubBytes.length = 2037 ∧ format x) := fun h => hnf h.2
  simp [guard, hbad] at gu

/-- Direct bridge from `parseProof` success to strict canonical leaf decoding on all 21 openings. -/
theorem parseProof_strict_openings {Q : ℕ} {t : Exchange.Trace}
    {b : Exchange.Strict.Script Q}
    {x claims pubBytes : Bytes} {stops : Stops} {z : Digest}
    (ok : parseProof t b x claims stops pubBytes = some z) (j : Fin 21) :
    let leaves := openingsAt x j
    (decodeC1LeafStrict leaves.1).isSome ∧
    (decodeC2LeafStrict leaves.2.1).isSome ∧
    (decodeFoldLeafStrict leaves.2.2).isSome := by
  obtain ⟨⟨_, _, h1, _, _⟩, ⟨_, _, h2, _, _⟩, ⟨_, _, h3, _, _⟩⟩ :=
    format_strict_openings (parseProof_implies_format ok) j
  exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩

/-! ### Part 3: Explicit whole-leaf strict rejection lemmas (closing `REFEREE-GEOMDEC.md` Finding 2) -/

theorem decodeC1LeafStrict_reject_len {x : Bytes} (h : x.length ≠ 546) :
    decodeC1LeafStrict x = none := by
  unfold decodeC1LeafStrict; exact ite_eq_right fun hc => h hc.1

theorem decodeC1LeafStrict_reject_tag {x : Bytes} (h : x.take 2 ≠ [0x10, 0x71]) :
    decodeC1LeafStrict x = none := by
  unfold decodeC1LeafStrict; exact ite_eq_right fun hc => h hc.2.1

theorem decodeC2LeafStrict_reject_len {x : Bytes} (h : x.length ≠ 194) :
    decodeC2LeafStrict x = none := by
  unfold decodeC2LeafStrict; exact ite_eq_right fun hc => h hc.1

theorem decodeC2LeafStrict_reject_tag {x : Bytes} (h : x.take 2 ≠ [0x10, 0xf1]) :
    decodeC2LeafStrict x = none := by
  unfold decodeC2LeafStrict; exact ite_eq_right fun hc => h hc.2.1

theorem decodeFoldLeafStrict_reject_len {x : Bytes} (h : x.length ≠ 194) :
    decodeFoldLeafStrict x = none := by
  unfold decodeFoldLeafStrict; exact ite_eq_right fun hc => h hc.1

theorem decodeFoldLeafStrict_reject_tag {x : Bytes} (h : x.take 2 ≠ [0x10, 0x72]) :
    decodeFoldLeafStrict x = none := by
  unfold decodeFoldLeafStrict; exact ite_eq_right fun hc => h hc.2.1

#print axioms wordsOK_decodeM31Strict
#print axioms wordsOK_decodeFStrict
#print axioms wordsOK_decodeGStrict
#print axioms format_strict_openings
#print axioms parseProof_implies_format
#print axioms parseProof_strict_openings
#print axioms decodeC1LeafStrict_reject_len
#print axioms decodeC1LeafStrict_reject_tag
#print axioms decodeC2LeafStrict_reject_len
#print axioms decodeC2LeafStrict_reject_tag
#print axioms decodeFoldLeafStrict_reject_len
#print axioms decodeFoldLeafStrict_reject_tag

end V2.Refine.Fwd8
