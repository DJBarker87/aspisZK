import R2LS8PayloadsProof
import PlatformWord

/-!
# Stage 8 Compact Publication — Values, Semantic Bytes, and Query Openings (`R2LS8PublishCompact`)

Part 1 of discharging `hpub_bytes` (`prover.publish_compact` wire byte equality against
`R2LS8Payload.compactProofBytesOfPublication`):
1. `compact_values_spec`: `compact.compact_values` compacts 32-byte `WideExact` chunks whose
   high 16 bytes are zero into `compactValuesBytes`.
2. `compact_semantic_spec`: `compact.compact_semantic` compacts `built.bytes` into
   `compactSemanticBytes` (7,015 bytes) from `Stage7To8Values.semantic_bytes_eq` +
   `SemanticRowsHighZero`.
3. `y1_high_zero_of_columnsLowOnly`: when `ColumnsLowOnly columnsModel` (true for `lift4` columns),
   every 32-byte chunk of `w8.y1` has zero high 16 bytes.
4. `append_query_openings_spec`: `prover.append_query_openings` appends
   `(assemble8 o op qs).openings.flatMap queryOpeningBytes` (18,304 bytes = 22 × 832 bytes)
   from `hI.c1_values`, `hI.c2_values`, `CommitmentWordsLenOk`, and `w8.val2`/`w8.val3`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8 PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩
local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 29#usize) :=
  ⟨Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-! ## 1. Value Predicates (Real-Payment Invariants) -/

/-- Exact logical payload byte length of each semantic row `0..26` (`r1_wire.row_shape`). -/
def semanticRowSize (r : Nat) : Nat :=
  if r = 2 then 32
  else if r = 14 then 32
  else if 15 ≤ r ∧ r ≤ 24 then 896
  else if r = 25 then 3712
  else if r = 26 then 928
  else 0

/-- Real-payment invariant on semantic rows 14..26: each row payload has the exact `r1_wire.row_shape`
byte length and every 32-byte `WideExact` chunk has zero high 16 bytes (supplied by
`PVSim.Semantic.wide`, which appends `List.replicate 16 0`). -/
def SemanticRowsHighZero (records : List PublishedRecord8) : Prop :=
  ∀ r : Nat, 14 ≤ r → r ≤ 26 →
    (recordPayload records r).length = semanticRowSize r ∧
    ∀ i : Nat, i < semanticRowSize r / 32 →
      ∀ k : Nat, 16 ≤ k → k < 32 →
        (recordPayload records r)[32 * i + k]! = ⟨0, by omega⟩

/-- Real-payment invariant on `columnsModel`: every column entry is lifted from `Q4` (high 4 limbs
zero), supplied by `m5` column lifting `lift4`. -/
def ColumnsLowOnly (columnsModel : Fin 29 → Fin 1024 → E5) : Prop :=
  ∀ (l : Fin 29) (j : Fin 1024) (k : Fin 8), 4 ≤ k.val → (columnsModel l j k).val = 0

/-- Real-payment invariant on a `host_commitment.Commitment`: every stored word vector has length
`2 ^ 20` (supplied by `Commitment.commit` on 2^20-length codewords). -/
def CommitmentWordsLenOk (cc : host_commitment.Commitment) : Prop :=
  ∀ w ∈ cc.words.val,
    match w with
    | .Base v => v.val.length = 2 ^ 20
    | .Secure v => v.val.length = 2 ^ 20

/-! ## 2. Slice / Vec / Array / Scalar Primitive Helpers -/

theorem usize_max_eq64 (_platform : I1.PlatformWord64) : 2 ^ 32 - 1 ≤ Usize.max :=
  PlatformWord.usize_max_ge

theorem usize_size_eq64 (_platform : I1.PlatformWord64) : 2 ^ 32 ≤ Usize.size :=
  PlatformWord.usize_size_ge

theorem usize_add_val_pub (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

theorem usize_mul_val_pub (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b h

theorem lt_uscalar_usize_size_of_le_max {n : Nat} (h : n ≤ Usize.max) :
    n < UScalar.size .Usize := by
  have hm : UScalar.max .Usize = Usize.max := PlatformWord.uscalar_usize_max_eq_usize_max
  have hs := PlatformWord.uscalar_usize_size_ge
  rw [UScalar.max, UScalar.size_def] at *
  omega

theorem usize_add_ok_pub (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val ≤ Usize.max) :
    ∃ r : Usize, a + b = ok r ∧ r.val = a.val + b.val := by
  have hok : a.val + b.val ≤ UScalar.max .Usize := by
    rwa [PlatformWord.uscalar_usize_max_eq_usize_max]
  have hsp := UScalar.add_spec (x := a) (y := b) hok
  obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 hsp
  exact ⟨r, hr, hrv⟩

theorem usize_mul_ok_pub (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val ≤ Usize.max) :
    ∃ r : Usize, a * b = ok r ∧ r.val = a.val * b.val := by
  have hok : a.val * b.val ≤ UScalar.max .Usize := by
    rwa [PlatformWord.uscalar_usize_max_eq_usize_max]
  have hsp := UScalar.mul_spec (x := a) (y := b) hok
  obtain ⟨r, hr, hrv⟩ := I2.spec_to_ok29 hsp
  exact ⟨r, hr, hrv⟩

theorem usize_rem_ok_pub (a b : Usize) (hb : b.val ≠ 0) :
    ∃ r : Usize, a % b = ok r ∧ r.val = a.val % b.val := by
  have hne : (b.val != 0) = true := by simp [hb]
  refine ⟨⟨a.bv % b.bv⟩, ?_, ?_⟩
  · simp [HMod.hMod, UScalar.rem, hne]
  · change (a.bv % b.bv).toNat = a.val % b.val
    exact BitVec.toNat_umod

theorem usize_div_ok_pub (a b : Usize) (hb : b.val ≠ 0) :
    ∃ r : Usize, a / b = ok r ∧ r.val = a.val / b.val := by
  have hbv : b.bv ≠ 0#System.Platform.numBits := by
    intro heq; apply hb; change b.bv.toNat = 0; rw [heq]; simp
  refine ⟨⟨a.bv / b.bv⟩, ?_, ?_⟩
  · simp [HDiv.hDiv, UScalar.div, hbv]
  · change (a.bv / b.bv).toNat = a.val / b.val
    exact BitVec.toNat_udiv

theorem u32_rem_ok_pub (a b : U32) (hb : b.val ≠ 0) :
    ∃ r : U32, a % b = ok r ∧ r.val = a.val % b.val := by
  have hne : (b.val != 0) = true := by simp [hb]
  refine ⟨⟨a.bv % b.bv⟩, ?_, ?_⟩
  · simp [HMod.hMod, UScalar.rem, hne]
  · change (a.bv % b.bv).toNat = a.val % b.val
    exact BitVec.toNat_umod

theorem slice_index_range_u8 {α : Type} (s : Slice α) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ s.val.length) :
    ∃ sub : Slice α,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
        { start := lo, «end» := hi } = ok sub ∧
      sub.val = (s.val.drop lo.val).take (hi.val - lo.val) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · refine ⟨_, rfl, ?_⟩
    simp [Slice.from_val, List.slice, List.take_drop]
  · rename_i h
    exfalso; apply h
    exact ⟨hle, hhi⟩

theorem slice_index_range_to_u8 {α : Type} (s : Slice α) (hi : Usize)
    (hhi : hi.val ≤ s.val.length) :
    ∃ sub : Slice α,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
        { «end» := hi } = ok sub ∧
      sub.val = s.val.take hi.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · refine ⟨_, rfl, ?_⟩
    simp [Slice.from_val, List.slice]
  · rename_i h
    exfalso; apply h
    exact hhi

theorem array_index_range_to_u8 {n : Usize} (a : Array U8 n) (hi : Usize)
    (hhi : hi.val ≤ a.val.length) :
    ∃ sub : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := hi } = ok sub ∧
      sub.val = a.val.take hi.val := by
  unfold core.array.Array.index
  dsimp only [core.ops.index.IndexSlice]
  have hsp := slice_index_range_to_u8 (Array.to_slice a) hi (by simpa [Array.to_slice] using hhi)
  obtain ⟨sub, hsub, hval⟩ := hsp
  exact ⟨sub, hsub, by simpa [Array.to_slice] using hval⟩

theorem vec_extend_from_slice_u8_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : v.val.length + s.val.length ≤ Usize.max) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  have hlt : v.length + s.length ≤ Usize.max := by
    simpa [alloc.vec.Vec.length, Slice.length] using hfit
  simp only [hlt, ↓reduceDIte]
  obtain ⟨l, hl, hv, _⟩ := I2.spec_to_ok29
    (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone) (by intro x _; rfl))
  simp only [hl, bind_ok, bind_tc_ok]
  exact ⟨_, rfl, by simp [hv]⟩

theorem vec_index_usize_pub {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  unfold alloc.vec.Vec.index
  dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
  unfold core.slice.index.Usize.index
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec v.slice i hi)
  rw [hx, hval, getElem!_pos v.val i.val hi]
  rfl

theorem array_index_usize_pub {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < a.val.length) :
    Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a i (by simpa [Array.length] using hi))
  rw [hx, hval, getElem!_pos a.val i.val hi]

theorem array_update_pub {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
  obtain ⟨a', ha', hval⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simpa [Array.length] using hi))
  exact ⟨a', ha', by simpa [Array.set_val_eq] using congrArg Array.val hval⟩

private theorem usize_lt_slice_len_iff {α : Type} (k : Usize) (s : Slice α) :
    (k < Slice.len s) ↔ k.val < s.val.length := by
  change k.val < (Slice.len s).val ↔ k.val < s.val.length
  simp [Slice.len]

/-! ## 3. `compact.compact_values` Specification -/

private theorem high_half_nonzero_loop_false (platform : I1.PlatformWord64)
    (v : Slice U8) (hlen : v.val.length = 32)
    (hzero : ∀ k, 16 ≤ k → k < 32 → v.val[k]! = 0#u8) :
    ∀ (rem : Nat) (k : Usize),
      16 ≤ k.val → k.val + rem = 32 →
      compact.high_half_nonzero_loop v false k = ok false
  | 0, k, _, hkr => by
      have hk32 : k.val = 32 := by omega
      have hnotlt : ¬(k < Slice.len v) := by
        rw [usize_lt_slice_len_iff]; omega
      unfold compact.high_half_nonzero_loop
      rw [loop.eq_def]
      dsimp only [compact.high_half_nonzero_loop.body]
      simp [hnotlt]
  | rem + 1, k, hk16, hkr => by
      have hklt : k.val < 32 := by omega
      have hlt : k < Slice.len v := by
        rw [usize_lt_slice_len_iff]; omega
      have hidx : Slice.index_usize v k = ok v.val[k.val]! := by
        have hklt' : k.val < v.length := by simpa [Slice.length, hlen] using hklt
        obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec v k hklt')
        rw [hx, hval, getElem!_pos v.val k.val (by omega)]
      have hzk : v.val[k.val]! = 0#u8 := hzero k.val hk16 hklt
      have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        PlatformWord.usize_wrapping_add_one k (by omega)
      have hbody : compact.high_half_nonzero_loop.body v false k =
          ok (.cont (false, Usize.wrapping_add k 1#usize)) := by
        unfold compact.high_half_nonzero_loop.body
        simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hzk, bne_self_eq_false, lift,
          bind_tc_eq, bind_ok]
      unfold compact.high_half_nonzero_loop
      rw [loop.eq_def]
      dsimp only
      rw [hbody, bind_ok]
      exact high_half_nonzero_loop_false platform v hlen hzero rem
        (Usize.wrapping_add k 1#usize) (by omega) (by omega)

private theorem compact_values_loop_spec (platform : I1.PlatformWord64)
    (logical : Slice U8) (m : Nat) (hlen : logical.val.length = 32 * m)
    (hzero : ∀ i, i < m → ∀ k, 16 ≤ k → k < 32 → logical.val[32 * i + k]! = 0#u8) :
    ∀ (rem : Nat) (out : alloc.vec.Vec U8) (atPos : Usize),
      atPos.val + 32 * rem = 32 * m →
      atPos.val % 32 = 0 →
      out.val.length + 16 * rem ≤ Usize.max →
      ∃ out' : alloc.vec.Vec U8,
        compact.compact_values_loop logical out false atPos = ok (out', false) ∧
        out'.val = out.val ++
          ((List.range rem).flatMap fun j =>
            (logical.val.drop (atPos.val + 32 * j)).take 16)
  | 0, out, atPos, hat, _, _ => by
      have hnotlt : ¬(atPos < Slice.len logical) := by
        rw [usize_lt_slice_len_iff]; omega
      unfold compact.compact_values_loop
      rw [loop.eq_def]
      dsimp only [compact.compact_values_loop.body]
      simp [hnotlt]
  | rem + 1, out, atPos, hat, hmod, hfit => by
      have h32v : (32#usize).val = 32 := rfl
      have h16v : (16#usize).val = 16 := rfl
      have hlt : atPos < Slice.len logical := by
        rw [usize_lt_slice_len_iff]; omega
      have hlen_le : logical.val.length ≤ Usize.max := logical.property
      have hat32 : (Usize.wrapping_add atPos 32#usize).val = atPos.val + 32 := by
        rw [Usize.wrapping_add_val_eq, h32v]
        exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
      have hat16 : (Usize.wrapping_add atPos 16#usize).val = atPos.val + 16 := by
        rw [Usize.wrapping_add_val_eq, h16v]
        exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_le_max (by omega))
      obtain ⟨s, hs, hsval⟩ := slice_index_range_u8 logical atPos (Usize.wrapping_add atPos 32#usize)
        (by omega) (by rw [hat32, hlen]; omega)
      have hslen : s.val.length = 32 := by
        rw [hsval, List.length_take, List.length_drop, hat32, hlen]; omega
      have hszero : ∀ k, 16 ≤ k → k < 32 → s.val[k]! = 0#u8 := by
        intro k hk16 hk32
        have hlt_s : k < s.val.length := by omega
        rw [getElem!_pos s.val k hlt_s]
        have heq : s.val[k] = logical.val[atPos.val + k]'(by rw [hlen]; omega) := by
          simp [hsval, List.getElem_take, List.getElem_drop]
        rw [heq, ← getElem!_pos logical.val (atPos.val + k) (by rw [hlen]; omega)]
        have hi : atPos.val / 32 < m := by omega
        have hmul : 32 * (atPos.val / 32) = atPos.val := by omega
        have hz := hzero (atPos.val / 32) hi k hk16 hk32
        rwa [hmul] at hz
      have hhigh : compact.high_half_nonzero s = ok false := by
        unfold compact.high_half_nonzero
        exact high_half_nonzero_loop_false platform s hslen hszero 16 16#usize
          (by omega) (by omega)
      obtain ⟨s1, hs1, hs1val⟩ := slice_index_range_u8 logical atPos (Usize.wrapping_add atPos 16#usize)
        (by omega) (by rw [hat16, hlen]; omega)
      have hs1_eq : s1.val = (logical.val.drop atPos.val).take 16 := by
        rw [hs1val, hat16]; simp
      have hs1len : s1.val.length = 16 := by
        rw [hs1_eq, List.length_take, List.length_drop, hlen]; omega
      obtain ⟨out2, hout2, hout2val⟩ := vec_extend_from_slice_u8_spec out s1 (by omega)
      have hbody : compact.compact_values_loop.body logical out false atPos =
          ok (.cont (out2, false, Usize.wrapping_add atPos 32#usize)) := by
        unfold compact.compact_values_loop.body
        simp only [hlt, ↓reduceIte, Bool.false_eq_true, lift, bind_tc_eq, bind_ok,
          hs, hhigh, hs1, hout2]
        rfl
      unfold compact.compact_values_loop
      rw [loop.eq_def]
      dsimp only
      rw [hbody, bind_ok]
      obtain ⟨out', hout', hout'val⟩ := compact_values_loop_spec platform logical m hlen hzero rem
        out2 (Usize.wrapping_add atPos 32#usize)
        (by omega) (by omega) (by rw [hout2val, List.length_append, hs1len]; omega)
      refine ⟨out', hout', ?_⟩
      rw [hout'val, hout2val, hs1_eq, List.append_assoc, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]
      simp only [Nat.mul_zero, Nat.add_zero]
      congr 2
      apply List.flatMap_congr
      intro j _
      rw [hat32]
      have harith : atPos.val + 32 + 32 * j = atPos.val + 32 * (j + 1) := by omega
      rw [harith]

theorem compact_values_spec (platform : I1.PlatformWord64)
    (logical : Slice U8) (out : alloc.vec.Vec U8)
    (hmod : logical.val.length % 32 = 0)
    (hzero : ∀ i, i < logical.val.length / 32 →
      ∀ k, 16 ≤ k → k < 32 → logical.val[32 * i + k]! = 0#u8)
    (hfit : out.val.length + 16 * (logical.val.length / 32) ≤ Usize.max) :
    ∃ out' : alloc.vec.Vec U8,
      compact.compact_values logical out = ok (core.result.Result.Ok (), out') ∧
      out'.val.map sourceByte =
        out.val.map sourceByte ++ compactValuesBytes (logical.val.map sourceByte) ∧
      out'.val.length = out.val.length + 16 * (logical.val.length / 32) := by
  have h32v : (32#usize).val = 32 := rfl
  have h0v : (0#usize).val = 0 := rfl
  set m := logical.val.length / 32
  have hlen : logical.val.length = 32 * m := by omega
  have hrem_ok : Slice.len logical % 32#usize = ok 0#usize := by
    obtain ⟨r, hr, hrval⟩ := usize_rem_ok_pub (Slice.len logical) 32#usize (by omega)
    rw [hr]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hrval, h0v, h32v]
    simpa [Slice.len] using hmod
  obtain ⟨out', hout', hout'val⟩ := compact_values_loop_spec platform logical m hlen hzero
    m out 0#usize (by omega) (by omega) hfit
  have hcomp : compact.compact_values logical out = ok (core.result.Result.Ok (), out') := by
    unfold compact.compact_values
    simp only [hrem_ok, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hout']
    rfl
  have hmap : out'.val.map sourceByte =
      out.val.map sourceByte ++ compactValuesBytes (logical.val.map sourceByte) := by
    rw [hout'val, List.map_append, List.map_flatMap]
    congr 1
    unfold compactValuesBytes
    rw [List.length_map]
    apply List.flatMap_congr
    intro j _
    simp [h0v, List.map_take, List.map_drop]
  have hlen_out : out'.val.length = out.val.length + 16 * m := by
    rw [hout'val, List.length_append]
    congr 1
    have hchunk : ∀ j ∈ List.range m,
        ((logical.val.drop ((0#usize).val + 32 * j)).take 16).length = 16 := by
      intro j hj
      rw [List.mem_range] at hj
      rw [List.length_take, List.length_drop, h0v, hlen]; omega
    rw [List.length_flatMap]
    have hmap16 : (List.range m).map (fun j => ((logical.val.drop ((0#usize).val + 32 * j)).take 16).length) =
        List.replicate m 16 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hchunk i (List.mem_range.mpr (by simpa using hi1))
    rw [hmap16, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  exact ⟨out', hcomp, hmap, hlen_out⟩

/-! ## 5. `w8.y1` High-Half Zero from `ColumnsLowOnly` -/

private def qm31OfQ4 (m : Q4) : aspis_core.field.QM31 :=
  { c0 := { a := U32.ofNatCore (m 0).val (by change (m 0).val < 2 ^ 32; have := (m 0).isLt; omega),
            b := U32.ofNatCore (m 1).val (by change (m 1).val < 2 ^ 32; have := (m 1).isLt; omega) },
    c1 := { a := U32.ofNatCore (m 2).val (by change (m 2).val < 2 ^ 32; have := (m 2).isLt; omega),
            b := U32.ofNatCore (m 3).val (by change (m 3).val < 2 ^ 32; have := (m 3).isLt; omega) } }

private theorem qm31EqQ4_qm31OfQ4 (m : Q4) : qm31EqQ4 (qm31OfQ4 m) m := by
  refine ⟨UScalar.ofNatCore_val_eq _, UScalar.ofNatCore_val_eq _,
          UScalar.ofNatCore_val_eq _, UScalar.ofNatCore_val_eq _⟩

private theorem wideE_in_range_algebraMap_of_high_zero (e : E5)
    (h : ∀ k : Fin 8, 4 ≤ k.val → (e k).val = 0) :
    ∃ q : FieldInstance54.QM31, FieldInstanceVb.ext54 e =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE q := by
  let m : Q4 := fun i => e ⟨i.val, by omega⟩
  let qEm : aspis_core.field.QM31 := qm31OfQ4 m
  let w : aspis_core.field.wide_exact.WideExact := { c0 := qEm, c1 := aspis_core.field.QM31.ZERO }
  have hw_eq : wideExactEqE5 w e := by
    have hq0a : (aspis_core.field.QM31.ZERO.c0.a : U32).val = 0 := by
      unfold aspis_core.field.QM31.ZERO; decide
    have hq0b : (aspis_core.field.QM31.ZERO.c0.b : U32).val = 0 := by
      unfold aspis_core.field.QM31.ZERO; decide
    have hq1a : (aspis_core.field.QM31.ZERO.c1.a : U32).val = 0 := by
      unfold aspis_core.field.QM31.ZERO; decide
    have hq1b : (aspis_core.field.QM31.ZERO.c1.b : U32).val = 0 := by
      unfold aspis_core.field.QM31.ZERO; decide
    intro k
    fin_cases k
    · exact UScalar.ofNatCore_val_eq _
    · exact UScalar.ofNatCore_val_eq _
    · exact UScalar.ofNatCore_val_eq _
    · exact UScalar.ofNatCore_val_eq _
    · exact hq0a.trans (h ⟨4, by omega⟩ (by decide)).symm
    · exact hq0b.trans (h ⟨5, by omega⟩ (by decide)).symm
    · exact hq1a.trans (h ⟨6, by omega⟩ (by decide)).symm
    · exact hq1b.trans (h ⟨7, by omega⟩ (by decide)).symm
  have h1 := absWide_eq_ext54_of_wideExactEqE5 hw_eq
  refine ⟨absQ qEm, ?_⟩
  rw [← h1]
  unfold absWide
  have hz : absQ aspis_core.field.QM31.ZERO = 0 := PVQM31.absQM31_zero
  rw [hz]
  rfl

private theorem ext54_symm_algebraMap_high_zero (q : FieldInstance54.QM31) :
    ∀ k : Fin 8, 4 ≤ k.val →
      (FieldInstanceVb.ext54.symm (algebraMap FieldInstance54.QM31 FieldInstance54.WideE q) k).val = 0 := by
  let m : Q4 := s8Rep54.symm q
  let qEm : aspis_core.field.QM31 := qm31OfQ4 m
  let w : aspis_core.field.wide_exact.WideExact := { c0 := qEm, c1 := aspis_core.field.QM31.ZERO }
  let e : E5 := fun k => if hk : k.val < 4 then m ⟨k.val, hk⟩ else ⟨0, by omega⟩
  have hw_eq : wideExactEqE5 w e := by
    intro k
    fin_cases k
    · exact UScalar.ofNatCore_val_eq _
    · exact UScalar.ofNatCore_val_eq _
    · exact UScalar.ofNatCore_val_eq _
    · exact UScalar.ofNatCore_val_eq _
    · unfold w wideExactLimb aspis_core.field.QM31.ZERO; rfl
    · unfold w wideExactLimb aspis_core.field.QM31.ZERO; rfl
    · unfold w wideExactLimb aspis_core.field.QM31.ZERO; rfl
    · unfold w wideExactLimb aspis_core.field.QM31.ZERO; rfl
  have habsQ : absQ qEm = q := by
    rw [absQ_eq_rep54_of_qm31EqQ4 (qm31EqQ4_qm31OfQ4 m)]
    exact s8Rep54.apply_symm_apply q
  have h1 : algebraMap FieldInstance54.QM31 FieldInstance54.WideE q = FieldInstanceVb.ext54 e := by
    rw [← absWide_eq_ext54_of_wideExactEqE5 hw_eq]
    unfold absWide
    have hz : absQ aspis_core.field.QM31.ZERO = 0 := PVQM31.absQM31_zero
    rw [hz, habsQ]
    rfl
  rw [h1, Equiv.symm_apply_apply]
  intro k hk
  have hnot : ¬(k.val < 4) := by omega
  simp [e, hnot]

private theorem lineBasis_algebraMap (k : Nat) :
    ∀ x : FieldInstance54.QM31,
      PTOP.ProtocolRecords.lineBasis k (algebraMap FieldInstance54.QM31 FieldInstance54.WideE x) =
        algebraMap FieldInstance54.QM31 FieldInstance54.WideE (PTOP.ProtocolRecords.lineBasis k x) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x
    unfold PTOP.ProtocolRecords.lineBasis
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hdiv : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
      have h2x : 2 * algebraMap FieldInstance54.QM31 FieldInstance54.WideE x *
          algebraMap FieldInstance54.QM31 FieldInstance54.WideE x - 1 =
          algebraMap FieldInstance54.QM31 FieldInstance54.WideE (2 * x * x - 1) := by
        simp [map_sub, map_mul, map_ofNat, map_one]
      rw [h2x, ih (k / 2) hdiv]
      split_ifs <;> simp [map_mul]

private theorem circleEval_algebraMap {n : Nat}
    (f : Fin (4 * n) → FieldInstance54.QM31) (x y : FieldInstance54.QM31) :
    PTOP.ProtocolRecords.circleEval (n := n)
      (fun j => algebraMap FieldInstance54.QM31 FieldInstance54.WideE (f j))
      (algebraMap FieldInstance54.QM31 FieldInstance54.WideE x)
      (algebraMap FieldInstance54.QM31 FieldInstance54.WideE y) =
    algebraMap FieldInstance54.QM31 FieldInstance54.WideE
      (PTOP.ProtocolRecords.circleEval (n := n) f x y) := by
  unfold PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.circleChannels
    PTOP.ProtocolRecords.lineEval
  have h2x : 2 * algebraMap FieldInstance54.QM31 FieldInstance54.WideE x *
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE x - 1 =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE (2 * x * x - 1) := by
    simp [map_sub, map_mul, map_ofNat, map_one]
  simp only [h2x, lineBasis_algebraMap, map_sum, map_mul, map_add]

private theorem encodeE23_chunk_high_zero {m : Nat} (v : Fin m → E5)
    (hv : ∀ l : Fin m, ∀ k : Fin 8, 4 ≤ k.val → (v l k).val = 0)
    (i : Nat) (hi : i < m) (k : Nat) (hk16 : 16 ≤ k) (hk32 : k < 32) :
    (PTOP.ComposeArithmetic23P.encodeE23 v).1[32 * i + k]! = ⟨0, by omega⟩ := by
  unfold PTOP.ComposeArithmetic23P.encodeE23
  dsimp only
  have hflat : ∀ (l : Fin m),
      ((List.finRange 8).flatMap (fun j => le (v l j).val 4)).length = 32 := by
    intro l
    rw [List.length_flatMap]
    have : (List.finRange 8).map (fun j => (le (v l j).val 4).length) = List.replicate 8 4 := by
      apply List.ext_getElem <;> simp [le]
    rw [this]; decide
  have hmem_idx : 32 * i + k <
      ((List.finRange m).flatMap (fun l => (List.finRange 8).flatMap (fun j => le (v l j).val 4))).length := by
    rw [List.length_flatMap]
    have : (List.finRange m).map (fun l => ((List.finRange 8).flatMap (fun j => le (v l j).val 4)).length) =
        List.replicate m 32 := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_replicate]
        exact hflat _
    rw [this, List.sum_replicate, smul_eq_mul]; omega
  have hsplit_m : List.finRange m =
      (List.finRange m).take i ++ [⟨i, hi⟩] ++ (List.finRange m).drop (i + 1) := by
    have hlen_fr : (List.finRange m).length = m := List.length_finRange
    have htake : (List.finRange m).take (i + 1) = (List.finRange m).take i ++ [⟨i, hi⟩] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp [List.getElem_finRange]
    rw [← htake, List.take_append_drop]
  have hpref_len : (((List.finRange m).take i).flatMap
      (fun l => (List.finRange 8).flatMap (fun j => le (v l j).val 4))).length = 32 * i := by
    rw [List.length_flatMap]
    have : ((List.finRange m).take i).map (fun l =>
        ((List.finRange 8).flatMap (fun j => le (v l j).val 4)).length) =
        List.replicate i 32 := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_replicate]
        exact hflat _
    rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  rw [getElem!_pos ((List.finRange m).flatMap fun l => (List.finRange 8).flatMap fun j => le (v l j).val 4)
    (32 * i + k) hmem_idx]
  conv_lhs => arg 1; rw [hsplit_m]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by rw [hpref_len, Nat.add_sub_cancel_left, hflat]; exact hk32)]
  simp only [hpref_len, Nat.add_sub_cancel_left]
  set j0 : Nat := k / 4
  have hj0_lt : j0 < 8 := by omega
  have hj0_ge : 4 ≤ j0 := by omega
  have hsplit_8 : List.finRange 8 =
      (List.finRange 8).take j0 ++ [⟨j0, hj0_lt⟩] ++ (List.finRange 8).drop (j0 + 1) := by
    have htake : (List.finRange 8).take (j0 + 1) = (List.finRange 8).take j0 ++ [⟨j0, hj0_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_finRange]
    rw [← htake, List.take_append_drop]
  have hpref8 : (((List.finRange 8).take j0).flatMap
      (fun j => le (v ⟨i, hi⟩ j).val 4)).length = 4 * j0 := by
    rw [List.length_flatMap]
    have : ((List.finRange 8).take j0).map (fun j => (le (v ⟨i, hi⟩ j).val 4).length) =
        List.replicate j0 4 := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_replicate, le, List.length_map, List.length_range]
    rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  conv_lhs => arg 1; rw [hsplit_8]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by rw [hpref8]; simp [le]; omega)]
  have hv0 : (v ⟨i, hi⟩ ⟨j0, hj0_lt⟩).val = 0 := hv ⟨i, hi⟩ ⟨j0, hj0_lt⟩ hj0_ge
  have hle0 : le 0 4 = List.replicate 4 (0 : Fin 256) := rfl
  simp only [hv0, hle0, List.getElem_replicate]
  rfl

theorem y1_high_zero_of_columnsLowOnly (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (H : Hash)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (hlow : ColumnsLowOnly columnsModel)
    (w8 : Stage8PrefixWitness H backend built reserved context) :
    ∀ i, i < (alloc.vec.Vec.deref w8.y1).val.length / 32 →
      ∀ k, 16 ≤ k → k < 32 → (alloc.vec.Vec.deref w8.y1).val[32 * i + k]! = 0#u8 := by
  obtain ⟨hy1_len, hy1_map⟩ := w8_y1_eq_model platform H hI w8
  intro i hi k hk16 hk32
  have hi29 : i < 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hi
    omega
  have hlt : 32 * i + k < w8.y1.val.length := by omega
  have hsb : sourceByte w8.y1.val[32 * i + k]! = ⟨0, by omega⟩ := by
    have hget : (w8.y1.val.map sourceByte)[32 * i + k]! = sourceByte w8.y1.val[32 * i + k]! := by
      rw [getElem!_pos (w8.y1.val.map sourceByte) _ (by rw [List.length_map]; exact hlt),
          getElem!_pos w8.y1.val _ hlt, List.getElem_map]
    rw [← hget, hy1_map]
    apply encodeE23_chunk_high_zero _ _ i hi29 k hk16 hk32
    intro l k' hk'
    have hcol_q : ∀ j : Fin (4 * 256), ∃ q : FieldInstance54.QM31,
        FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j)) =
        algebraMap FieldInstance54.QM31 FieldInstance54.WideE q := fun j =>
      wideE_in_range_algebraMap_of_high_zero _ (hlow l (PTOP.ProtocolRecords.s2Row j))
    choose f hf using hcol_q
    have hce : PTOP.ProtocolRecords.circleEval (n := 256)
        (fun j => FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j)))
        (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.1))
        (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (s8Rep54 m5.z1.2)) =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        (PTOP.ProtocolRecords.circleEval (n := 256) f (s8Rep54 m5.z1.1) (s8Rep54 m5.z1.2)) := by
      have hfun : (fun j => FieldInstanceVb.ext54 (columnsModel l (PTOP.ProtocolRecords.s2Row j))) =
          (fun j => algebraMap FieldInstance54.QM31 FieldInstance54.WideE (f j)) := funext hf
      rw [hfun]
      exact circleEval_algebraMap f (s8Rep54 m5.z1.1) (s8Rep54 m5.z1.2)
    rw [hce]
    exact ext54_symm_algebraMap_high_zero _ k' hk'
  apply UScalar.eq_of_val_eq
  have hv := sourceByte_val w8.y1.val[32 * i + k]!
  have h0 : (0#u8).val = 0 := rfl
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [hsb] at hv; exact hv.symm.trans h0.symm


#print axioms compact_values_spec
#print axioms y1_high_zero_of_columnsLowOnly

end PTOP.R2L.S8
end
