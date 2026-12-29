import nkwallet.join.ProverBaseNK
import nkwallet.join.OrdinarySampleNK

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic AspisV2ProverPin8.aspis_core.field.quintic AspisV2ProverPin8.aspis_core.field.decic
open AspisV2Prover.f5w24_verify AspisV2ProverPin8.f5w24_verify AspisV2ProverPin8.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section

/-! ## Prover-side transcript order refinement

Proves that the Aeneas-emitted transcript functions used by the prover — `TranscriptF5.{new,
absorb, block, scalar_f, scalar_g}`, `f5w24_format.encode_record_f5`,
`f5w24_prover.commit_helpers.absorb_sample`, and `f5w24_verify.sample_ood_f_simul` — hash the
exact byte sequences and follow the exact state transition order of `P9/Transcript.lean`
and the verifier-side `PreparedF5W24`.
-/

private theorem list_set_append_right {α : Type} (l₁ l₂ : List α) (i : ℕ) (x : α)
    (h : l₁.length ≤ i) :
    (l₁ ++ l₂).set i x = l₁ ++ l₂.set (i - l₁.length) x := by
  rw [List.set_append, ite_eq_right (fun hc => by omega)]

private theorem monad_bind_ok_t {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

/-- The 33-byte P3 domain separator of `TranscriptF5.new`. -/
def transcriptP3Domain : Bytes :=
  "UNPROVED:V2:F5G:PRIVATE-SALTED:P3".toUTF8.data.toList

theorem transcriptP3Domain_eq :
    bytes (Array.make 33#usize [
      85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
      50#u8, 58#u8, 70#u8, 53#u8, 71#u8, 58#u8, 80#u8, 82#u8, 73#u8, 86#u8,
      65#u8, 84#u8, 69#u8, 45#u8, 83#u8, 65#u8, 76#u8, 84#u8, 69#u8, 68#u8,
      58#u8, 80#u8, 51#u8]).val = transcriptP3Domain := by
  unfold transcriptP3Domain; decide

/-- Headline refinement for `TranscriptF5.new` on `Variant.S2`: hashes
`"UNPROVED:V2:F5G:PRIVATE-SALTED:P3" ++ [2] ++ semantic_state`, matching `P9.Transcript.reseedAt`. -/
theorem transcript_new_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (sem_state : Block) :
    TranscriptF5.new inst hash sem_state transport.Variant.S2 =
      Result.ok { state := O (transcriptP3Domain ++ [2] ++ octets (value sem_state)), hash } := by
  have htag : transport.Variant.tag transport.Variant.S2 = Result.ok 2#u8 := rfl
  unfold TranscriptF5.new
  rw [bind_lift, htag, bind_ok]
  simp only [bind_lift, hO.1, key_three, Array.val_to_slice, transcriptP3Domain_eq, octets_value,
    bind_ok]
  rfl

/-- Transcript frame bytes: `[0, 160 + row] ++ le32 payload.len ++ payload`. -/
def transcriptFrame (row : U8) (payload : Slice U8) : Bytes :=
  [0, (160 + row.val).toUInt8] ++ le32 payload.val.length ++ bytes payload.val

def transcriptAbsorbKey (state : Block) (row : U8) (payload : Slice U8) : Bytes :=
  octets (value state) ++ transcriptFrame row payload

private theorem wrapping_add_160_byte (row : U8) :
    byte (U8.wrapping_add 160#u8 row) = (160 + row.val).toUInt8 := by
  apply UInt8.toNat_inj.mp
  unfold byte
  simp only [UInt8.toNat_ofNat', Nat.toUInt8]
  rw [U8.wrapping_add_val_eq, UScalar.size_def]
  have hlt : (U8.wrapping_add 160#u8 row).val < 256 := by
    rw [U8.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_lt _ (by decide)
  rw [U8.wrapping_add_val_eq, UScalar.size_def] at hlt
  change ((160 + row.val) % 256) % 256 = (160 + row.val) % 256
  exact Nat.mod_eq_of_lt hlt

/-- Headline refinement for `TranscriptF5.absorb`: matches `P9.Transcript.absorb` byte-for-byte. -/
theorem transcript_absorb_refines {H : Type} (inst : aspis_core.digest.Digest32 H)
    (O : Bytes → Block) (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2^32) :
    TranscriptF5.absorb inst st row payload =
      Result.ok { st with state := O (transcriptAbsorbKey st.state row payload) } := by
  obtain ⟨a, back, ea, ca, ra⟩ := prefix_copy (Array.repeat 38#usize 0#u8) (by decide) st.state
  let x := back (Array.to_slice st.state)
  obtain ⟨y, ey, ry⟩ := set_byte x 32#usize 0#u8 (by decide)
  obtain ⟨z, ez, rz⟩ := set_byte y 33#usize (U8.wrapping_add 160#u8 row) (by decide)
  let w := UScalar.cast .U32 (Slice.len payload)
  let wle := core.num.U32.to_le_bytes w
  obtain ⟨b, set, eb, cb, rb⟩ := range_copy z 34#usize 38#usize wle
    (by decide) (by decide) (by decide)
  let hdr4 := set (Array.to_slice wle)
  have hw : w.val = payload.val.length :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change payload.val.length < 2^32; exact hlen)
  have hx_val : x.val = st.state.val ++ List.replicate 6 0#u8 := by
    change (back (Array.to_slice st.state)).val = _
    change (back (Array.to_slice st.state)).val = st.state.val ++ (Array.repeat 38#usize 0#u8).val.drop 32 at ra
    rw [ra, Array.repeat_val, List.drop_replicate]; rfl
  have hy_val : y.val = st.state.val ++ (0#u8 :: List.replicate 5 0#u8) := by
    rw [ry, hx_val]
    have hsl : st.state.val.length = 32 := st.state.property
    rw [list_set_append_right _ _ _ _ (by change st.state.val.length ≤ 32; omega)]
    have hsub : (32#usize).val - st.state.val.length = 0 := by change 32 - st.state.val.length = 0; omega
    rw [hsub]; rfl
  have hz_val : z.val = st.state.val ++ [0#u8, U8.wrapping_add 160#u8 row] ++ List.replicate 4 0#u8 := by
    rw [rz, hy_val]
    have hsl : st.state.val.length = 32 := st.state.property
    rw [list_set_append_right _ _ _ _ (by change st.state.val.length ≤ 33; omega)]
    have hsub : (33#usize).val - st.state.val.length = 1 := by change 33 - st.state.val.length = 1; omega
    rw [hsub]; simp [List.append_assoc]
  have hhdr_val : hdr4.val = st.state.val ++ [0#u8, U8.wrapping_add 160#u8 row] ++ wle.val := by
    change (set (Array.to_slice wle)).val = _
    change (set (Array.to_slice wle)).val = z.val.take 34 ++ wle.val ++ z.val.drop 38 at rb
    rw [rb, hz_val]
    have hlen34 : (st.state.val ++ [0#u8, U8.wrapping_add 160#u8 row]).length = 34 := by
      simp [st.state.property]
    have hlen38 : (st.state.val ++ [0#u8, U8.wrapping_add 160#u8 row] ++ List.replicate 4 0#u8).length = 38 := by
      simp [st.state.property]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hhdr_bytes : bytes hdr4.val =
      octets (value st.state) ++ [0, (160 + row.val).toUInt8] ++ le32 payload.val.length := by
    rw [hhdr_val, bytes_append, bytes_append, octets_value, word_bytes, hw]
    simp only [bytes, List.map_cons, List.map_nil, wrapping_add_160_byte]
    rfl
  unfold TranscriptF5.absorb
  dsimp only [x, w, wle] at ey ez eb cb
  simp only [ea, ca, ey, ez, eb, cb, Aeneas.Std.uncurry, bind_ok, bind_lift,
    core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq, hO.2, key_one, key_two,
    Array.val_to_slice]
  split_ifs with hemp
  · have hnil : payload.val = [] := List.length_eq_zero_iff.mp hemp
    change Result.ok { st with state := O (bytes hdr4.val) } = _
    rw [hhdr_bytes]
    simp only [transcriptAbsorbKey, transcriptFrame, hnil, bytes, List.map_nil, List.append_nil,
      List.append_assoc]
  · change Result.ok { st with state := O (bytes hdr4.val ++ bytes payload.val) } = _
    rw [hhdr_bytes]
    simp only [transcriptAbsorbKey, transcriptFrame, List.append_assoc]

/-- Headline refinement for `TranscriptF5.block`: absorbs `(row, payload)` to `d`, draws
`O (d ++ [1])`, and advances state to `O (d ++ [2])`, matching `P9.Transcript.tripleAt`. -/
theorem transcript_block_refines {H : Type} (inst : aspis_core.digest.Digest32 H)
    (O : Bytes → Block) (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2^32) :
    let d := O (transcriptAbsorbKey st.state row payload)
    TranscriptF5.block inst st row payload =
      Result.ok (O (octets (value d) ++ [1]),
        { st with state := O (octets (value d) ++ [2]) }) := by
  dsimp only
  let d := O (transcriptAbsorbKey st.state row payload)
  obtain ⟨a, back, ea, ca, ra⟩ := prefix_copy (Array.repeat 33#usize 0#u8) (by decide) d
  let x := back (Array.to_slice d)
  obtain ⟨y, ey, ry⟩ := set_byte x 32#usize 1#u8 (by decide)
  obtain ⟨z, ez, rz⟩ := set_byte y 32#usize 2#u8 (by decide)
  have hx_val : x.val = d.val ++ [0#u8] := by
    change (back (Array.to_slice d)).val = _
    change (back (Array.to_slice d)).val = d.val ++ (Array.repeat 33#usize 0#u8).val.drop 32 at ra
    rw [ra, Array.repeat_val, List.drop_replicate]; rfl
  have hy_bytes : bytes y.val = octets (value d) ++ [1] := by
    rw [ry, hx_val, list_set_append_right _ _ _ _ (by rw [d.property])]
    have hsub : (32#usize).val - d.val.length = 0 := by rw [d.property]; rfl
    rw [hsub]; simp only [List.set, bytes_append, octets_value]; rfl
  have hz_bytes : bytes z.val = octets (value d) ++ [2] := by
    rw [rz, ry, List.set_set, hx_val, list_set_append_right _ _ _ _ (by rw [d.property])]
    have hsub : (32#usize).val - d.val.length = 0 := by rw [d.property]; rfl
    rw [hsub]; simp only [List.set, bytes_append, octets_value]; rfl
  unfold TranscriptF5.block
  rw [transcript_absorb_refines inst O st hO row payload hlen, bind_ok]
  dsimp only [x, d] at ca ey
  simp only [ea, ca, ey, ez, Aeneas.Std.uncurry, bind_ok, bind_lift, hO.2, key_one,
    Array.val_to_slice, hy_bytes, hz_bytes]
  rfl

/-- Headline refinement for `TranscriptF5.scalar_f` (`nonzero = false`, used for rows 31 and 35):
returns canonical `q : Quintic` matching `RO.reduce sampleBasis (value (O (d ++ [1])))`
and advances state to `O (d ++ [2])`. -/
theorem transcript_scalar_f_refines {H : Type} (inst : aspis_core.digest.Digest32 H)
    (O : Bytes → Block) (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2^32) :
    let d := O (transcriptAbsorbKey st.state row payload)
    let blk := O (octets (value d) ++ [1])
    ∃ q : Quintic,
      TranscriptF5.scalar_f inst st row payload false =
        Result.ok (q, { st with state := O (octets (value d) ++ [2]) }) ∧
      CanonF q ∧ absF q = RO.reduce sampleBasis (value blk) := by
  dsimp only
  let d := O (transcriptAbsorbKey st.state row payload)
  let blk := O (octets (value d) ++ [1])
  obtain ⟨q, hq, hcan, habs⟩ := ordinary_sample_f_refines blk
  refine ⟨q, ?_, hcan, habs⟩
  unfold TranscriptF5.scalar_f
  rw [transcript_block_refines inst O st hO row payload hlen, bind_ok]
  dsimp only [blk, d] at hq
  change Std.bind (ordinary_sample_f _) (fun q1 => Result.ok (q1, _)) = _
  rw [hq, bind_ok]

/-- Helper for slicing `buf[..k]` of an `n`-byte array (`k ≤ n`). -/
private theorem slice_range_to_k {n : Usize} (buf : Array U8 n) (k : Usize) (hk : k.val ≤ n.val) :
    ∃ s : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) buf { «end» := k } =
      Result.ok s ∧ s.val = buf.val.take k.val := by
  have hlen : buf.val.length = n.val := buf.property
  have hle : k.val ≤ buf.val.length := by omega
  have hmax : (List.slice 0 k.val (Array.to_slice buf).val).length ≤ Usize.max := by
    have hb : n.val ≤ Usize.max := by
      have h1 : n.val < 2 ^ System.Platform.numBits := n.hBounds
      have h2 : Usize.max = 2 ^ System.Platform.numBits - 1 := by
        cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]
      omega
    rw [Array.val_to_slice, List.slice, List.drop_zero, List.length_take]; omega
  refine ⟨Slice.from (List.slice 0 k.val (Array.to_slice buf).val) hmax, ?_, ?_⟩
  · unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
      core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index
    have hlt : k.val ≤ (Array.to_slice buf).length := by
      change k.val ≤ (Array.to_slice buf).val.length
      rw [Array.val_to_slice]; exact hle
    simp only [hlt, ↓reduceIte]
  · simp [List.slice, Array.val_to_slice]

/-- Headline refinement for `TranscriptF5.scalar_g` (`nonzero = false`, used for rows 32 and 33):
absorbs `(row, payload)` to `d`, draws 512-bit pair `(O (d ++ [1, 0]), O (d ++ [1, 1]))`
reduced via `ordinary_sample_g`, and advances state to `O (d ++ [2])`, matching `P9.Transcript.foldAt`. -/
theorem transcript_scalar_g_refines {H : Type} (inst : aspis_core.digest.Digest32 H)
    (O : Bytes → Block) (st : TranscriptF5 H) (hO : DigestSpec inst st.hash O)
    (row : U8) (payload : Slice U8) (hlen : payload.val.length < 2^32) :
    let d := O (transcriptAbsorbKey st.state row payload)
    let b0 := O (octets (value d) ++ [1, 0])
    let b1 := O (octets (value d) ++ [1, 1])
    ∃ g : Decic,
      TranscriptF5.scalar_g inst st row payload false =
        Result.ok (g, { st with state := O (octets (value d) ++ [2]) }) ∧
      CanonG g ∧
      absG g = algebraMap F G (RO.reduce sampleBasis (value b0)) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (value b1)) := by
  dsimp only
  let d := O (transcriptAbsorbKey st.state row payload)
  let b0 := O (octets (value d) ++ [1, 0])
  let b1 := O (octets (value d) ++ [1, 1])
  obtain ⟨a, back, ea, ca, ra⟩ := prefix_copy (Array.repeat 34#usize 0#u8) (by decide) d
  let buf1 := back (Array.to_slice d)
  obtain ⟨buf2, eb2, rb2⟩ := set_byte buf1 32#usize 1#u8 (by decide)
  obtain ⟨buf3, eb3, rb3⟩ := set_byte buf2 33#usize 0#u8 (by decide)
  obtain ⟨buf4, eb4, rb4⟩ := set_byte buf3 33#usize 1#u8 (by decide)
  obtain ⟨buf5, eb5, rb5⟩ := set_byte buf4 32#usize 2#u8 (by decide)
  obtain ⟨s7, es7, rs7⟩ := slice_range_to_k buf5 33#usize (by decide)
  have h1 : buf1.val = d.val ++ [0#u8, 0#u8] := by
    change (back (Array.to_slice d)).val = _
    change (back (Array.to_slice d)).val = d.val ++ (Array.repeat 34#usize 0#u8).val.drop 32 at ra
    rw [ra, Array.repeat_val, List.drop_replicate]; rfl
  have h2 : buf2.val = d.val ++ [1#u8, 0#u8] := by
    rw [rb2, h1, list_set_append_right _ _ _ _ (by rw [d.property])]
    have hs : (32#usize).val - d.val.length = 0 := by rw [d.property]; rfl
    rw [hs]; rfl
  have h3 : buf3.val = d.val ++ [1#u8, 0#u8] := by
    rw [rb3, h2, list_set_append_right _ _ _ _ (by rw [d.property]; decide)]
    have hs : (33#usize).val - d.val.length = 1 := by rw [d.property]; rfl
    rw [hs]; rfl
  have h4 : buf4.val = d.val ++ [1#u8, 1#u8] := by
    rw [rb4, h3, list_set_append_right _ _ _ _ (by rw [d.property]; decide)]
    have hs : (33#usize).val - d.val.length = 1 := by rw [d.property]; rfl
    rw [hs]; rfl
  have h5 : buf5.val = d.val ++ [2#u8, 1#u8] := by
    rw [rb5, h4, list_set_append_right _ _ _ _ (by rw [d.property])]
    have hs : (32#usize).val - d.val.length = 0 := by rw [d.property]; rfl
    rw [hs]; rfl
  have hb3 : bytes buf3.val = octets (value d) ++ [1, 0] := by
    rw [h3, bytes_append, octets_value]; rfl
  have hb4 : bytes buf4.val = octets (value d) ++ [1, 1] := by
    rw [h4, bytes_append, octets_value]; rfl
  have hs7_bytes : bytes s7.val = octets (value d) ++ [2] := by
    rw [rs7, h5, List.take_append, List.take_of_length_le (by rw [d.property]; decide)]
    have hs : (33#usize).val - d.val.length = 1 := by rw [d.property]; rfl
    rw [hs, bytes_append, octets_value]; rfl
  obtain ⟨g, hg, hcan, habs⟩ := ordinary_sample_g_refines b0 b1
  refine ⟨g, ?_, hcan, habs⟩
  unfold TranscriptF5.scalar_g
  rw [transcript_absorb_refines inst O st hO row payload hlen, bind_ok]
  dsimp only [buf1, d] at ca eb2
  dsimp only [b0, b1] at hg
  simp only [ea, ca, eb2, eb3, eb4, eb5, es7, Aeneas.Std.uncurry, bind_ok, bind_lift, hO.2,
    key_one, Array.val_to_slice, hb3, hb4, hs7_bytes, Bool.false_eq_true, ↓reduceIte, hg]
  rfl

private theorem list_clone_u8 : ∀ l : List U8,
    ∃ s' : { l' : List U8 // l'.length = l.length },
      List.clone core.clone.CloneU8.clone l = Result.ok s' ∧ s'.val = l
  | [] => ⟨⟨[], rfl⟩, rfl, rfl⟩
  | x :: xs => by
    obtain ⟨s', hs'_ok, hs'_val⟩ := list_clone_u8 xs
    refine ⟨⟨x :: s'.val, by simp [s'.property]⟩, ?_, by simp [hs'_val]⟩
    unfold List.clone List.mapM_with_length
    have hx : liftFun1 core.clone.impls.CloneU8.clone x = Result.ok x := by
      simp [liftFun1, core.clone.impls.CloneU8.clone]
    unfold List.clone at hs'_ok
    rw [hs'_ok, monad_bind_ok_t]
    dsimp only
    rw [hx, monad_bind_ok_t]
    rfl

private theorem vec_extend_u8 (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok v' ∧
      v'.val = v.val ++ s.val := by
  obtain ⟨s', hs'_ok, hs'_val⟩ := list_clone_u8 s.val
  have hlen : v.length + s.length ≤ Usize.max := h
  refine ⟨alloc.vec.Vec.from (v.val ++ s'.val) (by simpa [s'.property] using hlen), ?_, ?_⟩
  · unfold alloc.vec.Vec.extend_from_slice
    simp only [hlen, ↓reduceDIte, hs'_ok, monad_bind_ok_t]
  · change (Slice.from (v.val ++ s'.val) _).val = v.val ++ s.val
    simp [hs'_val]

/-- Headline refinement for `f5w24_format.encode_record_f5`: when `row_shape_f5 row = some (tag, size)`
and `payload.len = size` (`size + 5 ≤ Usize.max`, `size < 2^32`), emits `[tag] ++ le32 size ++ payload`. -/
theorem encode_record_f5_refines (row : U8) (tag : U8) (size : Usize) (payload : Slice U8)
    (hshape : row_shape_f5 row = Result.ok (some (tag, size)))
    (hlen : payload.val.length = size.val) (hsize : size.val < 2^32)
    (hmax : size.val + 5 ≤ Usize.max) :
    ∃ v : alloc.vec.Vec U8,
      encode_record_f5 row payload = Result.ok (core.result.Result.Ok v) ∧
      bytes v.val = [byte tag] ++ le32 size.val ++ bytes payload.val := by
  have hcast : (UScalar.cast .U32 size).val = size.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change size.val < 2^32; exact hsize)
  have hneq : ¬ (Slice.len payload != size) := by
    have heq : Slice.len payload = size := UScalar.val_eq_imp _ _ hlen
    simp [heq]
  have hpush : ∃ v1 : alloc.vec.Vec U8,
      alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_add 5#usize size)) tag =
        Result.ok v1 ∧ v1.val = [tag] := by
    refine ⟨alloc.vec.Vec.from [tag] (by change 1 ≤ Usize.max; omega), ?_, rfl⟩
    unfold alloc.vec.Vec.push alloc.vec.Vec.with_capacity
    have hlt : decide ((alloc.vec.Vec.new U8).val.length + 1 ≤ U32.max) = true := by
      simp [alloc.vec.Vec.new, U32.max_eq]
    simp only [hlt, Bool.true_or, ↓reduceDIte]
    rfl
  obtain ⟨v1, hv1_ok, hv1_val⟩ := hpush
  let wle := core.num.U32.to_le_bytes (UScalar.cast .U32 size)
  have hwle_len : wle.val.length = 4 := wle.property
  obtain ⟨v2, hv2_ok, hv2_val⟩ := vec_extend_u8 v1 (Array.to_slice wle)
    (by rw [hv1_val, Array.val_to_slice, hwle_len]; simp; omega)
  obtain ⟨v3, hv3_ok, hv3_val⟩ := vec_extend_u8 v2 payload
    (by rw [hv2_val, hv1_val, Array.val_to_slice, hlen]; simp [hwle_len]; omega)
  refine ⟨v3, ?_, ?_⟩
  · unfold encode_record_f5
    rw [hshape, bind_ok]
    change (if (Slice.len payload != size) = true then
      Result.ok (core.result.Result.Err verifier.Error.Semantic)
      else Std.bind (lift (Usize.wrapping_add 5#usize size)) fun i1 =>
        Std.bind (alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 i1) tag) fun out1 =>
        Std.bind (lift (UScalar.cast .U32 size)) fun i2 =>
        Std.bind (lift (core.num.U32.to_le_bytes i2)) fun a =>
        Std.bind (lift (Array.to_slice a)) fun s =>
        Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s) fun out2 =>
        Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 payload) fun out3 =>
        Result.ok (core.result.Result.Ok out3)) = _
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, bind_lift, hv1_ok, bind_ok]
    dsimp only [wle] at hv2_ok
    rw [hv2_ok, bind_ok, hv3_ok, bind_ok]
  · rw [hv3_val, hv2_val, hv1_val, Array.val_to_slice, bytes_append, bytes_append, word_bytes, hcast]
    rfl

/-- Headline refinement for `commit_helpers.absorb_sample` (semantic rows 0..26): given a valid
encoded record `rec` from `encode_record_f5`, hashes `st ++ [0, 160 + row] ++ rec` to `absorbed`,
draws `O (absorbed ++ [1])` reduced via `ordinary_sample_f`, advances state to `O (absorbed ++ [2])`,
and appends `rec` to `buf` — matching `P9.Transcript.tripleAt`. -/
theorem commit_helpers_absorb_sample_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (row : U8) (payload : Slice U8) (st : Block) (buf rec : alloc.vec.Vec U8)
    (hrec : encode_record_f5 row payload = Result.ok (core.result.Result.Ok rec))
    (buf1 : alloc.vec.Vec U8)
    (hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf (alloc.vec.Vec.deref rec) =
      Result.ok buf1) :
    let absorbed := O (octets (value st) ++ [0, (160 + row.val).toUInt8] ++ bytes rec.val)
    let blk := O (octets (value absorbed) ++ [1])
    let st1 := O (octets (value absorbed) ++ [2])
    ∃ q : Quintic,
      f5w24_prover.commit_helpers.absorb_sample inst hash row payload st buf =
        Result.ok (core.result.Result.Ok q, st1, buf1) ∧
      CanonF q ∧ absF q = RO.reduce sampleBasis (value blk) := by
  dsimp only
  let absorbed := O (octets (value st) ++ [0, (160 + row.val).toUInt8] ++ bytes rec.val)
  let blk := O (octets (value absorbed) ++ [1])
  let st1 := O (octets (value absorbed) ++ [2])
  obtain ⟨q, hq, hcan, habs⟩ := ordinary_sample_f_refines blk
  refine ⟨q, ?_, hcan, habs⟩
  unfold f5w24_prover.commit_helpers.absorb_sample
  rw [hrec, bind_ok]
  have hbr : core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := verifier.Error) rec) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue rec) := rfl
  rw [hbr, bind_ok]
  simp only [bind_lift, hO.1, key_three, key_two, Array.val_to_slice, octets_value,
    bind_ok, hext]
  have h1 : bytes (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]).val =
      [0, (160 + row.val).toUInt8] := by
    simp only [Array.make_val, bytes, List.map_cons, List.map_nil, wrapping_add_160_byte]; rfl
  have h2 : bytes (Array.make 1#usize [1#u8]).val = [1] := rfl
  have h3 : bytes (Array.make 1#usize [2#u8]).val = [2] := rfl
  have hrec_deref : (alloc.vec.Vec.deref rec).val = rec.val := by
    simp [alloc.vec.Vec.deref]
  dsimp only [blk, absorbed] at hq
  simp only [h1, h2, h3, hrec_deref, ← octets_value, hq, bind_ok]

/-- Headline refinement for `sample_ood_f_simul` inner attempt body: hashes
`state ++ [1, draw, c]` (35 bytes) and calls `ordinary_sample_f` + `circle_point_from_param_f`,
matching `P9.Transcript` slots `83..130` byte-for-byte. -/
theorem sample_ood_attempt_hash_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (pts : Array QuinticCirclePoint 3#usize) (counters : Array U8 3#usize)
    (draw c : U8) (hc : c.val < 16)
    (buf : Array U8 36#usize) (state block : Block)
    (hpref : buf.val.take 34 = state.val ++ [1#u8, draw]) :
    let blk := O (octets (value state) ++ [1, byte draw, byte c])
    ∃ (buf1 : Array U8 36#usize) (t : Quintic),
      buf1.val.take 34 = state.val ++ [1#u8, draw] ∧
      CanonF t ∧ absF t = RO.reduce sampleBasis (value blk) ∧
      sample_ood_f_simul_loop0_loop0.body inst hash pts counters draw buf block c =
        (do
          let o ← circle_point_from_param_f t
          match o with
          | none => Result.ok (ControlFlow.cont (buf1, blk, U8.wrapping_add c 1#u8))
          | some pt => do
            let a ← Array.update pts (UScalar.cast .Usize draw) pt
            let a1 ← Array.update counters (UScalar.cast .Usize draw) c
            Result.ok (ControlFlow.done (buf1, blk, a, a1, true))) := by
  dsimp only
  have hclt : c < OOD_MAX_ATTEMPTS := by unfold OOD_MAX_ATTEMPTS; exact hc
  obtain ⟨buf1, eb1, rb1⟩ := set_byte buf 34#usize c (by decide)
  have htake34 : buf1.val.take 34 = state.val ++ [1#u8, draw] := by
    rw [rb1, List.take_set_of_le (by decide), hpref]
  have htake35 : buf1.val.take 35 = state.val ++ [1#u8, draw, c] := by
    have hlen36 : buf.val.length = 36 := buf.property
    have h34 : (34#usize).val = 34 := rfl
    have h34_val : buf1.val[34]? = some c := by
      rw [rb1, h34, List.getElem?_set_self (by omega)]
    rw [show (35 : ℕ) = 34 + 1 from rfl, List.take_add_one, htake34, h34_val]
    simp [List.append_assoc]
  obtain ⟨s35, es35, rs35⟩ := slice_range_to_k buf1 35#usize (by decide)
  rw [show (35#usize).val = 35 from rfl, htake35] at rs35
  let blk := O (octets (value state) ++ [1, byte draw, byte c])
  have hs35_bytes : bytes s35.val = octets (value state) ++ [1, byte draw, byte c] := by
    rw [rs35, bytes_append, octets_value]; rfl
  obtain ⟨t, ht, hcan, habs⟩ := ordinary_sample_f_refines blk
  refine ⟨buf1, t, htake34, hcan, habs, ?_⟩
  unfold sample_ood_f_simul_loop0_loop0.body
  dsimp only [blk] at ht
  simp only [hclt, ↓reduceIte, eb1, es35, bind_ok, bind_lift, hO.2, key_one, hs35_bytes, ht]
  rfl

/-- Headline refinement for `sample_ood_f_simul` finalization (`draw = 3`): when the three
sampled OOD points are pairwise distinct, advances the transcript state by hashing
`state ++ [2, c0, c1, c2]` (36 bytes), matching `P9.Transcript` slot `131` byte-for-byte. -/
theorem sample_ood_finalize_hash_refines {H : Type}
    (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (buf : Array U8 36#usize) (state block : Block)
    (pts : Array QuinticCirclePoint 3#usize)
    (p0 p1 p2 : QuinticCirclePoint) (c0 c1 c2 : U8)
    (hpref : buf.val.take 32 = state.val)
    (hpts : pts.val = [p0, p1, p2])
    (hcnt : counters_arr = Array.make 3#usize [c0, c1, c2])
    (hne01 : QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq p0 p1 = Result.ok false)
    (hne02 : QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq p0 p2 = Result.ok false)
    (hne12 : QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq p1 p2 = Result.ok false) :
    sample_ood_f_simul_loop0.body inst hash buf block pts counters_arr 3#u8 =
      Result.ok (ControlFlow.done (some (pts,
        O (octets (value state) ++ [2, byte c0, byte c1, byte c2])))) := by
  subst hcnt
  have h3 : ¬ (3#u8 < 3#u8) := by decide
  have hp0 : Array.index_usize pts 0#usize = Result.ok p0 := by
    unfold Array.index_usize; simp [hpts]
  have hp1 : Array.index_usize pts 1#usize = Result.ok p1 := by
    unfold Array.index_usize; simp [hpts]
  have hp2 : Array.index_usize pts 2#usize = Result.ok p2 := by
    unfold Array.index_usize; simp [hpts]
  have hc0 : Array.index_usize (Array.make 3#usize [c0, c1, c2]) 0#usize = Result.ok c0 := rfl
  have hc1 : Array.index_usize (Array.make 3#usize [c0, c1, c2]) 1#usize = Result.ok c1 := rfl
  have hc2 : Array.index_usize (Array.make 3#usize [c0, c1, c2]) 2#usize = Result.ok c2 := rfl
  obtain ⟨b1, eb1, rb1⟩ := set_byte buf 32#usize 2#u8 (by decide)
  obtain ⟨b2, eb2, rb2⟩ := set_byte b1 33#usize c0 (by decide)
  obtain ⟨b3, eb3, rb3⟩ := set_byte b2 34#usize c1 (by decide)
  obtain ⟨b4, eb4, rb4⟩ := set_byte b3 35#usize c2 (by decide)
  have hb4_val : b4.val = state.val ++ [2#u8, c0, c1, c2] := by
    have hlen : buf.val.length = 36 := buf.property
    have hsplit : buf.val = state.val ++ buf.val.drop 32 := by
      rw [← hpref, List.take_append_drop]
    have hdlen : (buf.val.drop 32).length = 4 := by simp [hlen]
    match hd : buf.val.drop 32 with
    | [x0, x1, x2, x3] =>
      have hbuf : buf.val = state.val ++ [x0, x1, x2, x3] := by rw [hsplit, hd]
      have hsl : state.val.length = 32 := state.property
      rw [rb4, rb3, rb2, rb1, hbuf]
      rw [list_set_append_right _ _ _ _ (by change state.val.length ≤ 32; omega)]
      rw [list_set_append_right _ _ _ _ (by change state.val.length ≤ 33; omega)]
      rw [list_set_append_right _ _ _ _ (by change state.val.length ≤ 34; omega)]
      rw [list_set_append_right _ _ _ _ (by change state.val.length ≤ 35; omega)]
      have s0 : (32#usize).val - state.val.length = 0 := by change 32 - state.val.length = 0; omega
      have s1 : (33#usize).val - state.val.length = 1 := by change 33 - state.val.length = 1; omega
      have s2 : (34#usize).val - state.val.length = 2 := by change 34 - state.val.length = 2; omega
      have s3 : (35#usize).val - state.val.length = 3 := by change 35 - state.val.length = 3; omega
      rw [s0, s1, s2, s3]; rfl
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [hd] at hdlen
  have hb4_bytes : bytes b4.val = octets (value state) ++ [2, byte c0, byte c1, byte c2] := by
    rw [hb4_val, bytes_append, octets_value]; rfl
  unfold sample_ood_f_simul_loop0.body
  simp only [h3, ↓reduceIte, hp0, hp1, hp2, hne01, hne02, hne12, Bool.false_eq_true,
    hc0, hc1, hc2, eb1, eb2, eb3, eb4, bind_ok, bind_lift, hO.2, key_one, Array.val_to_slice,
    hb4_bytes]

#print axioms transcriptP3Domain_eq
#print axioms transcript_new_refines
#print axioms transcript_absorb_refines
#print axioms transcript_block_refines
#print axioms transcript_scalar_f_refines
#print axioms transcript_scalar_g_refines
#print axioms encode_record_f5_refines
#print axioms commit_helpers_absorb_sample_refines
#print axioms sample_ood_attempt_hash_refines
#print axioms sample_ood_finalize_hash_refines

end
end V2.ProverRefine2.NK
