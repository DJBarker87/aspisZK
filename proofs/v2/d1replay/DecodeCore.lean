import d1replay.RecordCore

/-!
# Computable chunk-list decoders (`chunksWord`, `chunksF5`, `chunksG10`), `slice_add`, and opening/body helpers
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: `slice_add` for 512-byte sibling-area splitting -/

theorem slice_add (x : Bytes) (o a b : ℕ) :
    slice x o (a + b) = slice x o a ++ slice x (o + a) b := by
  unfold slice
  rw [List.take_add, List.drop_drop]

theorem replicate_add (a b : ℕ) (v : UInt8) :
    List.replicate (a + b) v = List.replicate a v ++ List.replicate b v :=
  List.replicate_add a b v

/-! ### Part 2: Right-nested chunk-list byte representation and computable word/F5/G10 decoders -/

def chunksBytes : List (ℕ × ℕ) → Bytes
  | [] => []
  | [(n, x)] => (D1Inst.T.packed n x).data
  | (n, x) :: rest => (D1Inst.T.packed n x).data ++ chunksBytes rest

def chunksByte : List (ℕ × ℕ) → ℕ → UInt8
  | [], _ => 0
  | (n, x) :: rest, o =>
      if o < n then (x / 2 ^ (8 * o)).toUInt8
      else chunksByte rest (o - n)

theorem chunksBytes_getElem? (cs : List (ℕ × ℕ)) (o : ℕ) :
    (chunksBytes cs)[o]?.getD 0 = chunksByte cs o := by
  induction cs generalizing o with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, x⟩
    cases tl with
    | nil =>
      unfold chunksBytes chunksByte
      rw [packed_getElem?]
      split
      · rfl
      · rfl
    | cons hd2 tl2 =>
      change ((D1Inst.T.packed n x).data ++ chunksBytes (hd2 :: tl2))[o]?.getD 0 =
        if o < n then (x / 2 ^ (8 * o)).toUInt8 else chunksByte (hd2 :: tl2) (o - n)
      by_cases ho : o < n
      · rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; exact ho),
            packed_getElem?, ite_eq_left ho, ite_eq_left ho]
        rfl
      · rw [List.getElem?_append_right (by rw [D1Inst.T.Sized.size]; omega),
            D1Inst.T.Sized.size, ite_eq_right ho]
        exact ih (o - n)

def chunksWord (cs : List (ℕ × ℕ)) (o : ℕ) : ℕ :=
  (chunksByte cs o).toNat +
  256 * (chunksByte cs (o + 1)).toNat +
  65536 * (chunksByte cs (o + 2)).toNat +
  16777216 * (chunksByte cs (o + 3)).toNat

theorem word_chunksBytes (cs : List (ℕ × ℕ)) (o : ℕ) :
    Payload.word (chunksBytes cs) o = chunksWord cs o := by
  unfold Payload.word chunksWord
  rw [chunksBytes_getElem?, chunksBytes_getElem?, chunksBytes_getElem?, chunksBytes_getElem?]

def chunksF5 (cs : List (ℕ × ℕ)) (o : ℕ) : F5 :=
  ⟨(chunksWord cs o : M), (chunksWord cs (o + 4) : M), (chunksWord cs (o + 8) : M),
   (chunksWord cs (o + 12) : M), (chunksWord cs (o + 16) : M)⟩

def chunksG10 (cs : List (ℕ × ℕ)) (o : ℕ) : G10 :=
  ⟨chunksF5 cs o, chunksF5 cs (o + 20)⟩

theorem decodeFAt_chunksBytes (cs : List (ℕ × ℕ)) (o : ℕ) :
    Geom.decodeFAt (chunksBytes cs) o = (chunksF5 cs o).toF :=
  decodeFAt_eq (chunksBytes cs) o (chunksF5 cs o)
    (congrArg Nat.cast (word_chunksBytes cs o))
    (congrArg Nat.cast (word_chunksBytes cs (o + 4)))
    (congrArg Nat.cast (word_chunksBytes cs (o + 8)))
    (congrArg Nat.cast (word_chunksBytes cs (o + 12)))
    (congrArg Nat.cast (word_chunksBytes cs (o + 16)))

theorem decodeGAt_chunksBytes (cs : List (ℕ × ℕ)) (o : ℕ) :
    Geom.decodeGAt (chunksBytes cs) o = (chunksG10 cs o).toG :=
  decodeGAt_eq (chunksBytes cs) o (chunksG10 cs o)
    (decodeFAt_chunksBytes cs o) (decodeFAt_chunksBytes cs (o + 20))

theorem readF_chunksBytes (cs : List (ℕ × ℕ)) (i : ℕ) :
    Sequential.readF (chunksBytes cs) i = (chunksF5 cs (20 * i)).toF :=
  decodeFAt_chunksBytes cs (20 * i)

theorem readG_chunksBytes (cs : List (ℕ × ℕ)) (i : ℕ) :
    Sequential.readG (chunksBytes cs) i = (chunksG10 cs (40 * i)).toG :=
  decodeGAt_chunksBytes cs (40 * i)

theorem payload_decode_chunksBytes (cs : List (ℕ × ℕ)) (i : Tail) :
    Payload.decode (chunksBytes cs) i = (chunksG10 cs (40 * i.val)).toG :=
  decodeGAt_chunksBytes cs (40 * i.val)

/-! ### Part 3: Leaf-prefix word/F5/G10 extraction & one-shot `opening_of_chunks` -/

theorem word_prefix2_append (b0 b1 : UInt8) (body salt : Bytes) (o : ℕ) (ho : o + 4 ≤ body.length) :
    Payload.word ([b0, b1] ++ body ++ salt) (2 + o) = Payload.word body o := by
  have hg (k : ℕ) (hk : k < 4) : ([b0, b1] ++ body ++ salt)[2 + o + k]? = body[o + k]? := by
    rw [List.append_assoc, List.getElem?_append_right (by simp; omega), show ([b0, b1] : Bytes).length = 2 from rfl,
        show 2 + o + k - 2 = o + k by omega, List.getElem?_append_left (by omega)]
  unfold Payload.word
  rw [show 2 + o = 2 + o + 0 by omega, hg 0 (by decide), hg 1 (by decide),
      hg 2 (by decide), hg 3 (by decide)]
  rfl

theorem decodeFAt_prefix2_append (b0 b1 : UInt8) (body salt : Bytes) (o : ℕ) (ho : o + 20 ≤ body.length) :
    Geom.decodeFAt ([b0, b1] ++ body ++ salt) (2 + o) = Geom.decodeFAt body o := by
  unfold Geom.decodeFAt
  congr 1; funext k
  have hk := k.isLt
  rw [Nat.add_assoc, word_prefix2_append b0 b1 body salt (o + 4 * k.val) (by omega)]

theorem decodeGAt_prefix2_append (b0 b1 : UInt8) (body salt : Bytes) (o : ℕ) (ho : o + 40 ≤ body.length) :
    Geom.decodeGAt ([b0, b1] ++ body ++ salt) (2 + o) = Geom.decodeGAt body o := by
  unfold Geom.decodeGAt
  congr 1; funext j k
  have hj := j.isLt; have hk := k.isLt
  rw [Nat.add_assoc, Nat.add_assoc,
      word_prefix2_append b0 b1 body salt (o + (20 * j.val + 4 * k.val)) (by omega),
      Nat.add_assoc]

/-- Computable 4-lane × 30-column table directly from `(csA, csB)` chunk lists. -/
def openColsOfChunks (csA csB : List (ℕ × ℕ)) (s : Lane) (c : Col) : F5 :=
  if c.val < 27 then F5.ofM (chunksWord csA (128 * s.val + 4 * c.val) : M)
  else if c.val < 29 then chunksF5 csB (40 * s.val + 20 * (c.val - 27))
  else chunksF5 csA (128 * s.val + 108)

/-- Computable 4-lane fold values directly from `csF` chunk list. -/
def openFoldOfChunks (csF : List (ℕ × ℕ)) (s : Lane) : G10 :=
  chunksG10 csF (40 * s.val)

theorem opening_of_chunks
    (T : Messages M F G) (leaves : Leaves Bytes) (w : Coins v2Geometry Record.excluded)
    (u : Line₁) (g : Fin 29 → G10) (a0 a1 : G10)
    (xu yu invX invY lx ly lz invLX invLY invLZ : M)
    (csA csB csF : List (ℕ × ℕ)) (s1 s2 sf : Bytes) (rv : G10)
    (hL1 : leaves.first u = [0x10, 0x71] ++ chunksBytes csA ++ s1)
    (hL2 : leaves.second u = [0x10, 0xf1] ++ chunksBytes csB ++ s2)
    (hLF : leaves.folded u.1 = [0x10, 0x72] ++ chunksBytes csF ++ sf)
    (hA_len : (chunksBytes csA).length = 512)
    (hB_len : (chunksBytes csB).length = 160)
    (hF_len : (chunksBytes csF).length = 160)
    (hg : ∀ k : Fin 29, (w .affineBatch : Coeff G) k = (g k).toG)
    (ha0 : (w .fold₀ : G) = a0.toG)
    (ha1 : (w .fold₁ : G) = a1.toG)
    (hpt : fibrePt u = (xu, yu)) (hx : xu * invX = 1) (hy : yu * invY = 1)
    (hlx : lineX u.1 = lx) (hly : lineY u.1 = ly) (hlz : lineZ u.1 = lz)
    (hix : lx * invLX = 1) (hiy : ly * invLY = 1) (hiz : lz * invLZ = 1)
    (hleft :
      let cols := openColsOfChunks csA csB
      let flds := openFoldOfChunks csF
      let b (s : Lane) := batchG10 g (cols s)
      let phi := rawFoldPhiG10 invX invY (b 0) (b 1) (b 2) (b 3)
      gEval [phi 0, phi 1, phi 2, phi 3] a0 = flds u.2)
    (hright :
      let flds := openFoldOfChunks csF
      let inv := inv1G10 invLX invLY invLZ (flds 0) (flds 1) (flds 2) (flds 3)
      gEval [inv 0, inv 1, inv 2, inv 3] a1 = rv) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w u = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T leaves) w u = rv.toG := by
  refine opening_left_right_G10 T leaves w u g a0 a1 xu yu invX invY lx ly lz invLX invLY invLZ
    (openColsOfChunks csA csB) (openFoldOfChunks csF) rv
    hg ha0 ha1 hpt hx hy hlx hly hlz hix hiy hiz ?_ ?_ hleft hright
  · intro s c
    unfold rawWord openColsOfChunks
    dsimp only
    have hs := s.isLt
    by_cases h27 : c.val < 27
    · rw [ite_eq_left h27, ite_eq_left h27, hL1, Nat.add_assoc,
          word_prefix2_append _ _ _ _ (128 * s.val + 4 * c.val) (by omega),
          word_chunksBytes, f5_ofM_toF]
    · rw [ite_eq_right h27, ite_eq_right h27]
      by_cases h29 : c.val < 29
      · rw [ite_eq_left h29, ite_eq_left h29, hL2, Nat.add_assoc,
            decodeFAt_prefix2_append _ _ _ _ (40 * s.val + 20 * (c.val - 27)) (by omega),
            decodeFAt_chunksBytes]
      · rw [ite_eq_right h29, ite_eq_right h29, hL1, Nat.add_assoc,
            decodeFAt_prefix2_append _ _ _ _ (128 * s.val + 108) (by omega),
            decodeFAt_chunksBytes]
  · intro s
    unfold v2ScaledLayout openFoldOfChunks
    dsimp only
    have hs := s.isLt
    rw [hLF, decodeGAt_prefix2_append _ _ _ _ (40 * s.val) (by omega), decodeGAt_chunksBytes]

/-! ### Part 4: `Sequential.bodies` extraction from `Run.script` -/

theorem body_of_script_framed {Q : ℕ} (t : Exchange.Trace) (b : Script Q)
    (j : Test) (k : ℕ) (hk : k < Sequential.arity j)
    (pos : Fin Q) (d : RO.Digest) (r n : ℕ) (tag body : Bytes)
    (hpos : (b j k).pos = pos)
    (hin : input t pos = octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body))
    (htag : tag.length = if j.ctorIdx ≤ Test.ood.ctorIdx then 1 else 0) :
    Sequential.bodies t b j k = body := by
  unfold Sequential.bodies Sequential.payload
  rw [ite_eq_left hk, hpos, hin]
  set off := if j.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38
  have hpre : (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n))).length = off := by
    have hle : (le32 n).length = 4 := rfl
    simp only [List.length_append, octets_len, List.length_cons, List.length_nil, hle, htag, off]
    split <;> omega
  have heq : octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ body) =
      (octets d ++ ([0, (160 + r).toUInt8] ++ (tag ++ le32 n))) ++ body := by
    simp [List.append_assoc]
  rw [heq, ← hpre, List.drop_left]

#print axioms slice_add
#print axioms word_chunksBytes
#print axioms decodeFAt_chunksBytes
#print axioms decodeGAt_chunksBytes
#print axioms payload_decode_chunksBytes
#print axioms opening_of_chunks
#print axioms body_of_script_framed
end V2Model.D1Replay
