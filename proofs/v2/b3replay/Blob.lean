import P5.Grammar

/-!
# Self-contained packed byte blobs for `b3replay`

Replaces `D1Inst.T.Blob` / `packed` / `cat` without importing `d1route` or `d1inst`.
-/

namespace V2Model.B3Replay.Blob
open V2.Sound.RO.Exchange

structure Blob (n : ℕ) where
  data : Bytes
  size : data.length = n

def packed (n : ℕ) (x : ℕ) : Blob n :=
  ⟨List.ofFn fun i : Fin n => (x >>> (8 * i.val)).toUInt8, by simp⟩

def cat {a b : ℕ} (x : Blob a) (y : Blob b) : Blob (a + b) :=
  ⟨x.data ++ y.data, by rw [List.length_append, x.size, y.size]⟩

theorem Sized_size {n : ℕ} (b : Blob n) : b.data.length = n := b.size

end V2Model.B3Replay.Blob
