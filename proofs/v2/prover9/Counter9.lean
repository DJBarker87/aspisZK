import ProverBase

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.Sound.RO.Exchange
noncomputable section

/-- All five counters fit in the low word, including the two encoded in eight bytes. -/
theorem counter (j : ℕ) (bound : j < 2^32) (rest : Bytes) :
    Payload.word (le32 j ++ rest) 0 = j := by
  let u : Aeneas.Std.U32 := Aeneas.Std.UScalar.ofNatCore j bound
  have eq := codec_u32_from_le_bytes (core.num.U32.to_le_bytes u)
  rw [codec_u32_roundtrip, word_bytes] at eq
  exact eq.symm

def readWord (pre input : Bytes) := Payload.word (input.drop pre.length) 0

theorem read32 (pre : Bytes) (j : ℕ) (bound : j < 1024) :
    readWord pre (pre ++ le32 j) = j := by
  rw [readWord, List.drop_left, ← List.append_nil (le32 j)]
  exact counter j (by omega) []

theorem read64 (pre : Bytes) (j : ℕ) (bound : j < 8246) :
    readWord pre (pre ++ le64 j) = j := by
  rw [readWord, List.drop_left]
  exact counter j (by omega) _

#print axioms counter
#print axioms read32
#print axioms read64
end
end V2.Prover9
