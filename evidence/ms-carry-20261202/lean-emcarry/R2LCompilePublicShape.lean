import R2LCompilePublicReturns
import CausalGuard

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false

/-- The current emitted format has a fixed size for each payment kind.
Only array sizes and word-byte lengths are used; no field data are reduced. -/
theorem public_list_length (pub : r0.Public) :
    (publicBytesList (semanticView pub)).length =
      match pub with | .Transfer _ _ => (1596 : Nat) | .Withdrawal _ _ => (1600 : Nat) := by
  cases pub <;> simp only [semanticView, publicBytesList, publicSuffixBytes,
    List.length_append, List.length_singleton, List.length_nil, encode_words_length,
    frontier_bytes_length, Array.property] <;> rfl

/-- The first byte is the payment kind, distinct from the S2 transport tag. -/
theorem public_list_head (pub : r0.Public) :
    (publicBytesList (semanticView pub)).head? =
      some (match pub with | .Transfer _ _ => 0#u8 | .Withdrawal _ _ => 1#u8) := by
  cases pub <;> rfl

def modelByte (b : U8) : AspisV8R19.DuplexFrames.Byte :=
  ⟨b.val, by have hb := b.hmax; simpa using hb⟩

def publicModelBytes (pub : r0.Public) : AspisV8R19.DuplexFrames.Bytes :=
  (publicBytesList (semanticView pub)).map modelByte

/-- Candidate public input read from the actual payment and late statement.
source_public_bytes attaches it to every successful emitted serialization. -/
def sourcePublic (pub : r0.Public) : AspisRR.Public :=
  ⟨publicModelBytes pub, by
    change 79 + (publicModelBytes pub).length ≤ 131072
    simp only [publicModelBytes, List.length_map, public_list_length]
    cases pub <;> norm_num, 2⟩

theorem source_public_guard (pub : r0.Public) :
    PVSim.Causal.sourcePublicCheck (sourcePublic pub) = true := by
  unfold PVSim.Causal.sourcePublicCheck
  apply decide_eq_true
  constructor
  · change (publicModelBytes pub).length % 4 = 0
    simp only [publicModelBytes, List.length_map, public_list_length]
    cases pub <;> norm_num
  · change (((publicModelBytes pub).head?.getD 0).val = 0 ∨
      ((publicModelBytes pub).head?.getD 0).val = 1)
    simp only [publicModelBytes, List.head?_map, public_list_head]
    cases pub <;> simp [modelByte]

/-- Every successful emitted return supplies exactly the model public bytes.
Error, panic and divergence outcomes are not assumed away by this implication. -/
theorem source_public_bytes (pub : r0.Public) (bytes : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes pub = ok (.Ok bytes)) :
    (sourcePublic pub).pubBytes = bytes.val.map modelByte := by
  change publicModelBytes pub = bytes.val.map modelByte
  rw [public_bytes_returns pub bytes h]
  rfl

#print axioms public_list_length
#print axioms public_list_head
#print axioms source_public_guard
#print axioms source_public_bytes
end PTOP.R2L.Compile
