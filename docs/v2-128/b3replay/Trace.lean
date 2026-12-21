import b3replay.TransData
import b3replay.Merkle0
import b3replay.Merkle1
import b3replay.Merkle2
import b3replay.Merkle3

/-!
# Common 2,517-query `Exchange.Trace` for both linked PIN-5 replays
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

def merkleRev : Exchange.Trace :=
  merkleChunk0 ++ merkleChunk1 ++ merkleChunk2 ++ merkleChunk3

theorem merkleRev_len : merkleRev.length = 2137 := by
  simp [merkleRev, merkleChunk0_len, merkleChunk1_len, merkleChunk2_len, merkleChunk3_len]

theorem merkleRev_shape : ∀ p ∈ merkleRev, isMerkleShape p.1 := by
  intro p hp
  simp only [merkleRev, List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact merkleChunk0_shape p h
  · exact merkleChunk1_shape p h
  · exact merkleChunk2_shape p h
  · exact merkleChunk3_shape p h

def tr : Exchange.Trace := merkleRev ++ mkRevTrace transFn

theorem tr_len : tr.length = 2517 := by
  simp [tr, merkleRev_len, mkRevTrace_length]

theorem tr_entry_trans (i : Fin 380) :
    entry tr (⟨i.val, by omega⟩ : Fin 2517) = some (transFn i) :=
  entry_of_prefix (Q := 2517) merkleRev transFn (by rw [merkleRev_len]) ⟨i.val, by omega⟩ i.isLt

theorem tr_input_trans (i : Fin 380) :
    input tr (⟨i.val, by omega⟩ : Fin 2517) = (transFn i).1 := by
  unfold input
  rw [tr_entry_trans i]; rfl

theorem tr_output_trans (i : Fin 380) :
    output tr (⟨i.val, by omega⟩ : Fin 2517) = (transFn i).2 := by
  unfold output
  rw [tr_entry_trans i]; rfl

theorem tr_beforeRead_trans (i : Fin 380) :
    beforeRead tr (⟨i.val, by omega⟩ : Fin 2517) =
      mkRevTrace (fun j : Fin i.val => transFn ⟨j.val, by omega⟩) :=
  beforeRead_of_prefix (Q := 2517) merkleRev transFn (by rw [merkleRev_len]) ⟨i.val, by omega⟩ (le_of_lt i.isLt)

theorem tr_lookup_trans (i : Fin 380) :
    tr.lookup (transFn i).1 = some (transFn i).2 := by
  unfold tr
  rw [lookup_append_of_forall_ne merkleRev (mkRevTrace transFn) (transFn i).1
    (fun p hp => transNotMerkle i (merkleRev_shape p hp))]
  exact lookup_mkRevTrace transFn (fun a b hab h => hab (transKeyInj h)) i

theorem tr_mem_c0 (i : Fin 535) : (merkleEntries0 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (merkleChunk0_mem i))))

theorem tr_mem_c1 (i : Fin 535) : (merkleEntries1 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (merkleChunk1_mem i))))

theorem tr_mem_c2 (i : Fin 535) : (merkleEntries2 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (merkleChunk2_mem i)))

theorem tr_mem_c3 (i : Fin 532) : (merkleEntries3 i).toPair ∈ tr := by
  simp only [tr, merkleRev, List.mem_append]
  exact Or.inl (Or.inr (merkleChunk3_mem i))

#print axioms tr_len
#print axioms tr_input_trans
#print axioms tr_output_trans
#print axioms tr_lookup_trans
#print axioms tr_mem_c0
end V2Model.B3Replay
