import AspisMerkleCountedRefine
import contracts.CoreIteratorAny_chunksExactU8

/-! Exact complete-word prefix of the library chunks_exact 8 representation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

theorem chunks8_shape {α : Type} (xs : List α) :
    (∀ chunk ∈ (List.toChunksExact 8 (by decide) xs).1, chunk.length = 8) ∧
    (List.toChunksExact 8 (by decide) xs).1.flatten ++
      (List.toChunksExact 8 (by decide) xs).2 = xs ∧
    (List.toChunksExact 8 (by decide) xs).2.length = xs.length % 8 := by
  unfold List.toChunksExact
  split
  · rename_i short
    simp [Nat.mod_eq_of_lt short]
  · rename_i enough
    have ih := chunks8_shape (xs.drop 8)
    constructor
    · intro chunk member
      rcases List.mem_cons.mp member with rfl | member
      · simp [List.length_take]; omega
      · exact ih.1 chunk member
    · constructor
      · simp only [List.flatten_cons, List.append_assoc, ih.2.1, List.take_append_drop]
      · rw [ih.2.2]
        simp only [List.length_drop]
        omega
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem chunks8_complete {α : Type} (xs : List α) (aligned : xs.length % 8 = 0) :
    (List.toChunksExact 8 (by decide) xs).1.flatten = xs := by
  have shape := chunks8_shape xs
  have empty : (List.toChunksExact 8 (by decide) xs).2 = [] := by
    apply List.length_eq_zero_iff.mp
    rw [shape.2.2, aligned]
  simpa only [empty, List.append_nil] using shape.2.1

theorem chunks8_prefix {α : Type} (xs : List α) :
    (List.toChunksExact 8 (by decide) xs).1.flatten = xs.take (xs.length-xs.length%8) := by
  have shape := chunks8_shape xs
  have sizes := congrArg List.length shape.2.1
  simp only [List.length_append] at sizes
  have len : (List.toChunksExact 8 (by decide) xs).1.flatten.length = xs.length-xs.length%8 := by
    rw [shape.2.2] at sizes
    omega
  calc
    (List.toChunksExact 8 (by decide) xs).1.flatten =
        ((List.toChunksExact 8 (by decide) xs).1.flatten ++
          (List.toChunksExact 8 (by decide) xs).2).take
          (List.toChunksExact 8 (by decide) xs).1.flatten.length := by simp
    _ = xs.take (xs.length-xs.length%8) := by rw [shape.2.1, len]

def chunks8 (source : Slice U8) : core.slice.iter.ChunksExact U8 :=
  { chunks := (List.toChunksExact 8 (by decide) source.val).1.attach.map
      (fun chunk => Slice.from chunk.val (by
        have h := (chunks8_shape source.val).1 chunk.val chunk.property
        scalar_tac))
    remainder := Slice.from (List.toChunksExact 8 (by decide) source.val).2 (by
      have h := (chunks8_shape source.val).2.2
      scalar_tac) }

theorem chunks_exact8 (source : Slice U8) :
    core.slice.Slice.chunks_exact source 8#usize = .ok (chunks8 source) := by
  simp [core.slice.Slice.chunks_exact, chunks8]
  rfl

theorem chunks8_lengths (source : Slice U8) (chunk : Slice U8)
    (member : chunk ∈ (chunks8 source).chunks) : chunk.val.length = 8 := by
  simp only [chunks8, List.mem_map] at member
  obtain ⟨c,hc,rfl⟩ := member
  simpa using (chunks8_shape source.val).1 c.val c.property

theorem chunks8_flatten (source : Slice U8) :
    ((chunks8 source).chunks.map Slice.val).flatten =
      source.val.take (source.val.length-source.val.length%8) := by
  simp only [chunks8, List.map_map]
  simpa using chunks8_prefix source.val

#print axioms chunks8_shape
#print axioms chunks8_complete
#print axioms chunks8_prefix
#print axioms chunks_exact8
#print axioms chunks8_lengths
#print axioms chunks8_flatten
end AspisRefine.Merkle
end
