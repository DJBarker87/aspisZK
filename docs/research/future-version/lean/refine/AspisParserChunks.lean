import AspisParserControl
namespace AspisRefine.Parser
open Aeneas Aeneas.Std
open AspisR1.OraclePortCompactDraft
open AspisV8R19.DuplexFrames

theorem chunksExact_all {α : Type} (n : Nat) (hn : 0 < n)
    (blocks : Nat) (l : List α) (hl : l.length = n * blocks) (P : List α → Prop) :
    (∀ c ∈ (List.toChunksExact n hn l).1, P c) ↔
      ∀ j < blocks, P ((l.drop (n*j)).take n) := by
  induction blocks generalizing l with
  | zero =>
    have he : l = [] := by simpa using hl
    subst l
    simp [List.toChunksExact, hn]
  | succ k ih =>
    have hge : ¬ l.length < n := by rw [hl, Nat.mul_succ]; omega
    have hd : (l.drop n).length = n*k := by simp [List.length_drop, hl, Nat.mul_succ]
    rw [List.toChunksExact]
    simp only [hge, ↓reduceDIte]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [ih _ hd]
    constructor
    · rintro ⟨h0,hs⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have hh := hs j (by omega)
        simpa [List.drop_drop, Nat.mul_succ, Nat.add_comm] using hh
    · intro hs
      refine ⟨by simpa using hs 0 (by omega), ?_⟩
      intro j hj
      have hh := hs (j+1) (by omega)
      simpa [List.drop_drop, Nat.mul_succ, Nat.add_comm] using hh

theorem chunksExact_chunk_length {α : Type} (n : Nat) (hn : 0 < n)
    (l : List α) (c : List α) (hc : c ∈ (List.toChunksExact n hn l).1) : c.length = n := by
  rw [List.toChunksExact] at hc
  split at hc
  · simp at hc
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [List.length_take]; omega
    · exact chunksExact_chunk_length n hn (l.drop n) c hc
termination_by l.length
decreasing_by simp [List.length_drop]; omega

/-- Canonicality is equivalent to canonicality of all fixed-width full chunks.
The exact length discharges the caller's ignored-remainder obligation. -/
theorem canonical_chunks (b : Bytes) (width blocks : Nat)
    (hw : 0 < width) (hl : b.length = (4*width)*blocks) :
    canonical b ↔ ∀ j < blocks, canonical (slice b ((4*width)*j) (4*width)) := by
  have hfull := canonical_slice_iff b 0 (width*blocks) (by simpa [Nat.mul_assoc] using hl.ge)
  have he : slice b 0 (4*(width*blocks)) = b := by
    simp [slice, ← Nat.mul_assoc, ← hl]
  rw [he] at hfull
  rw [hfull, limbRange_blocks]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  have hb : (4*width)*j + 4*width ≤ b.length := by rw [hl]; nlinarith
  have hh := canonical_slice_iff b ((4*width)*j) width hb
  simpa [Nat.mul_assoc] using hh.symm

theorem chunksExact_canonical (b : Slice U8) (width blocks : Nat) (hw : 0 < width)
    (hl : b.val.length = (4*width)*blocks) :
    (∀ c ∈ (List.toChunksExact (4*width) (by omega) b.val).1,
      canonical (c.map modelByte)) ↔ canonical (modelBytes b) := by
  rw [chunksExact_all (4*width) (by omega) blocks b.val hl]
  have hh := canonical_chunks (modelBytes b) width blocks hw (by simpa [modelBytes] using hl)
  simpa [slice, modelBytes, ← List.map_drop, ← List.map_take] using hh.symm

#print axioms chunksExact_chunk_length
#print axioms chunksExact_canonical
#print axioms chunksExact_all
#print axioms canonical_chunks
end AspisRefine.Parser
