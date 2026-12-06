import AspisDigFrames

/-! Exact framed semantic block transition, with its clean row-order rejection.
This takes the framed bytes AS GIVEN, without assuming record validation. -/
set_option autoImplicit false
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRefine.Transcript (taggedParts tagged_frame arrayBytes bytesOf_bytes)
abbrev T := aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit
abbrev Err := aspis_r1_cost_probe.r1_wire.Error
abbrev Out := core.result.Result DigestBytes Err × T

def parts (self : T) (row : U8) (framed : Slice U8) : Parts :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [
    Aeneas.Std.Array.to_slice self.state,
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]),
    framed])

def sample_block_validated (self : T) (row : U8) (framed : Slice U8) : DigCode Out :=
  if row != self.next_row then .done (.Err (.RowOrder self.next_row row), self)
  else .call (parts self row framed) fun absorbed =>
    .call (taggedParts absorbed 1#u8) fun block =>
    .call (taggedParts absorbed 2#u8) fun state =>
    .done (.Ok block, {self with state, next_row := U8.wrapping_add self.next_row 1#u8})

theorem sample_block_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (framed : Slice U8) :
    (sample_block_validated self row framed).run D =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated D self row framed := by
  have hh : self.hash = () := Subsingleton.elim _ _
  by_cases he : row = self.next_row <;>
    simp [sample_block_validated, parts, DigCode.run, he, hh,
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated,
    taggedParts, lift]

theorem parts_frame (s : State) (self : T) (hs : self.state = bytesOf s)
    (row : U8) (framed : Slice U8) :
    flatten (parts self row framed) =
      AspisR1.RawTranscriptFrameBytes.absorb s row.val (framed.val.map byteOf) := by
  have label_eq : byteOf (U8.wrapping_add 160#u8 row) =
      AspisR1.RawTranscriptFrameBytes.label row.val := by
    apply Fin.ext
    simp [byteOf, U8.wrapping_add_val_eq, UScalar.size_def,
      AspisR1.RawTranscriptFrameBytes.label]
  have hz : byteOf 0#u8 = (0 : AspisV8R19.DuplexFrames.Byte) := rfl
  simp [parts, flatten, Aeneas.Std.Array.to_slice, hs, ← bytesOf_bytes, arrayBytes,
    label_eq, hz, AspisR1.RawTranscriptFrameBytes.absorb, List.append_assoc]

/-- The row equality and bound are tested, not assumed. On the named bounded
caller domain both wrapping additions are proved to be ordinary additions. -/
theorem sample_block_behavior_of_state (H : Oracle) (s : State) (self : T)
    (hs : self.state = bytesOf s) (row : U8) (framed : Slice U8) :
    if row = self.next_row then
      let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val (framed.val.map byteOf)
      let a := H q
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
          .ok (.Ok (bytesOf (step H a).1),
            {self with state := bytesOf (step H a).2, next_row := U8.wrapping_add self.next_row 1#u8}) ∧
        DigCode.trace H (sample_block_validated self row framed) =
          [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
        (row.val < 96 → (U8.wrapping_add 160#u8 row).val = 160 + row.val ∧
          (U8.wrapping_add self.next_row 1#u8).val = row.val + 1)
    else
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
          .ok (.Err (.RowOrder self.next_row row), self) ∧
        DigCode.trace H (sample_block_validated self row framed) = [] := by
  by_cases he : row = self.next_row
  · simp only [he, ite_true]
    rw [← sample_block_source]
    have hq := parts_frame s self hs self.next_row framed
    have h1 : byteOf 1#u8 = (1 : AspisV8R19.DuplexFrames.Byte) := rfl
    have h2 : byteOf 2#u8 = (2 : AspisV8R19.DuplexFrames.Byte) := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [sample_block_validated, DigCode.run, dig, hq, tagged_frame, bytesOf_bytes,
        step, squeeze, AspisV8R19.DuplexFrames.advance, h1, h2]
    · simp [sample_block_validated, DigCode.trace, DigCode.program, eval, hq,
        tagged_frame, bytesOf_bytes, squeeze, AspisV8R19.DuplexFrames.advance, h1, h2]
    · intro bounded
      refine ⟨AspisRefine.Transcript.absorb_no_wrap _ bounded, ?_⟩
      rw [U8.wrapping_add_val_eq]
      simp only [UScalar.size_def]
      change (self.next_row.val + 1) % 256 = self.next_row.val + 1
      exact Nat.mod_eq_of_lt (by omega)
  · simp only [he, ite_false]
    rw [← sample_block_source]
    simp [sample_block_validated, he, DigCode.run, DigCode.trace, DigCode.program, eval]

theorem sample_block_behavior (H : Oracle) (s : State) (next_row : U8)
    (row : U8) (framed : Slice U8) :
    let self : T := ⟨bytesOf s, (), next_row⟩
    if row = self.next_row then
      let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val (framed.val.map byteOf)
      let a := H q
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
          .ok (.Ok (bytesOf (step H a).1),
            {self with state := bytesOf (step H a).2, next_row := U8.wrapping_add self.next_row 1#u8}) ∧
        DigCode.trace H (sample_block_validated self row framed) =
          [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
        (row.val < 96 → (U8.wrapping_add 160#u8 row).val = 160 + row.val ∧
          (U8.wrapping_add self.next_row 1#u8).val = row.val + 1)
    else
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
          .ok (.Err (.RowOrder self.next_row row), self) ∧
        DigCode.trace H (sample_block_validated self row framed) = [] := by
  exact sample_block_behavior_of_state H s ⟨bytesOf s, (), next_row⟩ rfl row framed

#print axioms sample_block_source
#print axioms parts_frame
#print axioms sample_block_behavior_of_state
#print axioms sample_block_behavior
end AspisRefine.SemanticTranscript
