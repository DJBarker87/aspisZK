import AspisFirstFixedCells
import AspisFirstOpeningCells
import R1MixedLeafDecoder

set_option autoImplicit false
noncomputable section
namespace AspisRefine
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R15.ExactTowerBase

/-- Constructive mixed-leaf decoding from the exact 26+3 physical lane cells.
All bytes and values stay symbolic; the fixed-width induction is shared. -/
theorem first_mixed_decode (b : Bytes) (hb : b.length = 608)
    (fb : Fin 26 → Fin 4 → M31Exact) (fe : Fin 3 → Fin 4 → QM31Exact)
    (mb : ∀ a s, ExactLeafFieldCodec.decodeM31 (slice b (120*s.val+4*a.val) 4) = some (fb a s))
    (me : ∀ w s, ExactLeafFieldCodec.decodeQM31 (slice b (firstExtensionOffset w.val s.val) 16) = some (fe w s)) :
    MixedLeafDecoder.decodeC1 (b.take 480) = some (fun s => (fun a => fb a s,fe 2 s)) ∧
    MixedLeafDecoder.decodeC2 (slice b 480 128) = some (fun s w => fe ⟨w.val,by omega⟩ s) := by
  constructor
  · apply fixed_decode_of_cells _ 120 4 _ _ (by simp [hb])
    intro s
    have hs := s.isLt
    change MixedLeafDecoder.decodeC1Slot (slice (b.take 480) (s.val*120) 120) = _
    have slot : slice (b.take 480) (s.val*120) 120 = slice b (120*s.val) 120 := by
      change slice (slice b 0 480) (s.val*120) 120 = _
      rw [Parser.slice_slice _ _ _ _ _ (by omega)]
      congr 1 <;> omega
    rw [slot]
    have words : FixedWidthDecoder.decode ExactLeafFieldCodec.decodeM31 4 26
        ((slice b (120*s.val) 120).take 104) = some (fun a => fb a s) := by
      apply fixed_decode_of_cells _ 4 26 _ _
      · simp [slice,List.length_take,List.length_drop,hb];omega
      · intro a
        have ha := a.isLt
        change ExactLeafFieldCodec.decodeM31 (slice ((slice b (120*s.val) 120).take 104) (a.val*4) 4) = _
        change ExactLeafFieldCodec.decodeM31 (slice (slice (slice b (120*s.val) 120) 0 104) (a.val*4) 4) = _
        rw [Parser.slice_slice _ _ _ _ _ (by omega),Parser.slice_slice _ _ _ _ _ (by omega)]
        simpa only [Nat.zero_add,Nat.mul_comm a.val] using mb a s
    have tail : ExactLeafFieldCodec.decodeQM31 ((slice b (120*s.val) 120).drop 104) = some (fe 2 s) := by
      simpa only [slice,List.drop_take,List.drop_drop,Nat.reduceSub,Nat.add_comm 104,
        firstExtensionOffset,show (2:Fin 3).val=2 from rfl,ite_true,Nat.mul_comm s.val] using me 2 s
    simp only [MixedLeafDecoder.decodeC1Slot,words,Option.bind_some,tail]
    rfl
  · apply fixed_decode_of_cells _ 32 4 _ _
    · simp [slice,hb]
    · intro s
      have hs := s.isLt
      change MixedLeafDecoder.decodeC2Slot (slice (slice b 480 128) (s.val*32) 32) = _
      rw [Parser.slice_slice _ _ _ _ _ (by omega)]
      apply fixed_decode_of_cells _ 16 2 _ _
      · simp [slice,hb];omega
      · intro w
        have hw := w.isLt
        change ExactLeafFieldCodec.decodeQM31 (slice (slice b (480+s.val*32) 32) (w.val*16) 16) = _
        rw [Parser.slice_slice _ _ _ _ _ (by omega)]
        simpa only [firstExtensionOffset,show ¬w.val=2 by omega,ite_false,Fin.val_mk] using
          me ⟨w.val,by omega⟩ s

#print axioms first_mixed_decode
end AspisRefine
end
