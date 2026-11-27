import AspisParserSemanticJoin
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
noncomputable section

theorem wireFrames_length (bytes : Slice U8) (fuel : Nat) (row : U8) :
    (wireFrames bytes fuel row).length=fuel := by
  induction fuel generalizing row with
  | zero => rfl
  | succ fuel ih => simp [wireFrames,ih]

/-- Exact returned Prefix structure on the full logical semantic domain. -/
theorem prefix_parse_result (bytes : Slice U8) (parsed : r1_wire.Prefix)
    (hl : bytes.val.length=13831) :
    r1_wire.Prefix.parse bytes=.ok (.Ok parsed) ↔
      parsed.c1_root.val=bytes.val.take 32 ∧
      parsed.records.val=wireFrames bytes 27 0#u8 ∧ wireChecks bytes 27 0#u8 := by
  obtain ⟨s,hs,hsv,hsl⟩ := result_of_spec _ _
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      {«end» := 32#usize} bytes (by simpa [hl]))
  change core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    bytes {«end» := 32#usize}=.ok s at hs
  have hlen : Slice.len s=32#usize := by
    apply UScalar.val_eq_imp
    exact hsl
  have hlength : s.val.length=32 := hsl
  let root : Array U8 32#usize := Array.from s.val (by simpa using hlength)
  have hc : core.array.TryFromSharedArraySlice.try_from 32#usize s=.ok (.Ok root) := by
    simp [core.array.TryFromSharedArraySlice.try_from,hlen,root]
  have hr : root.val=bytes.val.take 32 := by simpa [root,List.slice] using hsv
  have heq : parsed.c1_root=root ↔ parsed.c1_root.val=bytes.val.take 32 := by
    rw [← hr]
    constructor
    · intro h; rw [h]
    · intro h; apply Aeneas.Std.Array.ext; exact h
  rw [prefix_parse_chain_factor]
  have hshort : ¬ Slice.len bytes<32#usize := by
    simp only [UScalar.lt_equiv]
    change ¬ bytes.val.length<32
    omega
  simp only [hshort,↓reduceIte,hs,bind_ok,hc]
  rw [prefixChain_result bytes root parsed 27 0#u8 32#usize []
    (by simp) (by decide) hl (by rfl)]
  simpa only [heq,List.nil_append]

/-- The entire Prefix success domain, without a caller-supplied parsed value. -/
theorem prefix_parse_exists (bytes : Slice U8) (hl : bytes.val.length=13831) :
    (∃ parsed, r1_wire.Prefix.parse bytes=.ok (.Ok parsed)) ↔ wireChecks bytes 27 0#u8 := by
  constructor
  · rintro ⟨p,hp⟩
    exact ((prefix_parse_result bytes p hl).mp hp).2.2
  · intro hchecks
    let p : r1_wire.Prefix := {
      c1_root := Array.from (bytes.val.take 32) (by simp [hl])
      records := Array.from (wireFrames bytes 27 0#u8) (by simp [wireFrames_length]) }
    exact ⟨p,(prefix_parse_result bytes p hl).mpr ⟨by simp [p],by simp [p],hchecks⟩⟩

#print axioms wireFrames_length
#print axioms prefix_parse_result
#print axioms prefix_parse_exists
end
end AspisRefine.Parser
