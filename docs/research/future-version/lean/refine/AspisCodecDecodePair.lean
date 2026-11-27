import AspisCodecClaims

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1

def codecPairRight (bytes : Slice U8) : Slice U8 :=
  Slice.from (bytes.val.drop 32) (by
    have hp := bytes.property
    simp only [List.length_drop]
    omega)

/-- The two reads and Parse branches of the pinned final_rounds body,
Funs.lean:10326 onward / one_tx.rs:655-657, isolated before transcript and
field arithmetic. This is a local source-expression helper, not a new emitted function. -/
def codecReadPair (bytes : Slice U8) :
    Result (core.result.Result (aspis_core.field.wide_exact.WideExact ×
      aspis_core.field.wide_exact.WideExact) aspis_r1_cost_probe.verifier.Error) := do
  let lo ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    bytes { «end» := 32#usize }
  let a ← aspis_core.field.wide_exact.WideExact.from_le_bytes lo
  match a with
  | none => Result.ok (.Err aspis_r1_cost_probe.verifier.Error.Parse)
  | some a =>
    let hi ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      bytes { start := 32#usize }
    let b ← aspis_core.field.wide_exact.WideExact.from_le_bytes hi
    match b with
    | none => Result.ok (.Err aspis_r1_cost_probe.verifier.Error.Parse)
    | some b => Result.ok (.Ok (a,b))

/-- Existing sequence decoder specialized to its two-element payload. -/
theorem codec_model_pair64 (pl : List RetainedFieldByteCodec.Byte) (h : pl.length = 64) :
    (SelectedFieldSequenceCodec.decodeWide 2 pl).map (fun xs => (xs 0,xs 1)) =
      (do let a ← FoldedLeafCodec.decodeWide (pl.take 32)
          let b ← FoldedLeafCodec.decodeWide ((pl.drop 32).take 32)
          some (a,b)) := by
  unfold SelectedFieldSequenceCodec.decodeWide
  simp only [FixedWidthDecoder.decode,List.drop_drop,List.length_drop,h]
  simp
  cases h0 : FoldedLeafCodec.decodeWide (pl.take 32) <;>
    cases h1 : FoldedLeafCodec.decodeWide ((pl.drop 32).take 32) <;> simp [h0,h1]

/-- Whole optional result of the isolated emitted pair reads corresponds to
decodePairS on the correctly framed same literal payload. -/
theorem decodePairS_refines_reads (bytes : Slice U8) (h : bytes.val.length = 64) :
    ∃ result : Option (aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact),
      codecReadPair bytes = Result.ok (match result with
        | none => .Err aspis_r1_cost_probe.verifier.Error.Parse
        | some p => .Ok p) ∧
      result.map (fun p => (absE p.1,absE p.2)) =
        AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage (codecModelBytes bytes)
          (by simp [codecModelBytes,h]))) ∧
      (∀ p, result = some p → CanonE p.1 ∧ CanonE p.2) := by
  obtain ⟨a,ha,hea,hca⟩ := wide_from_le_bytes_refines (codecTake 32 bytes)
  obtain ⟨b,hb,heb,hcb⟩ := wide_from_le_bytes_refines (codecPairRight bytes)
  have hleft : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := 32#usize } = Result.ok (codecTake 32 bytes) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      codecTake,h]
  have hright : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      bytes { start := 32#usize } = Result.ok (codecPairRight bytes) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      codecPairRight,Slice.drop,h]
  let result := do let a ← a; let b ← b; some (a,b)
  refine ⟨result, ?_, ?_, ?_⟩
  · unfold codecReadPair
    rw [hleft]
    simp only [bind_ok,ha]
    cases a <;> cases b <;> simp [hright,hb,result]
  · unfold AspisOneTx.decodePairS
    simp only [LiteralTranscript.erase]
    rw [AspisRows40.Protocol.payloadOf_final]
    simp only [Option.bind_some]
    rw [codec_model_pair64 _ (by simp [codecModelBytes,h])]
    have hl : codecModelBytes (codecTake 32 bytes) = (codecModelBytes bytes).take 32 := by
      simp [codecModelBytes,codecTake,List.map_take]
    have hr : codecModelBytes (codecPairRight bytes) = ((codecModelBytes bytes).drop 32).take 32 := by
      simp [codecModelBytes,codecPairRight,List.map_drop]
      omega
    rw [← hl,← hr,← hea,← heb]
    cases a <;> cases b <;> rfl
  · intro p hp
    cases a with
    | none => simp [result] at hp
    | some a =>
      cases b with
      | none => simp [result] at hp
      | some b =>
        have hh : (a,b) = p := by simpa [result] using hp
        subst p
        exact ⟨hca a rfl,hcb b rfl⟩

#print axioms codec_model_pair64
#print axioms decodePairS_refines_reads

/-- The framed literal bytes emitted for row 33 decode to the two abstract claims. -/
theorem claims_bytes_decodePairS (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonE x) (hy : CanonE y) :
    ∃ bytes : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes x y = Result.ok bytes ∧
      AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage
        (codecModelBytes (Array.to_slice bytes))
        (by have := bytes.property; simp [codecModelBytes,Array.to_slice]))) =
          some (absE x,absE y) := by
  obtain ⟨bytes,hr,he⟩ := claims_bytes_refines x y hx hy
  refine ⟨bytes,hr, ?_⟩
  have hm := AspisR33.decodePairS_claimsMessage (absE x) (absE y)
  unfold AspisR33.claimsMessage at hm
  simpa only [he] using hm

#print axioms claims_bytes_decodePairS
end AspisRefine
